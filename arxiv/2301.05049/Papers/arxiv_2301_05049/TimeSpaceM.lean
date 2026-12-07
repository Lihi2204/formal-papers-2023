module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, Maria Saumell, "On Voronoi
   visibility maps of 1.5D terrains with multiple viewpoints", arXiv:2301.05049,
   https://arxiv.org/abs/2301.05049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05049.ColVisAlgo
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-and-Heap-Space Monad and Edge-Cached Evaluators

This module defines `TimeSpaceM`, an explicit time-and-heap-space complexity monad tracking both
unit operation counts (`time`) and live / peak auxiliary heap space (`heap : ℕ → ℕ × ℕ` mapping
initial live heap size `cur` to `(finalLive, peakLive)` across `alloc`, `free`, and `spike`).

It also provides:
* Space-and-time wrappers for `AVLTree` operations (`avlInsertS`, `avlEraseS`, `avlMinS`, `avlMaxS`,
  `avlContainsS`, `avlSuccS`, `avlToListS`), tracking exact node counts `t.numNodes`.
* Per-batch `O(log n)` terrain edge lookup (`Terrain.findEdgeS`) and `O(1)` edge-cached distance
  evaluators (`euclideanEdgeKey`, `terrainEdgeKey`, `linkEdgeKey`) so `AVLTree` comparisons never
  invoke pure `O(n)` `T.edgeIndex` or `Finset.univ.filter` scans.
* `TimeSpaceM` wrappers for `buildRayShooterS`, `buildPrefixArcLenArrayS`, `computeColVisS`, and
  `bisectorCandidatesS`.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### `TimeSpaceM`: Time and Peak Heap-Space Complexity Monad -/

universe u

/-- A computation returning `ret : α`, incurring `time : ℕ` unit operations, and transforming an
initial live heap footprint `cur : ℕ` into `(finalLive, peakLive)`. -/
@[ext]
structure TimeSpaceM (α : Type u) : Type u where
  /-- The pure return value of the computation. -/
  ret : α
  /-- Accumulated unit-operation time cost. -/
  time : ℕ
  /-- Heap transformer mapping initial live size `cur` to `(finalLive, peakLive)`. -/
  heap : ℕ → ℕ × ℕ

namespace TimeSpaceM

/-- Lift a pure value into `TimeSpaceM` with zero time cost and unchanged heap. -/
@[expose] protected def pure {α : Type u} (a : α) : TimeSpaceM α :=
  ⟨a, 0, fun cur ↦ (cur, cur)⟩

/-- Sequentially compose two `TimeSpaceM` computations, summing time and threading live/peak
heap space. -/
@[expose] protected def bind {α β : Type u} (m : TimeSpaceM α) (f : α → TimeSpaceM β) :
    TimeSpaceM β :=
  let r := f m.ret
  ⟨r.ret, m.time + r.time, fun cur ↦
    let p₁ := m.heap cur
    let p₂ := r.heap p₁.1
    (p₂.1, max p₁.2 p₂.2)⟩

instance : Monad TimeSpaceM where
  pure := TimeSpaceM.pure
  bind := TimeSpaceM.bind
  map f x := ⟨f x.ret, x.time, x.heap⟩

/-- Charge `c` unit time steps without changing heap space. -/
@[expose] def tick (c : ℕ) : TimeSpaceM PUnit.{u + 1} :=
  ⟨.unit, c, fun cur ↦ (cur, cur)⟩

/-- Allocate `s` heap units, increasing both live and peak heap space by `s`. -/
@[expose] def alloc (s : ℕ) : TimeSpaceM PUnit.{u + 1} :=
  ⟨.unit, 0, fun cur ↦ (cur + s, cur + s)⟩

/-- Free `s` heap units from live memory without decreasing peak space. -/
@[expose] def free (s : ℕ) : TimeSpaceM PUnit.{u + 1} :=
  ⟨.unit, 0, fun cur ↦ (cur - s, cur)⟩

/-- Account for a transient internal heap spike of `s` units allocated and freed inside a
sub-computation. -/
@[expose] def spike (s : ℕ) : TimeSpaceM PUnit.{u + 1} :=
  ⟨.unit, 0, fun cur ↦ (cur, cur + s)⟩

/-- Peak heap footprint reached when executing `m` from an initially empty heap. -/
@[expose] def peakSpace {α : Type u} (m : TimeSpaceM α) : ℕ :=
  (m.heap 0).2

/-- Final live heap footprint remaining after executing `m` from an initially empty heap. -/
@[expose] def liveSpace {α : Type u} (m : TimeSpaceM α) : ℕ :=
  (m.heap 0).1

@[simp] theorem ret_pure {α : Type u} (a : α) : (pure a : TimeSpaceM α).ret = a := rfl
@[simp] theorem ret_bind {α β : Type u} (m : TimeSpaceM α) (f : α → TimeSpaceM β) :
    (m >>= f).ret = (f m.ret).ret := rfl
@[simp] theorem ret_tick (c : ℕ) : (tick c).ret = PUnit.unit := rfl
@[simp] theorem ret_alloc (s : ℕ) : (alloc s).ret = PUnit.unit := rfl
@[simp] theorem ret_free (s : ℕ) : (free s).ret = PUnit.unit := rfl
@[simp] theorem ret_spike (s : ℕ) : (spike s).ret = PUnit.unit := rfl

@[simp] theorem time_pure {α : Type u} (a : α) : (pure a : TimeSpaceM α).time = 0 := rfl
@[simp] theorem time_bind {α β : Type u} (m : TimeSpaceM α) (f : α → TimeSpaceM β) :
    (m >>= f).time = m.time + (f m.ret).time := rfl
@[simp] theorem time_tick (c : ℕ) : (tick c).time = c := rfl
@[simp] theorem time_alloc (s : ℕ) : (alloc s).time = 0 := rfl
@[simp] theorem time_free (s : ℕ) : (free s).time = 0 := rfl
@[simp] theorem time_spike (s : ℕ) : (spike s).time = 0 := rfl

@[simp] theorem heap_pure {α : Type u} (a : α) (cur : ℕ) :
    (pure a : TimeSpaceM α).heap cur = (cur, cur) := rfl
@[simp] theorem heap_bind {α β : Type u} (m : TimeSpaceM α) (f : α → TimeSpaceM β) (cur : ℕ) :
    (m >>= f).heap cur =
      let p₁ := m.heap cur
      let p₂ := (f m.ret).heap p₁.1
      (p₂.1, max p₁.2 p₂.2) := rfl
@[simp] theorem heap_tick (c cur : ℕ) : (tick c).heap cur = (cur, cur) := rfl
@[simp] theorem heap_alloc (s cur : ℕ) : (alloc s).heap cur = (cur + s, cur + s) := rfl
@[simp] theorem heap_free (s cur : ℕ) : (free s).heap cur = (cur - s, cur) := rfl
@[simp] theorem heap_spike (s cur : ℕ) : (spike s).heap cur = (cur, cur + s) := rfl

end TimeSpaceM

/-! ### `AVLTree` `TimeSpaceM` Operations -/

section AVLTimeSpace

variable {α : Type u}

/-- Time-and-space accounted `AVLTree.insert`: ticks visit count, allocates the updated tree's
nodes, and frees the replaced tree's nodes. -/
def avlInsertS [LinearOrder α] (x : α) (t : AVLTree α) : TimeSpaceM (AVLTree α) :=
  let t' := AVLTree.insert x t
  TimeSpaceM.tick (AVLTree.searchVisits x t + 1) >>= fun _ ↦
    TimeSpaceM.alloc t'.numNodes >>= fun _ ↦
      TimeSpaceM.free t.numNodes >>= fun _ ↦
        pure t'

/-- Time-and-space accounted `AVLTree.erase`: ticks visit count, allocates the updated tree's
nodes, and frees the replaced tree's nodes. -/
def avlEraseS [LinearOrder α] (x : α) (t : AVLTree α) : TimeSpaceM (AVLTree α) :=
  let t' := AVLTree.erase x t
  TimeSpaceM.tick (AVLTree.eraseVisits x t + 1) >>= fun _ ↦
    TimeSpaceM.alloc t'.numNodes >>= fun _ ↦
      TimeSpaceM.free t.numNodes >>= fun _ ↦
        pure t'

/-- Time-and-space accounted `AVLTree.minimum` (read-only, zero heap allocation). -/
def avlMinS (t : AVLTree α) : TimeSpaceM (Option α) :=
  TimeSpaceM.tick (AVLTree.minimumVisits t + 1) >>= fun _ ↦ pure (AVLTree.minimum t)

/-- Time-and-space accounted `avlMax` (read-only, zero heap allocation). -/
def avlMaxS (t : AVLTree α) : TimeSpaceM (Option α) :=
  TimeSpaceM.tick (avlMaxVisits t + 1) >>= fun _ ↦ pure (avlMax t)

/-- Time-and-space accounted `AVLTree.contains` (read-only, zero heap allocation). -/
def avlContainsS [LinearOrder α] (x : α) (t : AVLTree α) : TimeSpaceM Bool :=
  TimeSpaceM.tick (AVLTree.searchVisits x t + 1) >>= fun _ ↦ pure (AVLTree.contains x t)

/-- Time-and-space accounted `AVLTree.successor` (read-only, zero heap allocation). -/
def avlSuccS [LinearOrder α] (x : α) (t : AVLTree α) : TimeSpaceM (Option α) :=
  TimeSpaceM.tick (AVLTree.successorVisits x t + 1) >>= fun _ ↦ pure (AVLTree.successor x t)

/-- Time-and-space accounted `avlToList`: ticks `t.numNodes + 1` and allocates the output list of
length `t.numNodes`. -/
def avlToListS (t : AVLTree α) : TimeSpaceM (List α) :=
  TimeSpaceM.tick (t.numNodes + 1) >>= fun _ ↦
    TimeSpaceM.alloc t.numNodes >>= fun _ ↦
      pure (avlToList t)

theorem avlInsertS_spec [LinearOrder α] (x : α) {t : AVLTree α} (hv : AVLTree.Valid t) :
    let res := avlInsertS x t
    res.time ≤ t.cachedHeight + 1 ∧
    AVLTree.Valid res.ret ∧
    AVLTree.elements res.ret = insert x (AVLTree.elements t) ∧
    res.ret.numNodes ≤ t.numNodes + 1 ∧
    ∀ cur, t.numNodes ≤ cur →
      (res.heap cur).1 = cur - t.numNodes + res.ret.numNodes ∧
      (res.heap cur).2 = cur + res.ret.numNodes := by
  have h1 := AVLTree.searchVisits_le_cachedHeight hv.heightConsistent x
  have hv' := AVLTree.valid_insert hv x
  have hel' : AVLTree.elements (AVLTree.insert x t) = insert x (AVLTree.elements t) :=
    AVLTree.elements_insert x t
  have hcard1 := AVLTree.card_elements hv.ordered
  have hcard2 := AVLTree.card_elements hv'.ordered
  have hle : (AVLTree.insert x t).numNodes ≤ t.numNodes + 1 := by
    rw [← hcard2, hel', ← hcard1]
    exact le_trans (Finset.card_insert_le _ _) le_rfl
  refine ⟨by simp [avlInsertS]; omega, hv', hel', hle, fun cur hcur ↦ ?_⟩
  simp only [avlInsertS, TimeSpaceM.heap_bind, TimeSpaceM.heap_tick, TimeSpaceM.heap_alloc,
    TimeSpaceM.heap_free, TimeSpaceM.heap_pure, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure]
  exact ⟨by omega, by omega⟩

theorem avlEraseS_spec [LinearOrder α] (x : α) {t : AVLTree α} (hv : AVLTree.Valid t) :
    let res := avlEraseS x t
    res.time ≤ t.cachedHeight + 1 ∧
    AVLTree.Valid res.ret ∧
    AVLTree.elements res.ret = (AVLTree.elements t).erase x ∧
    res.ret.numNodes ≤ t.numNodes ∧
    ∀ cur, t.numNodes ≤ cur →
      (res.heap cur).1 = cur - t.numNodes + res.ret.numNodes ∧
      (res.heap cur).2 = cur + res.ret.numNodes := by
  have h1 := AVLTree.eraseVisits_le_cachedHeight hv.heightConsistent x
  have hv' := AVLTree.valid_erase hv x
  have hel' : AVLTree.elements (AVLTree.erase x t) = (AVLTree.elements t).erase x :=
    AVLTree.elements_erase hv.ordered x
  have hcard1 := AVLTree.card_elements hv.ordered
  have hcard2 := AVLTree.card_elements hv'.ordered
  have hle : (AVLTree.erase x t).numNodes ≤ t.numNodes := by
    rw [← hcard2, hel', ← hcard1]
    exact Finset.card_erase_le
  refine ⟨by simp [avlEraseS]; omega, hv', hel', hle, fun cur hcur ↦ ?_⟩
  simp only [avlEraseS, TimeSpaceM.heap_bind, TimeSpaceM.heap_tick, TimeSpaceM.heap_alloc,
    TimeSpaceM.heap_free, TimeSpaceM.heap_pure, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure]
  exact ⟨by omega, by omega⟩

theorem avlMinS_spec [LinearOrder α] {t : AVLTree α} (hv : AVLTree.Valid t) :
    (avlMinS t).time ≤ t.cachedHeight + 1 ∧
    (avlMinS t).ret = AVLTree.minimum t ∧
    OrderedSet.LeastResult (AVLTree.elements t) (avlMinS t).ret ∧
    ∀ cur, (avlMinS t).heap cur = (cur, cur) := by
  have h1 := AVLTree.minimumVisits_le_cachedHeight hv.heightConsistent
  refine ⟨by simp [avlMinS]; omega, rfl, AVLTree.minimum_spec hv.ordered, fun cur ↦ ?_⟩
  simp [avlMinS]

theorem avlMaxS_spec [LinearOrder α] {t : AVLTree α} (hv : AVLTree.Valid t) :
    (avlMaxS t).time ≤ t.cachedHeight + 1 ∧
    (avlMaxS t).ret = avlMax t ∧
    (match (avlMaxS t).ret with
      | none => AVLTree.elements t = ∅
      | some m => m ∈ AVLTree.elements t ∧ ∀ y ∈ AVLTree.elements t, y ≤ m) ∧
    ∀ cur, (avlMaxS t).heap cur = (cur, cur) := by
  have h1 := avlMaxVisits_le_cachedHeight hv.heightConsistent
  refine ⟨by simp [avlMaxS]; omega, rfl, avlMax_spec hv.ordered, fun cur ↦ ?_⟩
  simp [avlMaxS]

theorem avlContainsS_spec [LinearOrder α] (x : α) {t : AVLTree α} (hv : AVLTree.Valid t) :
    (avlContainsS x t).time ≤ t.cachedHeight + 1 ∧
    ((avlContainsS x t).ret = true ↔ x ∈ AVLTree.elements t) ∧
    ∀ cur, (avlContainsS x t).heap cur = (cur, cur) := by
  have h1 := AVLTree.searchVisits_le_cachedHeight hv.heightConsistent x
  refine ⟨by simp [avlContainsS]; omega, ?_, fun cur ↦ by simp [avlContainsS]⟩
  simpa [avlContainsS] using AVLTree.contains_eq_true hv.ordered x

theorem avlSuccS_spec [LinearOrder α] {t : AVLTree α} (hv : AVLTree.Valid t) (x : α) :
    (avlSuccS x t).time ≤ t.cachedHeight + 1 ∧
    (avlSuccS x t).ret = AVLTree.successor x t ∧
    OrderedSet.LeastResult ((AVLTree.elements t).filter (x < ·)) (avlSuccS x t).ret ∧
    ∀ cur, (avlSuccS x t).heap cur = (cur, cur) := by
  have h1 := AVLTree.successorVisits_le_cachedHeight hv.heightConsistent x
  refine ⟨by simp [avlSuccS]; omega, rfl, AVLTree.successor_spec hv.ordered x, fun cur ↦ ?_⟩
  simp [avlSuccS]

theorem avlToListS_spec [LinearOrder α] {t : AVLTree α} (hv : AVLTree.Valid t) :
    (avlToListS t).time = (AVLTree.elements t).card + 1 ∧
    (avlToListS t).ret.length = (AVLTree.elements t).card ∧
    (avlToListS t).ret.Nodup ∧
    (∀ x, x ∈ (avlToListS t).ret ↔ x ∈ AVLTree.elements t) ∧
    ∀ cur, (avlToListS t).heap cur = (cur + t.numNodes, cur + t.numNodes) := by
  simp only [avlToListS, TimeSpaceM.time_bind, TimeSpaceM.time_tick, TimeSpaceM.time_alloc,
    TimeSpaceM.time_pure, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.heap_bind,
    TimeSpaceM.heap_tick, TimeSpaceM.heap_alloc, TimeSpaceM.heap_pure, avlToList_length,
    ← AVLTree.card_elements hv.ordered]
  exact ⟨trivial, trivial, avlToList_nodup hv.ordered, fun _ ↦ mem_avlToList, fun cur ↦ by simp⟩

end AVLTimeSpace

/-! ### Key-Based Linear Orders, `O(log n)` Edge Lookup, and `O(1)` Edge-Cached Evaluators -/

section EdgeEvaluators

variable {n : ℕ}

/-- Linear order on `Fin n` ordering elements lexicographically by `(key i, i)`. -/
@[instance_reducible]
noncomputable def keyLinearOrder (key : Fin n → ℝ) : LinearOrder (Fin n) :=
  LinearOrder.lift' (fun i : Fin n ↦ toLex (key i, i))
    (fun _ _ h ↦ (Prod.mk.inj (toLex.injective h)).2)

theorem keyLinearOrder_lt (key : Fin n → ℝ) (i j : Fin n) :
    (@LT.lt (Fin n) (keyLinearOrder key).toLT i j) ↔
      key i < key j ∨ (key i = key j ∧ i < j) := by
  change toLex (key i, i) < toLex (key j, j) ↔ _
  exact Prod.Lex.lt_iff

theorem keyLinearOrder_le (key : Fin n → ℝ) (i j : Fin n) :
    (@LE.le (Fin n) (keyLinearOrder key).toLE i j) ↔
      key i < key j ∨ (key i = key j ∧ i ≤ j) := by
  change toLex (key i, i) ≤ toLex (key j, j) ↔ _
  exact Prod.Lex.le_iff

/-- Dynamic linear order on `Fin n` ordering viewpoints by `(d i t, i)` lexicographically. -/
@[instance_reducible]
noncomputable def distLinearOrder (d : Fin n → ℝ → ℝ) (t : ℝ) : LinearOrder (Fin n) :=
  keyLinearOrder (fun i ↦ d i t)

theorem distLinearOrder_lt (d : Fin n → ℝ → ℝ) (t : ℝ) (i j : Fin n) :
    (@LT.lt (Fin n) (distLinearOrder d t).toLT i j) ↔
      d i t < d j t ∨ (d i t = d j t ∧ i < j) :=
  keyLinearOrder_lt (fun i ↦ d i t) i j

theorem distLinearOrder_le (d : Fin n → ℝ → ℝ) (t : ℝ) (i j : Fin n) :
    (@LE.le (Fin n) (distLinearOrder d t).toLE i j) ↔
      d i t < d j t ∨ (d i t = d j t ∧ i ≤ j) :=
  keyLinearOrder_le (fun i ↦ d i t) i j

theorem keyLinearOrder_eq_distLinearOrder (d : Fin n → ℝ → ℝ) {t : ℝ} {key : Fin n → ℝ}
    (h : key = fun i ↦ d i t) : keyLinearOrder key = distLinearOrder d t := by
  unfold distLinearOrder
  exact congrArg keyLinearOrder h

/-! ### Dynamic-Order `AVLTree` Sweep Primitives (`TimeSpaceM`) -/

/-- Query the unique strictly closest viewpoint in `H` under edge-cached key `key` in `O(log n)`
time by comparing the minimum and its strict successor in `H`. -/
noncomputable def queryStrictMinS (key : Fin n → ℝ) (H : AVLTree (Fin n)) :
    TimeSpaceM (Option (Fin n)) :=
  let inst := keyLinearOrder key
  avlMinS H >>= fun
    | none => pure none
    | some i =>
        @avlSuccS (Fin n) inst i H >>= fun
          | none => pure (some i)
          | some j =>
              TimeSpaceM.tick 1 >>= fun _ ↦
                by
                  classical
                  exact pure (if key i < key j then some i else none)

theorem queryStrictMinS_spec (key : Fin n → ℝ) {H : AVLTree (Fin n)}
    (hv : @AVLTree.Valid (Fin n) (keyLinearOrder key) H) :
    let res := queryStrictMinS key H
    res.time ≤ 4 * Nat.clog 2 n + 7 ∧
    (∀ i : Fin n, res.ret = some i ↔
      i ∈ @AVLTree.elements (Fin n) (keyLinearOrder key) H ∧
        ∀ j ∈ @AVLTree.elements (Fin n) (keyLinearOrder key) H, j ≠ i → key i < key j) ∧
    ∀ cur, res.heap cur = (cur, cur) := by
  classical
  let inst : LinearOrder (Fin n) := keyLinearOrder key
  have hh := @avlTree_fin_height_le n inst H hv
  have hmin := @avlMinS_spec (Fin n) inst H hv
  unfold queryStrictMinS
  simp only [TimeSpaceM.time_bind, TimeSpaceM.ret_bind]
  cases hm : (avlMinS H).ret with
  | none =>
    rw [hm] at hmin
    have hemp : @AVLTree.elements (Fin n) inst H = ∅ := hmin.2.2.1
    simp only [TimeSpaceM.time_pure, TimeSpaceM.ret_pure, hemp, Finset.notMem_empty, false_and,
      iff_false]
    refine ⟨by omega, fun _ h ↦ ?_, fun cur ↦ ?_⟩
    · cases h
    · simp only [TimeSpaceM.heap_bind, hmin.2.2.2]; rw [hm]; simp
  | some a =>
    rw [hm] at hmin
    have hsucc := @avlSuccS_spec (Fin n) inst H hv a
    simp only [TimeSpaceM.time_bind, TimeSpaceM.ret_bind]
    cases hs : (@avlSuccS (Fin n) inst a H).ret with
    | none =>
      rw [hs] at hsucc
      have hemp_f : (@AVLTree.elements (Fin n) inst H).filter (@LT.lt _ inst.toLT a ·) = ∅ :=
        hsucc.2.2.1
      simp only [TimeSpaceM.time_pure, TimeSpaceM.ret_pure, TimeSpaceM.heap_bind, hmin.2.2.2,
        Option.some.injEq]
      refine ⟨by omega, fun i ↦ ?_,
        fun cur ↦ by rw [hm]; simp only [TimeSpaceM.heap_bind, hsucc.2.2.2]; rw [hs]; simp⟩
      constructor
      · rintro rfl
        refine ⟨hmin.2.2.1.1, fun j hj hne ↦ ?_⟩
        have hle : @LE.le _ inst.toLE a j := hmin.2.2.1.2 j hj
        have hlt : @LT.lt _ inst.toLT a j := @lt_of_le_of_ne _ inst.toPartialOrder _ _ hle
          (Ne.symm hne)
        have hmem : j ∈ (@AVLTree.elements (Fin n) inst H).filter (@LT.lt _ inst.toLT a ·) :=
          Finset.mem_filter.mpr ⟨hj, hlt⟩
        rw [hemp_f] at hmem; exact absurd hmem (Finset.notMem_empty j)
      · rintro ⟨hiH, _⟩
        by_contra hne
        have hle : @LE.le _ inst.toLE a i := hmin.2.2.1.2 i hiH
        have hlt : @LT.lt _ inst.toLT a i := @lt_of_le_of_ne _ inst.toPartialOrder _ _ hle hne
        have hmem : i ∈ (@AVLTree.elements (Fin n) inst H).filter (@LT.lt _ inst.toLT a ·) :=
          Finset.mem_filter.mpr ⟨hiH, hlt⟩
        rw [hemp_f] at hmem; exact absurd hmem (Finset.notMem_empty i)
    | some b =>
      rw [hs] at hsucc
      simp only [TimeSpaceM.time_bind, TimeSpaceM.time_tick, TimeSpaceM.time_pure,
        TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, TimeSpaceM.heap_bind, hmin.2.2.2]
      refine ⟨by omega, fun i ↦ ?_,
        fun cur ↦ by rw [hm]; simp only [TimeSpaceM.heap_bind, hsucc.2.2.2]; rw [hs]; simp⟩
      obtain ⟨hb_mem, hb_lt⟩ := Finset.mem_filter.mp hsucc.2.2.1.1
      have hda_le_b : key a ≤ key b := by
        rcases (keyLinearOrder_lt key a b).mp hb_lt with h | ⟨h, _⟩ <;> linarith
      split_ifs with hlt_ab
      · simp only [Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨hmin.2.2.1.1, fun j hj hne ↦ ?_⟩
          have haj : @LT.lt _ inst.toLT a j := @lt_of_le_of_ne _ inst.toPartialOrder _ _
            (hmin.2.2.1.2 j hj) (Ne.symm hne)
          have hbj : @LE.le _ inst.toLE b j :=
            hsucc.2.2.1.2 j (Finset.mem_filter.mpr ⟨hj, haj⟩)
          have hdb_le_j : key b ≤ key j := by
            rcases (keyLinearOrder_le key b j).mp hbj with h | ⟨h, _⟩ <;> linarith
          linarith
        · rintro ⟨hiH, hstrict⟩
          by_contra hne
          have h1 := hstrict a hmin.2.2.1.1 hne
          have h2 := (keyLinearOrder_le key a i).mp (hmin.2.2.1.2 i hiH)
          rcases h2 with h | ⟨h, _⟩ <;> linarith
      · have heq_ab : key a = key b := le_antisymm hda_le_b (not_lt.mp hlt_ab)
        simp only [false_iff, not_and]
        intro hiH hstrict
        by_cases hia : i = a
        · subst hia
          have hne : b ≠ i := @ne_of_gt _ inst.toPreorder _ _ hb_lt
          linarith [hstrict b hb_mem hne]
        · have h1 := hstrict a hmin.2.2.1.1 (Ne.symm hia)
          have h2 := (keyLinearOrder_le key a i).mp (hmin.2.2.1.2 i hiH)
          rcases h2 with h | ⟨h, _⟩ <;> linarith

/-- Batch insertion into an `AVLTree (Fin n)` in `TimeSpaceM`. -/
def avlInsertListS [LinearOrder (Fin n)] :
    List (Fin n) → AVLTree (Fin n) → TimeSpaceM (AVLTree (Fin n))
  | [], H => pure H
  | x :: xs, H => avlInsertS x H >>= fun H' ↦ avlInsertListS xs H'

theorem avlInsertListS_spec [LinearOrder (Fin n)] (xs : List (Fin n)) {H : AVLTree (Fin n)}
    (hv : AVLTree.Valid H) :
    let res := avlInsertListS xs H
    res.time ≤ xs.length * (2 * Nat.clog 2 n + 3) ∧
    AVLTree.Valid res.ret ∧
    AVLTree.elements res.ret = AVLTree.elements H ∪ xs.toFinset ∧
    res.ret.numNodes ≤ H.numNodes + xs.length ∧
    ∀ cur, H.numNodes ≤ cur →
      (res.heap cur).1 = cur - H.numNodes + res.ret.numNodes ∧
      (res.heap cur).2 ≤ cur - H.numNodes + 2 * (H.numNodes + xs.length) := by
  induction xs generalizing H with
  | nil =>
    simp only [avlInsertListS, TimeSpaceM.time_pure, TimeSpaceM.ret_pure, TimeSpaceM.heap_pure, hv,
      List.length_nil, List.toFinset_nil, Finset.union_empty, zero_mul, add_zero, le_rfl,
      true_and]
    intro cur hcur; exact ⟨by omega, by omega⟩
  | cons x rest ih =>
    have hins := avlInsertS_spec x hv
    have hh := avlTree_fin_height_le hv
    have hrec := ih hins.2.1
    dsimp only at hrec ⊢
    simp only [avlInsertListS, TimeSpaceM.time_bind, TimeSpaceM.ret_bind, List.length_cons,
      List.toFinset_cons]
    refine ⟨by have h1 := hins.1; have h2 := hrec.1; nlinarith, hrec.2.1, ?_, ?_, ?_⟩
    · rw [hrec.2.2.1, hins.2.2.1]
      ext y; simp; tauto
    · have := hins.2.2.2.1; have := hrec.2.2.2.1; omega
    · intro cur hcur
      have hi_h := hins.2.2.2.2 cur hcur
      have hH1_le : (avlInsertS x H).ret.numNodes ≤ H.numNodes + 1 := hins.2.2.2.1
      have hrec_h := hrec.2.2.2.2 (cur - H.numNodes + (avlInsertS x H).ret.numNodes) (by omega)
      simp only [TimeSpaceM.heap_bind]
      rw [hi_h.1]
      exact ⟨by omega, by omega⟩

/-- Batch deletion from an `AVLTree (Fin n)` in `TimeSpaceM`. -/
def avlEraseListS [LinearOrder (Fin n)] :
    List (Fin n) → AVLTree (Fin n) → TimeSpaceM (AVLTree (Fin n))
  | [], H => pure H
  | x :: xs, H => avlEraseS x H >>= fun H' ↦ avlEraseListS xs H'

theorem avlEraseListS_spec [LinearOrder (Fin n)] (xs : List (Fin n)) {H : AVLTree (Fin n)}
    (hv : AVLTree.Valid H) :
    let res := avlEraseListS xs H
    res.time ≤ xs.length * (2 * Nat.clog 2 n + 3) ∧
    AVLTree.Valid res.ret ∧
    AVLTree.elements res.ret = AVLTree.elements H \ xs.toFinset ∧
    res.ret.numNodes ≤ H.numNodes ∧
    ∀ cur, H.numNodes ≤ cur →
      (res.heap cur).1 = cur - H.numNodes + res.ret.numNodes ∧
      (res.heap cur).2 ≤ cur - H.numNodes + 2 * H.numNodes := by
  induction xs generalizing H with
  | nil =>
    simp only [avlEraseListS, TimeSpaceM.time_pure, TimeSpaceM.ret_pure, TimeSpaceM.heap_pure, hv,
      List.length_nil, List.toFinset_nil, Finset.sdiff_empty, zero_mul, le_rfl, true_and]
    intro cur hcur; exact ⟨by omega, by omega⟩
  | cons x rest ih =>
    have her := avlEraseS_spec x hv
    have hh := avlTree_fin_height_le hv
    have hrec := ih her.2.1
    dsimp only at hrec ⊢
    simp only [avlEraseListS, TimeSpaceM.time_bind, TimeSpaceM.ret_bind, List.length_cons,
      List.toFinset_cons]
    refine ⟨by have h1 := her.1; have h2 := hrec.1; nlinarith, hrec.2.1, ?_, ?_, ?_⟩
    · rw [hrec.2.2.1, her.2.2.1]
      ext y; simp [and_assoc]; tauto
    · have := her.2.2.2.1; have := hrec.2.2.2.1; omega
    · intro cur hcur
      have he_h := her.2.2.2.2 cur hcur
      have hH1_le : (avlEraseS x H).ret.numNodes ≤ H.numNodes := her.2.2.2.1
      have hrec_h := hrec.2.2.2.2 (cur - H.numNodes + (avlEraseS x H).ret.numNodes) (by omega)
      simp only [TimeSpaceM.heap_bind]
      rw [he_h.1]
      exact ⟨by omega, by omega⟩

/-- Erase each endpoint of a bisector swap pair if currently present in `H`, accumulating the
removed viewpoints for re-insertion under the post-event distance order in `TimeSpaceM`. -/
def avlEraseSwapsS [LinearOrder (Fin n)] :
    List (Fin n × Fin n) → AVLTree (Fin n) → List (Fin n) →
    TimeSpaceM (AVLTree (Fin n) × List (Fin n))
  | [], H, acc => pure (H, acc)
  | (i, j) :: rest, H, acc =>
      avlContainsS i H >>= fun ci ↦
        (if ci then avlEraseS i H else pure H) >>= fun H₁ ↦
          (if ci then TimeSpaceM.alloc 1 else pure ()) >>= fun _ ↦
            let acc₁ := if ci then i :: acc else acc
            avlContainsS j H₁ >>= fun cj ↦
              (if cj then avlEraseS j H₁ else pure H₁) >>= fun H₂ ↦
                (if cj then TimeSpaceM.alloc 1 else pure ()) >>= fun _ ↦
                  let acc₂ := if cj then j :: acc₁ else acc₁
                  avlEraseSwapsS rest H₂ acc₂

theorem avlEraseSwapsS_spec [inst : LinearOrder (Fin n)] (swaps : List (Fin n × Fin n))
    {H : AVLTree (Fin n)} (hv : AVLTree.Valid H) (acc : List (Fin n)) :
    let res := avlEraseSwapsS swaps H acc
    res.time ≤ swaps.length * (8 * Nat.clog 2 n + 12) ∧
    AVLTree.Valid res.ret.1 ∧
    res.ret.2.length ≤ acc.length + 2 * swaps.length ∧
    (∀ x, x ∈ AVLTree.elements res.ret.1 ↔
      x ∈ AVLTree.elements H ∧ ∀ p ∈ swaps, x ≠ p.1 ∧ x ≠ p.2) ∧
    (∀ x, x ∈ res.ret.2 ↔
      x ∈ acc ∨ (x ∈ AVLTree.elements H ∧ ∃ p ∈ swaps, x = p.1 ∨ x = p.2)) ∧
    res.ret.1.numNodes ≤ H.numNodes ∧
    ∀ cur, H.numNodes + acc.length ≤ cur →
      let base := cur - H.numNodes - acc.length
      (res.heap cur).1 = base + res.ret.1.numNodes + res.ret.2.length ∧
      (res.heap cur).2 ≤ base + 2 * H.numNodes + acc.length + 2 * swaps.length := by
  induction swaps generalizing H acc with
  | nil =>
    simp only [avlEraseSwapsS, TimeSpaceM.time_pure, TimeSpaceM.ret_pure, TimeSpaceM.heap_pure, hv,
      List.length_nil, mul_zero, zero_mul, add_zero, List.not_mem_nil, false_and, exists_false,
      and_false, or_false, implies_true, le_rfl, true_and]
    exact ⟨fun _ ↦ by simp, fun cur hcur ↦ ⟨by omega, by omega⟩⟩
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    have hc1 := avlContainsS_spec i hv
    have hh := avlTree_fin_height_le hv
    set H₁ := if (avlContainsS i H).ret then (avlEraseS i H).ret else H
    set acc₁ := if (avlContainsS i H).ret then i :: acc else acc
    have hH1_v : AVLTree.Valid H₁ := by
      dsimp only [H₁]; split_ifs
      · exact (avlEraseS_spec i hv).2.1
      · exact hv
    have hH1_el : ∀ x, x ∈ AVLTree.elements H₁ ↔ x ∈ AVLTree.elements H ∧ x ≠ i := by
      intro x; dsimp only [H₁]; split_ifs with hci
      · rw [(avlEraseS_spec i hv).2.2.1, @Finset.mem_erase _ inst.toDecidableEq]; tauto
      · have hni : i ∉ AVLTree.elements H := fun h ↦ hci (hc1.2.1.mpr h)
        exact ⟨fun hx ↦ ⟨hx, fun h ↦ hni (h ▸ hx)⟩, And.left⟩
    have hH1_nodes : H₁.numNodes ≤ H.numNodes := by
      dsimp only [H₁]; split_ifs
      · exact (avlEraseS_spec i hv).2.2.2.1
      · exact le_rfl
    have hacc1_mem : ∀ x, x ∈ acc₁ ↔ x ∈ acc ∨ (x ∈ AVLTree.elements H ∧ x = i) := by
      intro x; dsimp only [acc₁]; split_ifs with hci
      · rw [List.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact Or.inr ⟨hc1.2.1.mp hci, rfl⟩
          · exact Or.inl hx
        · rintro (hx | ⟨_, rfl⟩)
          · exact Or.inr hx
          · exact Or.inl rfl
      · have hni : i ∉ AVLTree.elements H := fun h ↦ hci (hc1.2.1.mpr h)
        exact ⟨Or.inl, fun h ↦ h.elim id (fun ⟨hx, rfl⟩ ↦ absurd hx hni)⟩
    have hacc1_len : acc₁.length ≤ acc.length + 1 := by
      dsimp only [acc₁]; split_ifs <;> simp
    have hstep1_t : (if (avlContainsS i H).ret = true then avlEraseS i H else pure H).time ≤
        2 * Nat.clog 2 n + 3 := by
      split_ifs
      · have := (avlEraseS_spec i hv).1; omega
      · simp
    have halloc1_t : (if (avlContainsS i H).ret = true then TimeSpaceM.alloc 1 else pure ()).time =
        0 := by
      split_ifs <;> simp
    have hc2 := avlContainsS_spec j hH1_v
    have hh1 := avlTree_fin_height_le hH1_v
    set H₂ := if (avlContainsS j H₁).ret then (avlEraseS j H₁).ret else H₁
    set acc₂ := if (avlContainsS j H₁).ret then j :: acc₁ else acc₁
    have hH2_v : AVLTree.Valid H₂ := by
      dsimp only [H₂]; split_ifs
      · exact (avlEraseS_spec j hH1_v).2.1
      · exact hH1_v
    have hH2_el : ∀ x, x ∈ AVLTree.elements H₂ ↔ x ∈ AVLTree.elements H ∧ x ≠ i ∧ x ≠ j := by
      intro x; dsimp only [H₂]; split_ifs with hcj
      · rw [(avlEraseS_spec j hH1_v).2.2.1, @Finset.mem_erase _ inst.toDecidableEq, hH1_el]
        tauto
      · have hnj : j ∉ AVLTree.elements H₁ := fun h ↦ hcj (hc2.2.1.mpr h)
        rw [hH1_el]
        exact ⟨fun hx ↦ ⟨hx.1, hx.2, fun h ↦ hnj ((hH1_el j).mpr (h ▸ hx))⟩,
          fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    have hH2_nodes : H₂.numNodes ≤ H₁.numNodes := by
      dsimp only [H₂]; split_ifs
      · exact (avlEraseS_spec j hH1_v).2.2.2.1
      · exact le_rfl
    have hacc2_mem : ∀ x, x ∈ acc₂ ↔
        x ∈ acc ∨ (x ∈ AVLTree.elements H ∧ (x = i ∨ x = j)) := by
      intro x; dsimp only [acc₂]; split_ifs with hcj
      · rw [List.mem_cons, hacc1_mem]
        have hjH := (hH1_el j).mp (hc2.2.1.mp hcj)
        constructor
        · rintro (rfl | h | ⟨hx, rfl⟩)
          · exact Or.inr ⟨hjH.1, Or.inr rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨hx, Or.inl rfl⟩
        · rintro (h | ⟨hx, rfl | rfl⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨hx, rfl⟩)
          · exact Or.inl rfl
      · rw [hacc1_mem]
        have hnj : j ∉ AVLTree.elements H₁ := fun h ↦ hcj (hc2.2.1.mpr h)
        constructor
        · rintro (h | ⟨hx, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hx, Or.inl rfl⟩
        · rintro (h | ⟨hx, rfl | rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hx, rfl⟩
          · by_cases hji : x = i
            · exact Or.inr ⟨hx, hji⟩
            · exact absurd ((hH1_el x).mpr ⟨hx, hji⟩) hnj
    have hacc2_len : acc₂.length ≤ acc.length + 2 := by
      by_cases hcj : (avlContainsS j H₁).ret = true <;>
        simp only [acc₂, hcj, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
    have hstep2_t : (if (avlContainsS j H₁).ret = true then avlEraseS j H₁ else pure H₁).time ≤
        2 * Nat.clog 2 n + 3 := by
      split_ifs
      · have := (avlEraseS_spec j hH1_v).1; omega
      · simp
    have halloc2_t : (if (avlContainsS j H₁).ret = true then TimeSpaceM.alloc 1 else pure ()).time =
        0 := by
      split_ifs <;> simp
    have hH1_ret : (if (avlContainsS i H).ret = true then avlEraseS i H else pure H).ret = H₁ := by
      dsimp only [H₁]; split_ifs <;> rfl
    have hH2_ret :
        (if (avlContainsS j H₁).ret = true then avlEraseS j H₁ else pure H₁).ret = H₂ := by
      dsimp only [H₂]; split_ifs <;> rfl
    have hrec := ih hH2_v acc₂
    dsimp only at hrec ⊢
    simp only [avlEraseSwapsS, TimeSpaceM.time_bind, TimeSpaceM.ret_bind, hH1_ret, hH2_ret,
      List.length_cons, List.mem_cons]
    change _ ∧ _ ∧ (avlEraseSwapsS rest H₂ acc₂).ret.2.length ≤ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, hrec.2.1, by have := hrec.2.2.1; omega, fun x ↦ ?_, fun x ↦ ?_,
      le_trans hrec.2.2.2.2.2.1 (le_trans hH2_nodes hH1_nodes), fun cur hcur ↦ ?_⟩
    · have h1 := hc1.1; have h2 := hc2.1; have h3 := hrec.1; nlinarith
    · rw [hrec.2.2.2.1, hH2_el]
      constructor
      · rintro ⟨⟨hx, hxi, hxj⟩, hall⟩
        refine ⟨hx, fun q hq ↦ ?_⟩
        rcases hq with rfl | hq
        · exact ⟨hxi, hxj⟩
        · exact hall q hq
      · rintro ⟨hx, hall⟩
        obtain ⟨hxi, hxj⟩ := hall (i, j) (Or.inl rfl)
        exact ⟨⟨hx, hxi, hxj⟩, fun q hq ↦ hall q (Or.inr hq)⟩
    · rw [hrec.2.2.2.2.1, hacc2_mem, hH2_el]
      constructor
      · rintro ((h | ⟨hx, hij⟩) | ⟨⟨hx, _, _⟩, q, hq, hq'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hx, (i, j), Or.inl rfl, hij⟩
        · exact Or.inr ⟨hx, q, Or.inr hq, hq'⟩
      · rintro (h | ⟨hx, q, (rfl | hq), hq'⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨hx, hq'⟩)
        · by_cases hij : x = i ∨ x = j
          · exact Or.inl (Or.inr ⟨hx, hij⟩)
          · push Not at hij
            exact Or.inr ⟨⟨hx, hij.1, hij.2⟩, q, hq, hq'⟩
    · have hc1_h := hc1.2.2 cur
      have hstep1_h : ∀ c, H.numNodes ≤ c →
          ((if (avlContainsS i H).ret = true then avlEraseS i H else pure H).heap c).1 =
            c - H.numNodes + H₁.numNodes ∧
          ((if (avlContainsS i H).ret = true then avlEraseS i H else pure H).heap c).2 ≤
            c + H₁.numNodes := by
        intro c hc
        dsimp only [H₁]
        split_ifs
        · have h := (avlEraseS_spec i hv).2.2.2.2 c hc
          exact ⟨h.1, le_of_eq h.2⟩
        · simp only [TimeSpaceM.heap_pure]; exact ⟨by omega, by omega⟩
      have hmid1 := hstep1_h cur (by omega)
      have halloc1_h : ∀ c,
          ((if (avlContainsS i H).ret = true then TimeSpaceM.alloc 1 else pure ()).heap c).1 =
            c + (acc₁.length - acc.length) ∧
          ((if (avlContainsS i H).ret = true then TimeSpaceM.alloc 1 else pure ()).heap c).2 ≤
            c + 1 := by
        intro c
        dsimp only [acc₁]
        split_ifs <;> simp [TimeSpaceM.heap_alloc, TimeSpaceM.heap_pure]
      have ha1 := halloc1_h (cur - H.numNodes + H₁.numNodes)
      have hc2_h := hc2.2.2 (cur - H.numNodes + H₁.numNodes + (acc₁.length - acc.length))
      have hstep2_h : ∀ c, H₁.numNodes ≤ c →
          ((if (avlContainsS j H₁).ret = true then avlEraseS j H₁ else pure H₁).heap c).1 =
            c - H₁.numNodes + H₂.numNodes ∧
          ((if (avlContainsS j H₁).ret = true then avlEraseS j H₁ else pure H₁).heap c).2 ≤
            c + H₂.numNodes := by
        intro c hc
        dsimp only [H₂]
        split_ifs
        · have h := (avlEraseS_spec j hH1_v).2.2.2.2 c hc
          exact ⟨h.1, le_of_eq h.2⟩
        · simp only [TimeSpaceM.heap_pure]; exact ⟨by omega, by omega⟩
      have hmid2 := hstep2_h (cur - H.numNodes + H₁.numNodes + (acc₁.length - acc.length))
        (by omega)
      have halloc2_h : ∀ c,
          ((if (avlContainsS j H₁).ret = true then TimeSpaceM.alloc 1 else pure ()).heap c).1 =
            c + (acc₂.length - acc₁.length) ∧
          ((if (avlContainsS j H₁).ret = true then TimeSpaceM.alloc 1 else pure ()).heap c).2 ≤
            c + 1 := by
        intro c
        dsimp only [acc₂]
        split_ifs <;> simp [TimeSpaceM.heap_alloc, TimeSpaceM.heap_pure]
      have ha2 := halloc2_h
        ((cur - H.numNodes + H₁.numNodes + (acc₁.length - acc.length)) - H₁.numNodes + H₂.numNodes)
      have hacc_mono1 : acc.length ≤ acc₁.length := by dsimp only [acc₁]; split_ifs <;> simp
      have hacc_mono2 : acc₁.length ≤ acc₂.length := by dsimp only [acc₂]; split_ifs <;> simp
      have hacc_up1 : acc₁.length ≤ acc.length + 1 := by dsimp only [acc₁]; split_ifs <;> simp
      have hacc_up2 : acc₂.length ≤ acc₁.length + 1 := by dsimp only [acc₂]; split_ifs <;> simp
      have hrec_h := hrec.2.2.2.2.2.2
        ((cur - H.numNodes + H₁.numNodes + (acc₁.length - acc.length) - H₁.numNodes + H₂.numNodes) +
          (acc₂.length - acc₁.length)) (by omega)
      simp only [TimeSpaceM.heap_bind, hc1_h, hH1_ret, hH2_ret]
      rw [hmid1.1, ha1.1, hc2_h, hmid2.1, ha2.1]
      dsimp only [H₁, H₂, acc₁, acc₂] at *
      exact ⟨by omega, by omega⟩

namespace Terrain

/-- Per-batch `O(log n)` binary-search edge lookup in `TimeSpaceM` wrapping `findEdgeAux`. -/
noncomputable def findEdgeS (T : Terrain n) (t : ℝ) : TimeSpaceM ℕ :=
  let res := T.findEdgeAux t 0 (n - 2)
  TimeSpaceM.tick res.time >>= fun _ ↦ pure res.ret

theorem findEdgeS_spec (T : Terrain n) {t : ℝ} (ht : t ∈ T.domain) :
    let res := T.findEdgeS t
    res.time ≤ Nat.clog 2 n ∧
    (∃ hk : res.ret + 1 < n,
      T.x ⟨res.ret, by omega⟩ ≤ t ∧ t ≤ T.x ⟨res.ret + 1, hk⟩) ∧
    ∀ cur, res.heap cur = (cur, cur) := by
  have hn := T.hn
  have hdom := T.mem_domain_iff.mp ht
  have hx0 : T.x ⟨0, by omega⟩ ≤ t := by
    have h0 : (⟨0, by omega⟩ : Fin n) = T.firstIdx := by ext; simp [firstIdx_val]
    rw [h0, ← T.xMin_eq]; exact hdom.1
  have hxn : t ≤ T.x ⟨n - 2 + 1, by omega⟩ := by
    have hidx : (⟨n - 2 + 1, by omega⟩ : Fin n) = T.lastIdx := by
      ext; simp [lastIdx_val]; omega
    rw [hidx, ← T.xMax_eq]; exact hdom.2
  obtain ⟨htm, hk, hlo, hhi⟩ := T.findEdgeAux_spec 0 (n - 2) (Nat.zero_le _) (by omega) hx0 hxn
  have hclog : Nat.clog 2 (n - 2 - 0 + 1) ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (by omega)
  refine ⟨by simp [findEdgeS]; omega, ⟨hk, hlo, hhi⟩, fun cur ↦ by simp [findEdgeS]⟩

/-- `O(1)` edge-cached Euclidean distance key evaluator for `t` on edge `k`. -/
noncomputable def euclideanEdgeKey (T : Terrain n) (k : ℕ) (t : ℝ) : Fin n → ℝ :=
  let pt := if hk : k + 1 < n then mkPoint t (T.edgeLine k hk t) else mkPoint t 0
  fun i ↦ dist (T.vertices i) pt

theorem euclideanEdgeKey_eq (T : Terrain n) {k : ℕ} (hk : k + 1 < n) {t : ℝ}
    (hlo : T.x ⟨k, by omega⟩ ≤ t) (hhi : t ≤ T.x ⟨k + 1, hk⟩) (i : Fin n) :
    T.euclideanEdgeKey k t i = dist (T.vertices i) (T.point t) := by
  simp only [euclideanEdgeKey, hk, ↓reduceDIte]
  congr 1
  rw [point2D_ext_iff]
  exact ⟨by simp [mkPoint_zero, T.point_zero],
    by simp [mkPoint_one, T.point_one, T.height_eq_edgeLine hk hlo hhi]⟩

/-- `O(1)` edge-cached terrain arc-length distance key evaluator using precomputed `pref`. -/
noncomputable def terrainEdgeKey (T : Terrain n) (pref : Array ℝ) (k : ℕ) (t : ℝ) : Fin n → ℝ :=
  let arcT :=
    if hk : k + 1 < n then
      pref.getD k 0 + dist (T.vertices ⟨k, by omega⟩) (mkPoint t (T.edgeLine k hk t))
    else 0
  fun i ↦ |pref.getD i.1 0 - arcT|

theorem terrainEdgeKey_eq (T : Terrain n) (pref : Array ℝ)
    (hpref : ∀ j (hj : j < n), pref.getD j 0 = T.prefixArcLen j hj)
    {k : ℕ} (hk : k + 1 < n) {t : ℝ}
    (hlo : T.x ⟨k, by omega⟩ ≤ t) (hhi : t ≤ T.x ⟨k + 1, hk⟩) (i : Fin n) :
    T.terrainEdgeKey pref k t i = T.terrainDist (T.x i) t := by
  simp only [terrainEdgeKey, hk, ↓reduceDIte]
  rw [hpref i.1 i.2, hpref k (by omega), T.terrainDist_eq, T.arcLen_vertex,
    T.arcLen_eq_on_edge hk hlo hhi]
  have hpt : mkPoint t (T.edgeLine k hk t) = T.point t := by
    rw [point2D_ext_iff]
    exact ⟨by simp [mkPoint_zero, T.point_zero],
      by simp [mkPoint_one, T.point_one, T.height_eq_edgeLine hk hlo hhi]⟩
  rw [hpt]

/-- `O(1)` edge-cached link distance key evaluator for `t` on edge `k`. -/
noncomputable def linkEdgeKey (T : Terrain n) (k : ℕ) (t : ℝ) : Fin n → ℝ :=
  fun i ↦
    if hk : k + 1 < n then
      if t = T.x ⟨k, by omega⟩ then
        ((if i.1 = k then 0 else if i.1 < k then k - i.1 - 1 else i.1 - k - 1 : ℕ) : ℝ)
      else if t = T.x ⟨k + 1, hk⟩ then
        ((if i.1 = k + 1 then 0 else if i.1 < k + 1 then k - i.1 else i.1 - (k + 1) - 1 : ℕ) : ℝ)
      else
        ((if i.1 ≤ k then k - i.1 else i.1 - (k + 1) : ℕ) : ℝ)
    else 0

private theorem card_filter_fin_lt_lt {m a b : ℕ} (hbn : b ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ a < j.1 ∧ j.1 < b).card = b - a - 1 := by
  have himg : (Finset.univ.filter fun j : Fin m ↦ a < j.1 ∧ j.1 < b).map Fin.valEmbedding =
      Finset.Ioo a b := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ioo]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · rintro ⟨hx1, hx2⟩
      exact ⟨⟨x, by omega⟩, ⟨hx1, hx2⟩, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, himg, Nat.card_Ioo]

private theorem card_filter_fin_lt_le {m a b : ℕ} (hbn : b < m) :
    (Finset.univ.filter fun j : Fin m ↦ a < j.1 ∧ j.1 ≤ b).card = b - a := by
  have himg : (Finset.univ.filter fun j : Fin m ↦ a < j.1 ∧ j.1 ≤ b).map Fin.valEmbedding =
      Finset.Ioc a b := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ioc]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · rintro ⟨hx1, hx2⟩
      exact ⟨⟨x, by omega⟩, ⟨hx1, hx2⟩, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, himg, Nat.card_Ioc]

private theorem card_filter_fin_le_lt {m a b : ℕ} (hbn : b ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ a ≤ j.1 ∧ j.1 < b).card = b - a := by
  have himg : (Finset.univ.filter fun j : Fin m ↦ a ≤ j.1 ∧ j.1 < b).map Fin.valEmbedding =
      Finset.Ico a b := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · rintro ⟨hx1, hx2⟩
      exact ⟨⟨x, by omega⟩, ⟨hx1, hx2⟩, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, himg, Nat.card_Ico]

theorem linkEdgeKey_eq (T : Terrain n) {k : ℕ} (hk : k + 1 < n) {t : ℝ}
    (hlo : T.x ⟨k, by omega⟩ ≤ t) (hhi : t ≤ T.x ⟨k + 1, hk⟩) (i : Fin n) :
    T.linkEdgeKey k t i = (T.linkDist (T.x i) t : ℝ) := by
  classical
  simp only [linkEdgeKey, hk, ↓reduceDIte]
  rw [T.linkDist_eq_card]
  by_cases htl : t = T.x ⟨k, by omega⟩
  · subst htl
    rw [ite_eq_left rfl]
    rcases lt_trichotomy i.1 k with hik | hik | hik
    · rw [ite_eq_right (Nat.ne_of_lt hik), ite_eq_left hik]
      have hle : T.x i ≤ T.x ⟨k, by omega⟩ :=
        T.x_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt hik))
      have hflt : (Finset.univ.filter fun j : Fin n ↦ min (T.x i) (T.x ⟨k, by omega⟩) < T.x j ∧
          T.x j < max (T.x i) (T.x ⟨k, by omega⟩)) =
          (Finset.univ.filter fun j : Fin n ↦ i.1 < j.1 ∧ j.1 < k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, min_eq_left hle, max_eq_right hle,
          T.x_lt_x_iff, Fin.lt_def]
      rw [hflt, card_filter_fin_lt_lt (by omega)]
    · have hxk : T.x i = T.x ⟨k, by omega⟩ := by congr 1; exact Fin.ext hik
      rw [ite_eq_left hik, hxk, min_self, max_self]
      have hempty : (Finset.univ.filter fun j : Fin n ↦ T.x ⟨k, by omega⟩ < T.x j ∧
          T.x j < T.x ⟨k, by omega⟩) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro h1 h2; linarith
      rw [hempty, Finset.card_empty]
    · rw [ite_eq_right (Nat.ne_of_gt hik), ite_eq_right (by omega)]
      have hge : T.x ⟨k, by omega⟩ ≤ T.x i :=
        T.x_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt hik))
      have hflt : (Finset.univ.filter fun j : Fin n ↦ min (T.x i) (T.x ⟨k, by omega⟩) < T.x j ∧
          T.x j < max (T.x i) (T.x ⟨k, by omega⟩)) =
          (Finset.univ.filter fun j : Fin n ↦ k < j.1 ∧ j.1 < i.1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, min_eq_right hge, max_eq_left hge,
          T.x_lt_x_iff, Fin.lt_def]
      rw [hflt, card_filter_fin_lt_lt (by omega)]
  · by_cases htr : t = T.x ⟨k + 1, hk⟩
    · subst htr
      rw [ite_eq_right htl, ite_eq_left rfl]
      rcases lt_trichotomy i.1 (k + 1) with hik | hik | hik
      · rw [ite_eq_right (Nat.ne_of_lt hik), ite_eq_left hik]
        have hle : T.x i ≤ T.x ⟨k + 1, hk⟩ :=
          T.x_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt hik))
        have hflt : (Finset.univ.filter fun j : Fin n ↦ min (T.x i) (T.x ⟨k + 1, hk⟩) < T.x j ∧
            T.x j < max (T.x i) (T.x ⟨k + 1, hk⟩)) =
            (Finset.univ.filter fun j : Fin n ↦ i.1 < j.1 ∧ j.1 < k + 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, min_eq_left hle,
            max_eq_right hle, T.x_lt_x_iff, Fin.lt_def]
        rw [hflt, card_filter_fin_lt_lt (by omega), show k + 1 - i.1 - 1 = k - i.1 by omega]
      · have hxk : T.x i = T.x ⟨k + 1, hk⟩ := by congr 1; exact Fin.ext hik
        rw [ite_eq_left hik, hxk, min_self, max_self]
        have hempty : (Finset.univ.filter fun j : Fin n ↦ T.x ⟨k + 1, hk⟩ < T.x j ∧
            T.x j < T.x ⟨k + 1, hk⟩) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and]
          intro h1 h2; linarith
        rw [hempty, Finset.card_empty]
      · rw [ite_eq_right (Nat.ne_of_gt hik), ite_eq_right (by omega)]
        have hge : T.x ⟨k + 1, hk⟩ ≤ T.x i :=
          T.x_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt hik))
        have hflt : (Finset.univ.filter fun j : Fin n ↦ min (T.x i) (T.x ⟨k + 1, hk⟩) < T.x j ∧
            T.x j < max (T.x i) (T.x ⟨k + 1, hk⟩)) =
            (Finset.univ.filter fun j : Fin n ↦ k + 1 < j.1 ∧ j.1 < i.1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, min_eq_right hge,
            max_eq_left hge, T.x_lt_x_iff, Fin.lt_def]
        rw [hflt, card_filter_fin_lt_lt (by omega)]
    · have ht_oo : T.x ⟨k, by omega⟩ < t ∧ t < T.x ⟨k + 1, hk⟩ :=
        ⟨lt_of_le_of_ne hlo (Ne.symm htl), lt_of_le_of_ne hhi htr⟩
      rw [ite_eq_right htl, ite_eq_right htr]
      by_cases hik : i.1 ≤ k
      · rw [ite_eq_left hik]
        have hxi_lt : T.x i < t :=
          lt_of_le_of_lt (T.x_strictMono.monotone (Fin.mk_le_mk.mpr hik)) ht_oo.1
        have hflt : (Finset.univ.filter fun j : Fin n ↦ min (T.x i) t < T.x j ∧
            T.x j < max (T.x i) t) =
            (Finset.univ.filter fun j : Fin n ↦ i.1 < j.1 ∧ j.1 ≤ k) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, min_eq_left (le_of_lt hxi_lt),
            max_eq_right (le_of_lt hxi_lt)]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨T.x_lt_x_iff.mp h1, ?_⟩
            have hj1 : j.1 < k + 1 := T.x_lt_x_iff.mp (lt_trans h2 ht_oo.2)
            omega
          · rintro ⟨h1, h2⟩
            exact ⟨T.x_lt_x_iff.mpr h1, lt_of_le_of_lt
              (T.x_strictMono.monotone (Fin.mk_le_mk.mpr h2)) ht_oo.1⟩
        rw [hflt, card_filter_fin_lt_le (by omega)]
      · have hk1 : k + 1 ≤ i.1 := by omega
        rw [ite_eq_right hik]
        have ht_lt_xi : t < T.x i :=
          lt_of_lt_of_le ht_oo.2 (T.x_strictMono.monotone (Fin.mk_le_mk.mpr hk1))
        have hflt : (Finset.univ.filter fun j : Fin n ↦ min (T.x i) t < T.x j ∧
            T.x j < max (T.x i) t) =
            (Finset.univ.filter fun j : Fin n ↦ k + 1 ≤ j.1 ∧ j.1 < i.1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, min_eq_right (le_of_lt ht_lt_xi),
            max_eq_left (le_of_lt ht_lt_xi)]
          constructor
          · rintro ⟨h1, h2⟩
            have hkj : k < j.1 := T.x_lt_x_iff.mp (lt_trans ht_oo.1 h1)
            exact ⟨by omega, T.x_lt_x_iff.mp h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨lt_of_lt_of_le ht_oo.2 (T.x_strictMono.monotone (Fin.mk_le_mk.mpr h1)),
              T.x_lt_x_iff.mpr h2⟩
        rw [hflt, card_filter_fin_le_lt (by omega)]

/-! ### Phase Wrappers in `TimeSpaceM` -/

/-- Build `RayShooter` in `TimeSpaceM`, accounting for transient `O(n)` hull-tree construction
space (`≤ 4 * n`) and persistent `rs.space` (`≤ 14 * n`). -/
noncomputable def buildRayShooterS (T : Terrain n) : TimeSpaceM (RayShooter n) :=
  let res := T.buildRayShooter
  TimeSpaceM.tick res.time >>= fun _ ↦
    TimeSpaceM.alloc (res.ret.space + 4 * n) >>= fun _ ↦
      TimeSpaceM.free (4 * n) >>= fun _ ↦
        pure res.ret

theorem buildRayShooterS_spec (T : Terrain n) :
    let res := T.buildRayShooterS
    res.time ≤ 2400 * n ∧
    T.ValidRayShooter res.ret ∧
    ∀ cur, (res.heap cur).1 = cur + res.ret.space ∧
      (res.heap cur).2 ≤ cur + 18 * n := by
  have hrs := T.buildRayShooter_spec
  refine ⟨hrs.1, hrs.2, fun cur ↦ ?_⟩
  simp only [buildRayShooterS, TimeSpaceM.heap_bind, TimeSpaceM.heap_tick, TimeSpaceM.heap_alloc,
    TimeSpaceM.heap_free, TimeSpaceM.heap_pure, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure]
  have hsp : T.buildRayShooter.ret.space ≤ 14 * n := hrs.2.1
  exact ⟨by omega, by omega⟩

/-- Compute `ColVis(T, P)` in `TimeSpaceM`, explicitly tracking the `O(n + m^2 + k_c)` peak
working buffers (reflected ray-shooter, bucket/sweep structures, intermediate event lists) and
returned `(vInit, evs)` footprint. -/
noncomputable def computeColVisS (T : Terrain n) (rs : RayShooter n) (pList : List (Fin n)) :
    TimeSpaceM (List (Fin n) × List (VisTransition n)) :=
  let res := T.computeColVis rs pList
  let peakAux := 21 * n + 3 * res.ret.2.length
  TimeSpaceM.tick res.time >>= fun _ ↦
    TimeSpaceM.alloc peakAux >>= fun _ ↦
      TimeSpaceM.free (peakAux - (res.ret.1.length + res.ret.2.length)) >>= fun _ ↦
        pure res.ret

theorem computeColVisS_spec (T : Terrain n) (hntc : T.NoThreeCollinear)
    {rs : RayShooter n} (hrs : T.ValidRayShooter rs)
    (pList : List (Fin n)) (hnodup : pList.Nodup) :
    let P := pList.toFinset
    let res := T.computeColVisS rs pList
    let vInit := res.ret.1
    let evs := res.ret.2
    res.time ≤ 2414 * n + (38 * Nat.clog 2 n + 34) * T.colVisComplexity P +
      (84 * Nat.clog 2 n + 80) * P.card ^ 2 + 10 ∧
    vInit.length ≤ P.card ∧
    evs.length ≤ 4 * T.colVisComplexity P + 6 * P.card ^ 2 ∧
    vInit.Nodup ∧
    (∀ i : Fin n, i ∈ vInit ↔ i ∈ P ∧ T.Visible (T.x i) T.xMin) ∧
    (∀ e ∈ evs, e.vp ∈ P ∧ e.q ∈ T.openDomain) ∧
    (∀ i ∈ P, ∀ q ∈ T.openDomain,
      ((∃ e ∈ evs, e.vp = i ∧ e.q = q ∧ e.isAppear = true) ↔
        ∃ δ > 0, (∀ t ∈ Set.Ioo (q - δ) q, ¬ T.Visible (T.x i) t) ∧
          (∀ t ∈ Set.Ioo q (q + δ), T.Visible (T.x i) t)) ∧
      ((∃ e ∈ evs, e.vp = i ∧ e.q = q ∧ e.isAppear = false) ↔
        ∃ δ > 0, (∀ t ∈ Set.Ioo (q - δ) q, T.Visible (T.x i) t) ∧
          (∀ t ∈ Set.Ioo q (q + δ), ¬ T.Visible (T.x i) t))) ∧
    (∀ a b : ℝ, T.xMin ≤ a → a < b → b ≤ T.xMax →
      (∀ e ∈ evs, e.q ∉ Set.Ioo a b) →
      ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b,
        T.visibleFinset P s = T.visibleFinset P t) ∧
    ∀ cur, (res.heap cur).1 = cur + vInit.length + evs.length ∧
      (res.heap cur).2 ≤ cur + 21 * n + 12 * T.colVisComplexity P + 18 * P.card ^ 2 := by
  have hcc := T.computeColVis_spec hntc hrs pList hnodup
  have hP_le_n : pList.toFinset.card ≤ n := by
    have := Finset.card_le_univ pList.toFinset; simpa [Fintype.card_fin] using this
  refine ⟨hcc.1, hcc.2.1, hcc.2.2.1, hcc.2.2.2.1, hcc.2.2.2.2.1, hcc.2.2.2.2.2.1,
    hcc.2.2.2.2.2.2.1, hcc.2.2.2.2.2.2.2, fun cur ↦ ?_⟩
  simp only [computeColVisS, TimeSpaceM.heap_bind, TimeSpaceM.heap_tick, TimeSpaceM.heap_alloc,
    TimeSpaceM.heap_free, TimeSpaceM.heap_pure, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure]
  have hevs_le : (T.computeColVis rs pList).ret.2.length ≤
      4 * T.colVisComplexity pList.toFinset + 6 * pList.toFinset.card ^ 2 := hcc.2.2.1
  have hv_le : (T.computeColVis rs pList).ret.1.length ≤ pList.toFinset.card := hcc.2.1
  exact ⟨by omega, by omega⟩

/-- Enumerate Euclidean bisector candidates in `TimeSpaceM`, accounting for candidate list
allocation and transient pair buffers. -/
noncomputable def bisectorCandidatesS (T : Terrain n) (rs : RayShooter n) (pList : List (Fin n)) :
    TimeSpaceM (List (ℝ × Fin n × Fin n)) :=
  let res := T.bisectorCandidates rs pList
  TimeSpaceM.tick res.time >>= fun _ ↦
    TimeSpaceM.alloc (res.ret.length + 2) >>= fun _ ↦
      TimeSpaceM.free 2 >>= fun _ ↦
        pure res.ret

theorem bisectorCandidatesS_spec (T : Terrain n) {rs : RayShooter n}
    (hrs : T.ValidRayShooter rs) (pList : List (Fin n)) (hnodup : pList.Nodup) :
    let res := T.bisectorCandidatesS rs pList
    res.time ≤ pList.length ^ 2 * (82 * Nat.clog 2 n + 38) + pList.length ∧
    res.ret.length ≤ pList.length ^ 2 ∧
    (∀ q a b, (q, a, b) ∈ res.ret →
      a ∈ pList ∧ b ∈ pList ∧ a ≠ b ∧ q ∈ T.visibleBisectorPts a b) ∧
    (∀ i ∈ pList, ∀ j ∈ pList, i ≠ j → ∀ q ∈ T.visibleBisectorPts i j,
      (q, i, j) ∈ res.ret ∨ (q, j, i) ∈ res.ret) ∧
    ∀ cur, (res.heap cur).1 = cur + res.ret.length ∧
      (res.heap cur).2 ≤ cur + pList.length ^ 2 + 2 := by
  have hbc := T.bisectorCandidates_spec hrs pList hnodup
  refine ⟨hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2, fun cur ↦ ?_⟩
  simp only [bisectorCandidatesS, TimeSpaceM.heap_bind, TimeSpaceM.heap_tick,
    TimeSpaceM.heap_alloc, TimeSpaceM.heap_free, TimeSpaceM.heap_pure, TimeSpaceM.ret_bind,
    TimeSpaceM.ret_pure]
  have hlen := hbc.2.1
  exact ⟨by omega, by omega⟩

theorem buildRayShooterS_ret (T : Terrain n) :
    T.buildRayShooterS.ret = T.buildRayShooter.ret := by rfl

theorem computeColVisS_ret (T : Terrain n) (rs : RayShooter n) (pList : List (Fin n)) :
    (T.computeColVisS rs pList).ret = (T.computeColVis rs pList).ret := by rfl

theorem bisectorCandidatesS_ret (T : Terrain n) (rs : RayShooter n) (pList : List (Fin n)) :
    (T.bisectorCandidatesS rs pList).ret = (T.bisectorCandidates rs pList).ret := by rfl

end Terrain

end EdgeEvaluators

end Papers.arxiv_2301_05049
