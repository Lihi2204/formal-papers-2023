module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Ioan Todinca,
   "On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model",
   arXiv:2304.02360, https://arxiv.org/abs/2304.02360. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

/-!
# Core Definitions for Threshold-Based Cycle Detection in CONGEST

This module defines the foundational graph-theoretic and color-coding primitives for
Fraigniaud, Luce, and Todinca (`arXiv:2304.02360`):
* cycle containment (`HasCycle`, `InCycle`, `CycleFree`, `CycleFamilyFree`) on Mathlib's
  `SimpleGraph.cycleGraph` and `SimpleGraph.Copy`;
* light and heavy vertices and cycles with respect to a degree threshold;
* layered color projections (`leftLayer`, `rightLayer`, `reflectColor`) for `2k`-color and
  `(2k + 1)`-color coding (`Option (Fin (2 * k))`, with `none` representing color `-1`);
* thresholded `color-BFS` message sets (`receivedIdsLayer`, `forwardedIdsLayer`,
  `colorBFSRejectsAt`, `colorBFSDetects`);
* well-colored paths (`WellColoredPath`), internal disjointness, merging (`MergesAt`), and the
  maximum number of internally node-disjoint well-colored paths (`maxDisjointPaths`, denoted `ρ`
  in Section 4 of `arXiv:2304.02360`).

## Main definitions

* `Papers.arxiv_2304_02360.HasCycle`, `InCycle`, `CycleFree`, `CycleFamilyFree`
* `Papers.arxiv_2304_02360.IsLight`, `IsHeavy`, `IsLightCycle`, `IsHeavyCycle`
* `Papers.arxiv_2304_02360.leftLayer`, `rightLayer`, `reflectColor`
* `Papers.arxiv_2304_02360.receivedIdsLayer`, `forwardedIdsLayer`, `colorBFSDetects`
* `Papers.arxiv_2304_02360.WellColoredPath`, `maxDisjointPaths`, `MergesAt`
-/

public section

namespace Papers.arxiv_2304_02360

open SimpleGraph Finset

/-! ### Cycle containment and `F`-freeness -/

section Cycles

variable {V : Type*}

/-- `G` contains a cycle of length `m` as a subgraph (not necessarily induced). -/
def HasCycle (G : SimpleGraph V) (m : ℕ) : Prop :=
  SimpleGraph.cycleGraph m ⊑ G

/-- Vertex `v` belongs to a cycle of length `m` in `G`. -/
def InCycle (G : SimpleGraph V) (m : ℕ) (v : V) : Prop :=
  ∃ f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) G, v ∈ Set.range f

/-- `G` is `C_m`-free, i.e., contains no `m`-cycle as a subgraph. -/
def CycleFree (G : SimpleGraph V) (m : ℕ) : Prop :=
  (SimpleGraph.cycleGraph m).Free G

/-- `G` is `F`-free for a family of cycle lengths `L : Set ℕ`. -/
def CycleFamilyFree (G : SimpleGraph V) (L : Set ℕ) : Prop :=
  ∀ m ∈ L, CycleFree G m

lemma hasCycle_iff (G : SimpleGraph V) (m : ℕ) :
    HasCycle G m ↔ Nonempty (SimpleGraph.Copy (SimpleGraph.cycleGraph m) G) := by
  rfl

lemma inCycle_iff (G : SimpleGraph V) (m : ℕ) (v : V) :
    InCycle G m v ↔ ∃ f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) G, v ∈ Set.range f := by
  rfl

lemma cycleFree_iff_not_hasCycle (G : SimpleGraph V) (m : ℕ) :
    CycleFree G m ↔ ¬ HasCycle G m := by
  rfl

lemma cycleFamilyFree_iff (G : SimpleGraph V) (L : Set ℕ) :
    CycleFamilyFree G L ↔ ∀ m ∈ L, CycleFree G m := by
  rfl

lemma hasCycle_of_copy {G : SimpleGraph V} {m : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) G) : HasCycle G m :=
  ⟨f⟩

lemma inCycle_of_copy {G : SimpleGraph V} {m : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) G) {v : V} (hv : v ∈ Set.range f) :
    InCycle G m v :=
  ⟨f, hv⟩

lemma not_hasCycle_of_cycleFree {G : SimpleGraph V} {m : ℕ} (h : CycleFree G m) :
    ¬ HasCycle G m :=
  (cycleFree_iff_not_hasCycle G m).mp h

lemma cycleGraph_adj_succ {m j : ℕ} (hm : 3 ≤ m) (hj : j + 1 < m) :
    (SimpleGraph.cycleGraph m).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  rw [Fin.val_sub]
  dsimp only
  rw [show m - j + (j + 1) = m + 1 by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add,
    Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

lemma cycleGraph_adj_zero_last {m : ℕ} (hm : 3 ≤ m) :
    (SimpleGraph.cycleGraph m).Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩ := by
  rw [SimpleGraph.cycleGraph_adj']
  left
  rw [Fin.val_sub]
  dsimp only
  rw [show m - (m - 1) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega)]

lemma hasCycle_of_inCycle {G : SimpleGraph V} {m : ℕ} {v : V} (hv : InCycle G m v) :
    HasCycle G m := by
  obtain ⟨f, _⟩ := hv
  exact ⟨f⟩

lemma not_inCycle_of_cycleFree {G : SimpleGraph V} {m : ℕ} {v : V} (h : CycleFree G m) :
    ¬ InCycle G m v :=
  fun hv ↦ h (hasCycle_of_inCycle hv)

/-- Cyclic shift automorphism of `cycleGraph m` by `a : Fin m`. -/
def cycleGraphShift {m : ℕ} [NeZero m] (a : Fin m) :
    SimpleGraph.cycleGraph m ≃g SimpleGraph.cycleGraph m where
  toEquiv := Equiv.addRight a
  map_rel_iff' := by
    intro x y
    rcases m with _ | _ | n
    · exact absurd rfl (NeZero.ne 0)
    · simp [SimpleGraph.cycleGraph_one_adj]
    · change (x + a) - (y + a) = 1 ∨ (y + a) - (x + a) = 1 ↔ x - y = 1 ∨ y - x = 1
      have h1 : (x + a) - (y + a) = x - y := by abel
      have h2 : (y + a) - (x + a) = y - x := by abel
      rw [h1, h2]

/-- Reflection automorphism of `cycleGraph m` fixing `0` and sending `j ↦ -j`. -/
def cycleGraphReflect (m : ℕ) [NeZero m] :
    SimpleGraph.cycleGraph m ≃g SimpleGraph.cycleGraph m where
  toEquiv := Equiv.neg (Fin m)
  map_rel_iff' := by
    intro x y
    rcases m with _ | _ | n
    · exact absurd rfl (NeZero.ne 0)
    · simp [SimpleGraph.cycleGraph_one_adj]
    · change (-x) - (-y) = 1 ∨ (-y) - (-x) = 1 ↔ x - y = 1 ∨ y - x = 1
      have h1 : (-x) - (-y) = y - x := by abel
      have h2 : (-y) - (-x) = x - y := by abel
      rw [h1, h2, or_comm]

lemma cycleGraphShift_apply {m : ℕ} [NeZero m] (a x : Fin m) :
    cycleGraphShift a x = x + a := by
  rfl

lemma cycleGraphReflect_apply {m : ℕ} [NeZero m] (x : Fin m) :
    cycleGraphReflect m x = -x := by
  rfl

lemma inCycle_iff_exists_copy_zero {G : SimpleGraph V} {m : ℕ} (hm : 0 < m) (v : V) :
    InCycle G m v ↔ ∃ f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) G, f ⟨0, hm⟩ = v := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  constructor
  · rintro ⟨f, i, rfl⟩
    refine ⟨f.comp (cycleGraphShift i).toCopy, ?_⟩
    have h0 : (⟨0, hm⟩ : Fin m) + i = i := by
      ext
      simp only [Fin.val_add, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
    change f (cycleGraphShift i ⟨0, hm⟩) = f i
    rw [cycleGraphShift_apply, h0]
  · rintro ⟨f, hf⟩
    exact ⟨f, ⟨0, hm⟩, hf⟩

lemma hasCycle_iff_exists_inCycle {G : SimpleGraph V} {m : ℕ} (hm : 0 < m) :
    HasCycle G m ↔ ∃ v : V, InCycle G m v := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f ⟨0, hm⟩, f, ⟨0, hm⟩, rfl⟩
  · rintro ⟨_, hv⟩
    exact hasCycle_of_inCycle hv

end Cycles

/-! ### Light and heavy vertices and cycles -/

section LightHeavy

variable {V : Type*} [Fintype V]

/-- A vertex `v` is light for degree threshold `thresh` if `deg(v) ≤ thresh`. -/
def IsLight (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℝ) (v : V) : Prop :=
  (G.degree v : ℝ) ≤ thresh

/-- A vertex `v` is heavy for degree threshold `thresh` if `deg(v) > thresh`. -/
def IsHeavy (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℝ) (v : V) : Prop :=
  thresh < (G.degree v : ℝ)

/-- The finite set of light vertices of `G` with respect to `thresh`. -/
noncomputable def lightVertices (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℝ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ IsLight G thresh v

/-- The finite set of heavy neighbors of `s` in `G` with respect to `thresh`. -/
noncomputable def heavyNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℝ) (s : V) :
    Finset V := by
  classical
  exact (G.neighborFinset s).filter fun v ↦ IsHeavy G thresh v

/-- A cycle `f` is light if all of its vertices are light. -/
def IsLightCycle (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℝ) {m : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) G) : Prop :=
  ∀ i : Fin m, IsLight G thresh (f i)

/-- A cycle `f` is heavy if at least one of its vertices is heavy. -/
def IsHeavyCycle (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℝ) {m : ℕ}
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) G) : Prop :=
  ∃ i : Fin m, IsHeavy G thresh (f i)

lemma isLight_iff {G : SimpleGraph V} [DecidableRel G.Adj] {thresh : ℝ} {v : V} :
    IsLight G thresh v ↔ (G.degree v : ℝ) ≤ thresh := by
  rfl

lemma isHeavy_iff {G : SimpleGraph V} [DecidableRel G.Adj] {thresh : ℝ} {v : V} :
    IsHeavy G thresh v ↔ thresh < (G.degree v : ℝ) := by
  rfl

lemma isLightCycle_iff {G : SimpleGraph V} [DecidableRel G.Adj] {thresh : ℝ} {m : ℕ}
    {f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) G} :
    IsLightCycle G thresh f ↔ ∀ i : Fin m, IsLight G thresh (f i) := by
  rfl

lemma isHeavyCycle_iff {G : SimpleGraph V} [DecidableRel G.Adj] {thresh : ℝ} {m : ℕ}
    {f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) G} :
    IsHeavyCycle G thresh f ↔ ∃ i : Fin m, IsHeavy G thresh (f i) := by
  rfl

lemma not_isLight_iff_isHeavy {G : SimpleGraph V} [DecidableRel G.Adj] {thresh : ℝ} {v : V} :
    ¬ IsLight G thresh v ↔ IsHeavy G thresh v := by
  simp only [IsLight, IsHeavy, not_le]

lemma not_isLightCycle_iff_isHeavyCycle {G : SimpleGraph V} [DecidableRel G.Adj] {thresh : ℝ}
    {m : ℕ} {f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) G} :
    ¬ IsLightCycle G thresh f ↔ IsHeavyCycle G thresh f := by
  simp only [IsLightCycle, IsHeavyCycle, not_forall, not_isLight_iff_isHeavy]

lemma mem_lightVertices_iff {G : SimpleGraph V} [DecidableRel G.Adj] {thresh : ℝ} {v : V} :
    v ∈ lightVertices G thresh ↔ IsLight G thresh v := by
  classical
  simp [lightVertices]

lemma mem_heavyNeighbors_iff {G : SimpleGraph V} [DecidableRel G.Adj] {thresh : ℝ} {s v : V} :
    v ∈ heavyNeighbors G thresh s ↔ G.Adj s v ∧ IsHeavy G thresh v := by
  classical
  simp [heavyNeighbors]

end LightHeavy

/-! ### Color-coding layers and reflection symmetry -/

section ColorLayers

variable {V : Type*}

/-- Lift a `2k`-coloring `V → Fin (2 * k)` into the `(2k + 1)`-coloring `V → Option (Fin (2 * k))`
where `none` represents the extra source color `-1`. -/
def liftColor {k : ℕ} (col : V → Fin (2 * k)) : V → Option (Fin (2 * k)) :=
  fun v ↦ some (col v)

lemma liftColor_apply {k : ℕ} (col : V → Fin (2 * k)) (v : V) :
    liftColor col v = some (col v) := by
  rfl

/-- Left half layer map `0, 1, ..., k` extracted from a `(2k + 1)`-coloring. -/
def leftLayer (k : ℕ) (col : V → Option (Fin (2 * k))) (v : V) : Option ℕ :=
  match col v with
  | some j => if j.val ≤ k then some j.val else none
  | none => none

/-- Right half layer map sending `0 ↦ 0`, `2k - i ↦ i` (`1 ≤ i ≤ k - 1`), and `k ↦ k`. -/
def rightLayer (k : ℕ) (col : V → Option (Fin (2 * k))) (v : V) : Option ℕ :=
  match col v with
  | some j =>
      if j.val = 0 then some 0
      else if k ≤ j.val then some (2 * k - j.val)
      else none
  | none => none

/-- Color reflection fixing `none` (`-1`), `0`, and `k`, and swapping `i ↔ 2k - i`. -/
def reflectColorVal {k : ℕ} : Option (Fin (2 * k)) → Option (Fin (2 * k))
  | none => none
  | some j =>
      if h : j.val = 0 then some j
      else some ⟨2 * k - j.val, by omega⟩

/-- Pointwise color reflection on a coloring `col : V → Option (Fin (2 * k))`. -/
def reflectColor {k : ℕ} (col : V → Option (Fin (2 * k))) : V → Option (Fin (2 * k)) :=
  fun v ↦ reflectColorVal (col v)

@[simp]
lemma reflectColorVal_none {k : ℕ} : reflectColorVal (k := k) none = none := by
  rfl

lemma reflectColorVal_involutive (k : ℕ) : Function.Involutive (reflectColorVal (k := k)) := by
  intro x
  cases x with
  | none => rfl
  | some j =>
    have hjlt := j.isLt
    by_cases h0 : j.val = 0
    · simp [reflectColorVal, h0]
    · have hne : 2 * k - j.val ≠ 0 := by omega
      simp only [reflectColorVal, h0, ↓reduceDIte, hne, Option.some.injEq, Fin.ext_iff]
      omega

lemma reflectColor_involutive (k : ℕ) :
    Function.Involutive (reflectColor (V := V) (k := k)) := by
  intro col
  funext v
  exact reflectColorVal_involutive k (col v)

lemma leftLayer_reflectColor (k : ℕ) (col : V → Option (Fin (2 * k))) :
    leftLayer k (reflectColor col) = rightLayer k col := by
  funext v
  simp only [leftLayer, rightLayer, reflectColor, reflectColorVal]
  cases h : col v with
  | none => rfl
  | some j =>
    have hjlt := j.isLt
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceDIte, ↓reduceIte]
      by_cases hjk : k ≤ j.val
      · have hle : 2 * k - j.val ≤ k := by omega
        simp [hjk, hle]
      · have hgt : ¬ (2 * k - j.val ≤ k) := by omega
        simp [hjk, hgt]

lemma rightLayer_reflectColor (k : ℕ) (col : V → Option (Fin (2 * k))) :
    rightLayer k (reflectColor col) = leftLayer k col := by
  have h := leftLayer_reflectColor k (reflectColor col)
  rw [reflectColor_involutive k col] at h
  exact h.symm

lemma leftLayer_eq_some_iff {k : ℕ} {col : V → Option (Fin (2 * k))} {v : V} {i : ℕ}
    (hi : i ≤ k) :
    leftLayer k col v = some i ↔ ∃ j : Fin (2 * k), col v = some j ∧ j.val = i := by
  simp only [leftLayer]
  cases h : col v with
  | none => simp
  | some j =>
    by_cases hjk : j.val ≤ k
    · simp only [hjk, ↓reduceIte, Option.some.injEq, exists_eq_left']
    · simp only [hjk, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
      intro j' hj' hij
      cases hj'
      omega

lemma rightLayer_eq_some_zero_iff {k : ℕ} {col : V → Option (Fin (2 * k))} {v : V} (hk : 0 < k) :
    rightLayer k col v = some 0 ↔ col v = some ⟨0, by omega⟩ := by
  simp only [rightLayer]
  cases h : col v with
  | none => simp
  | some j =>
    have hjlt := j.isLt
    by_cases hj0 : j.val = 0
    · simp [hj0, Fin.ext_iff]
    · by_cases hjk : k ≤ j.val
      · simp only [hj0, ↓reduceIte, hjk, Option.some.injEq, Fin.ext_iff, iff_false]
        omega
      · simp [hj0, hjk, Fin.ext_iff]

lemma rightLayer_eq_some_of_pos {k : ℕ} {col : V → Option (Fin (2 * k))} {v : V} {i : ℕ}
    (hi0 : 0 < i) (hik : i ≤ k) :
    rightLayer k col v = some i ↔ col v = some ⟨2 * k - i, by omega⟩ := by
  simp only [rightLayer]
  cases h : col v with
  | none => simp
  | some j =>
    have hjlt := j.isLt
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte, Option.some.injEq, Fin.ext_iff]
      constructor <;> intro h' <;> omega
    · by_cases hjk : k ≤ j.val
      · simp only [hj0, ↓reduceIte, hjk, Option.some.injEq, Fin.ext_iff]
        constructor <;> intro h' <;> omega
      · simp only [hj0, ↓reduceIte, hjk, reduceCtorEq, Option.some.injEq, Fin.ext_iff, false_iff]
        omega

lemma leftLayer_eq_none_of_col_none {k : ℕ} {col : V → Option (Fin (2 * k))} {v : V}
    (hv : col v = none) : leftLayer k col v = none := by
  simp [leftLayer, hv]

lemma rightLayer_eq_none_of_col_none {k : ℕ} {col : V → Option (Fin (2 * k))} {v : V}
    (hv : col v = none) : rightLayer k col v = none := by
  simp [rightLayer, hv]

lemma reflectColor_apply {k : ℕ} (col : V → Option (Fin (2 * k))) (v : V) :
    reflectColor col v = reflectColorVal (col v) := by
  rfl

lemma reflectColorVal_some_neg {k : ℕ} (j : Fin (2 * k)) :
    reflectColorVal (k := k) (some (-j)) = some j := by
  have hjlt := j.isLt
  have : NeZero (2 * k) := ⟨by omega⟩
  by_cases hj0 : j.val = 0
  · have hjz : j = 0 := Fin.ext hj0
    subst hjz
    simp [reflectColorVal]
  · have hjne : j ≠ 0 := fun h ↦ hj0 (by simp [h])
    have hneg_val : (-j : Fin (2 * k)).val = 2 * k - j.val := by
      rw [Fin.val_neg]
      simp [hjne]
    have hne : (-j : Fin (2 * k)).val ≠ 0 := by omega
    simp only [reflectColorVal, hne, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]
    omega

end ColorLayers

/-! ### Layered thresholded `color-BFS` message semantics -/

section LayeredBFS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Set of source identifiers received by vertex `v` at layer `i` during a thresholded layered
`color-BFS` launched from `W` with layer assignment `layer` and thresholds `T`. -/
def receivedIdsLayer (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (layer : V → Option ℕ) (T : ℕ → ℕ) : ℕ → V → Finset V
  | 0, v => if layer v = some 0 ∧ v ∈ W then {v} else ∅
  | i + 1, v =>
      if layer v = some (i + 1) then
        ((G.neighborFinset v).filter fun u ↦ layer u = some i).biUnion fun u ↦
          let s := receivedIdsLayer G W layer T i u
          if s.card ≤ T i then s else ∅
      else ∅

/-- Set of source identifiers forwarded by vertex `v` at layer `i`: equals `receivedIdsLayer` if
its cardinality does not exceed `T i`, and `∅` (abort) otherwise. -/
def forwardedIdsLayer (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (layer : V → Option ℕ) (T : ℕ → ℕ) (i : ℕ) (v : V) : Finset V :=
  let s := receivedIdsLayer G W layer T i v
  if s.card ≤ T i then s else ∅

lemma receivedIdsLayer_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (layer : V → Option ℕ) (T : ℕ → ℕ) (v : V) :
    receivedIdsLayer G W layer T 0 v = if layer v = some 0 ∧ v ∈ W then {v} else ∅ := by
  rfl

lemma receivedIdsLayer_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (layer : V → Option ℕ) (T : ℕ → ℕ) (i : ℕ) (v : V) :
    receivedIdsLayer G W layer T (i + 1) v =
      if layer v = some (i + 1) then
        ((G.neighborFinset v).filter fun u ↦ layer u = some i).biUnion fun u ↦
          forwardedIdsLayer G W layer T i u
      else ∅ := by
  rfl

lemma forwardedIdsLayer_eq_ite (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (layer : V → Option ℕ) (T : ℕ → ℕ) (i : ℕ) (v : V) :
    forwardedIdsLayer G W layer T i v =
      if (receivedIdsLayer G W layer T i v).card ≤ T i then
        receivedIdsLayer G W layer T i v
      else ∅ := by
  rfl

lemma receivedIdsLayer_eq_empty_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (layer : V → Option ℕ) (T : ℕ → ℕ) {i : ℕ} {v : V} (hv : layer v ≠ some i) :
    receivedIdsLayer G W layer T i v = ∅ := by
  cases i with
  | zero => simp [receivedIdsLayer_zero, hv]
  | succ i => simp [receivedIdsLayer_succ, hv]

lemma forwardedIdsLayer_subset_receivedIdsLayer (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (layer : V → Option ℕ) (T : ℕ → ℕ) (i : ℕ) (v : V) :
    forwardedIdsLayer G W layer T i v ⊆ receivedIdsLayer G W layer T i v := by
  rw [forwardedIdsLayer_eq_ite]
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _

lemma card_forwardedIdsLayer_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (layer : V → Option ℕ) (T : ℕ → ℕ) (i : ℕ) (v : V) :
    (forwardedIdsLayer G W layer T i v).card ≤ T i := by
  rw [forwardedIdsLayer_eq_ite]
  split_ifs with h
  · exact h
  · simp

lemma forwardedIdsLayer_subset_receivedIdsLayer_succ {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Finset V} {layer : V → Option ℕ} {T : ℕ → ℕ} {i : ℕ} {u v : V}
    (hadj : G.Adj u v) (hu : layer u = some i) (hv : layer v = some (i + 1)) :
    forwardedIdsLayer G W layer T i u ⊆ receivedIdsLayer G W layer T (i + 1) v := by
  rw [receivedIdsLayer_succ]
  simp only [hv, ↓reduceIte]
  intro w hw
  rw [mem_biUnion]
  exact ⟨u, mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr hadj.symm, hu⟩, hw⟩

lemma forwardedIdsLayer_subset_of_adj_not_abort {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Finset V} {layer : V → Option ℕ} {T : ℕ → ℕ} {i : ℕ} {u v : V}
    (hadj : G.Adj u v) (hu : layer u = some i) (hv : layer v = some (i + 1))
    (hno : (receivedIdsLayer G W layer T (i + 1) v).card ≤ T (i + 1)) :
    forwardedIdsLayer G W layer T i u ⊆ forwardedIdsLayer G W layer T (i + 1) v := by
  have hsub := forwardedIdsLayer_subset_receivedIdsLayer_succ
    (G := G) (W := W) (layer := layer) (T := T) hadj hu hv
  rw [forwardedIdsLayer_eq_ite G W layer T (i + 1) v]
  simp only [hno, ↓reduceIte]
  exact hsub

lemma receivedIdsLayer_subset_sources (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (layer : V → Option ℕ) (T : ℕ → ℕ) (i : ℕ) (v : V) :
    receivedIdsLayer G W layer T i v ⊆ W := by
  induction i generalizing v with
  | zero =>
    rw [receivedIdsLayer_zero]
    split_ifs with h
    · exact singleton_subset_iff.mpr h.2
    · exact empty_subset _
  | succ i ih =>
    rw [receivedIdsLayer_succ]
    split_ifs
    · intro w hw
      rw [mem_biUnion] at hw
      obtain ⟨u, _, hwu⟩ := hw
      exact ih u (forwardedIdsLayer_subset_receivedIdsLayer G W layer T i u hwu)
    · exact empty_subset _

/-- Vertex `v` rejects during `color-BFS(k, W)` with coloring `col` and thresholds `T` if it
receives some common identifier from both the left (`0 → 1 → ... → k`) and right
(`0 → 2k-1 → ... → k`) halves. -/
@[expose] def colorBFSRejectsAt (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (W : Finset V)
    (col : V → Option (Fin (2 * k))) (T : ℕ → ℕ) (v : V) : Prop :=
  (receivedIdsLayer G W (leftLayer k col) T k v ∩
    receivedIdsLayer G W (rightLayer k col) T k v).Nonempty

/-- `color-BFS(k, W)` detects a `2k`-cycle if at least one vertex rejects. -/
@[expose] def colorBFSDetects (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (W : Finset V)
    (col : V → Option (Fin (2 * k))) (T : ℕ → ℕ) : Prop :=
  ∃ v : V, colorBFSRejectsAt G k W col T v

instance instDecidableColorBFSRejectsAt (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (W : Finset V) (col : V → Option (Fin (2 * k))) (T : ℕ → ℕ) (v : V) :
    Decidable (colorBFSRejectsAt G k W col T v) := by
  unfold colorBFSRejectsAt
  infer_instance

instance instDecidableColorBFSDetects (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (W : Finset V) (col : V → Option (Fin (2 * k))) (T : ℕ → ℕ) :
    Decidable (colorBFSDetects G k W col T) := by
  unfold colorBFSDetects
  infer_instance

lemma colorBFSRejectsAt_reflectColor (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (W : Finset V) (col : V → Option (Fin (2 * k))) (T : ℕ → ℕ) (v : V) :
    colorBFSRejectsAt G k W (reflectColor col) T v ↔ colorBFSRejectsAt G k W col T v := by
  simp only [colorBFSRejectsAt, leftLayer_reflectColor, rightLayer_reflectColor, inter_comm]

lemma colorBFSDetects_reflectColor (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (W : Finset V) (col : V → Option (Fin (2 * k))) (T : ℕ → ℕ) :
    colorBFSDetects G k W (reflectColor col) T ↔ colorBFSDetects G k W col T := by
  simp only [colorBFSDetects, colorBFSRejectsAt_reflectColor]

end LayeredBFS

/-! ### Well-colored paths, internal disjointness, merging, and `ρ` (`maxDisjointPaths`) -/

section WellColoredPaths

variable {V : Type*}

/-- A well-colored path `s, w_0, w_1, ..., w_{i-1}, t` from `s` to `t` with internal vertices
colored `0, 1, ..., i - 1` under `layer`. -/
@[ext]
structure WellColoredPath (G : SimpleGraph V) (layer : V → Option ℕ) (i : ℕ) (s t : V) where
  /-- The `i` internal vertices `w_0, ..., w_{i-1}`. -/
  vert : Fin i → V
  /-- Internal vertex `j` has layer color `j`. -/
  color_vert : ∀ j : Fin i, layer (vert j) = some j.val
  /-- The source `s` is adjacent to `w_0`. -/
  adj_start : ∀ h : 0 < i, G.Adj s (vert ⟨0, h⟩)
  /-- Consecutive internal vertices `w_j` and `w_{j+1}` are adjacent. -/
  adj_step : ∀ (j : ℕ) (h : j + 1 < i), G.Adj (vert ⟨j, by omega⟩) (vert ⟨j + 1, h⟩)
  /-- The last internal vertex `w_{i-1}` is adjacent to `t`. -/
  adj_end : ∀ h : 0 < i, G.Adj (vert ⟨i - 1, by omega⟩) t

namespace WellColoredPath

lemma vert_injective {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ} {s t : V}
    (p : WellColoredPath G layer i s t) : Function.Injective p.vert := by
  intro j₁ j₂ h
  have hc := congrArg layer h
  rw [p.color_vert j₁, p.color_vert j₂] at hc
  exact Fin.ext (Option.some.inj hc)

/-- Two well-colored paths (possibly from different sources) are internally node-disjoint if they
share no internal vertex. -/
def InternallyDisjoint {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ} {s₁ s₂ t : V}
    (p : WellColoredPath G layer i s₁ t) (q : WellColoredPath G layer i s₂ t) : Prop :=
  ∀ j : Fin i, p.vert j ≠ q.vert j

lemma internallyDisjoint_iff {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ} {s₁ s₂ t : V}
    (p : WellColoredPath G layer i s₁ t) (q : WellColoredPath G layer i s₂ t) :
    p.InternallyDisjoint q ↔ ∀ j : Fin i, p.vert j ≠ q.vert j := by
  rfl

lemma internallyDisjoint_iff_forall_ne {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ}
    {s₁ s₂ t : V} (p : WellColoredPath G layer i s₁ t) (q : WellColoredPath G layer i s₂ t) :
    p.InternallyDisjoint q ↔ ∀ j₁ j₂ : Fin i, p.vert j₁ ≠ q.vert j₂ := by
  constructor
  · intro h j₁ j₂ heq
    have hc := congrArg layer heq
    rw [p.color_vert j₁, q.color_vert j₂] at hc
    have hj : j₁ = j₂ := Fin.ext (Option.some.inj hc)
    subst hj
    exact h j₁ heq
  · intro h j
    exact h j j

lemma internallyDisjoint_symm {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ}
    {s₁ s₂ t : V} {p : WellColoredPath G layer i s₁ t} {q : WellColoredPath G layer i s₂ t}
    (h : p.InternallyDisjoint q) : q.InternallyDisjoint p :=
  fun j heq ↦ h j heq.symm

/-- Two well-colored paths merge at color `j` if they are node-disjoint at all colors `< j` and
coincide at color `j`. -/
def MergesAt {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ} {s₁ s₂ t : V}
    (p : WellColoredPath G layer i s₁ t) (q : WellColoredPath G layer i s₂ t) (j : Fin i) : Prop :=
  (∀ r : Fin i, r < j → p.vert r ≠ q.vert r) ∧ p.vert j = q.vert j

lemma mergesAt_iff {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ} {s₁ s₂ t : V}
    (p : WellColoredPath G layer i s₁ t) (q : WellColoredPath G layer i s₂ t) (j : Fin i) :
    p.MergesAt q j ↔ (∀ r : Fin i, r < j → p.vert r ≠ q.vert r) ∧ p.vert j = q.vert j := by
  rfl

lemma exists_mergesAt_of_not_internallyDisjoint {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ}
    {s₁ s₂ t : V} {p : WellColoredPath G layer i s₁ t} {q : WellColoredPath G layer i s₂ t}
    (h : ¬ p.InternallyDisjoint q) : ∃ j : Fin i, p.MergesAt q j := by
  classical
  simp only [InternallyDisjoint, not_forall, not_not] at h
  have hne : (Finset.univ.filter fun j : Fin i ↦ p.vert j = q.vert j).Nonempty := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  let j₀ := (Finset.univ.filter fun j : Fin i ↦ p.vert j = q.vert j).min' hne
  refine ⟨j₀, ?_, (mem_filter.mp (Finset.min'_mem _ hne)).2⟩
  intro r hr heq
  have hle : j₀ ≤ r := Finset.min'_le _ r (mem_filter.mpr ⟨mem_univ r, heq⟩)
  exact not_lt_of_ge hle hr

/-- The finite set of internal vertices of a well-colored path `p`. -/
def internalFinset [DecidableEq V] {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ} {s t : V}
    (p : WellColoredPath G layer i s t) : Finset V :=
  Finset.univ.image p.vert

lemma mem_internalFinset_iff [DecidableEq V] {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ}
    {s t : V} (p : WellColoredPath G layer i s t) (v : V) :
    v ∈ p.internalFinset ↔ ∃ j : Fin i, p.vert j = v := by
  simp [internalFinset]

lemma card_internalFinset [DecidableEq V] {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ}
    {s t : V} (p : WellColoredPath G layer i s t) :
    p.internalFinset.card = i := by
  rw [internalFinset, Finset.card_image_of_injective _ p.vert_injective, Finset.card_fin]

lemma disjoint_internalFinset_iff [DecidableEq V] {G : SimpleGraph V} {layer : V → Option ℕ}
    {i : ℕ} {s₁ s₂ t : V} (p : WellColoredPath G layer i s₁ t)
    (q : WellColoredPath G layer i s₂ t) :
    Disjoint p.internalFinset q.internalFinset ↔ p.InternallyDisjoint q := by
  rw [Finset.disjoint_left, internallyDisjoint_iff_forall_ne]
  constructor
  · intro h j₁ j₂ heq
    exact h ((mem_internalFinset_iff p _).mpr ⟨j₁, rfl⟩)
      ((mem_internalFinset_iff q _).mpr ⟨j₂, heq.symm⟩)
  · intro h v hv1 hv2
    obtain ⟨j₁, rfl⟩ := (mem_internalFinset_iff p v).mp hv1
    obtain ⟨j₂, hj₂⟩ := (mem_internalFinset_iff q _).mp hv2
    exact h j₁ j₂ hj₂.symm

end WellColoredPath

/-- Predicate stating that there exist `m` pairwise internally node-disjoint well-colored paths
from `s` to `t` at layer depth `i`. -/
def HasDisjointWellColoredPaths (G : SimpleGraph V) (layer : V → Option ℕ) (i : ℕ)
    (s t : V) (m : ℕ) : Prop :=
  ∃ P : Fin m → WellColoredPath G layer i s t,
    ∀ a b : Fin m, a ≠ b → (P a).InternallyDisjoint (P b)

lemma hasDisjointWellColoredPaths_iff (G : SimpleGraph V) (layer : V → Option ℕ) (i : ℕ)
    (s t : V) (m : ℕ) :
    HasDisjointWellColoredPaths G layer i s t m ↔
      ∃ P : Fin m → WellColoredPath G layer i s t,
        ∀ a b : Fin m, a ≠ b → (P a).InternallyDisjoint (P b) := by
  rfl

lemma hasDisjointWellColoredPaths_zero (G : SimpleGraph V) (layer : V → Option ℕ) (i : ℕ)
    (s t : V) : HasDisjointWellColoredPaths G layer i s t 0 :=
  ⟨fun a ↦ a.elim0, fun a ↦ a.elim0⟩

lemma hasDisjointWellColoredPaths_mono {G : SimpleGraph V} {layer : V → Option ℕ} {i : ℕ}
    {s t : V} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (h : HasDisjointWellColoredPaths G layer i s t m₂) :
    HasDisjointWellColoredPaths G layer i s t m₁ := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun a ↦ P (Fin.castLE hle a), fun a b hab ↦ hP _ _ ?_⟩
  intro heq
  exact hab (Fin.ext (by simpa using congrArg Fin.val heq))

lemma hasDisjointWellColoredPaths_le_card [Fintype V] {G : SimpleGraph V} {layer : V → Option ℕ}
    {i : ℕ} (hi : 0 < i) {s t : V} {m : ℕ}
    (h : HasDisjointWellColoredPaths G layer i s t m) :
    m ≤ Fintype.card V := by
  obtain ⟨P, hP⟩ := h
  have hinj : Function.Injective (fun a : Fin m ↦ (P a).vert ⟨0, hi⟩) := by
    intro a b hab
    by_contra hne
    exact hP a b hne ⟨0, hi⟩ hab
  simpa using Fintype.card_le_of_injective _ hinj

/-- Maximum number of pairwise internally node-disjoint well-colored paths from `s` to `t` of
depth `i` (denoted `ρ` in Section 4 of `arXiv:2304.02360`). Returns `0` when `i = 0`. -/
noncomputable def maxDisjointPaths [Fintype V] (G : SimpleGraph V) (layer : V → Option ℕ)
    (i : ℕ) (s t : V) : ℕ := by
  classical
  exact if 0 < i then
    ((Finset.range (Fintype.card V + 1)).filter
      fun m ↦ HasDisjointWellColoredPaths G layer i s t m).max'
      ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),
        hasDisjointWellColoredPaths_zero G layer i s t⟩⟩
  else 0

lemma hasDisjointWellColoredPaths_maxDisjointPaths [Fintype V] (G : SimpleGraph V)
    (layer : V → Option ℕ) {i : ℕ} (hi : 0 < i) (s t : V) :
    HasDisjointWellColoredPaths G layer i s t (maxDisjointPaths G layer i s t) := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.range (Fintype.card V + 1)).filter
      fun m ↦ HasDisjointWellColoredPaths G layer i s t m)
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),
      hasDisjointWellColoredPaths_zero G layer i s t⟩⟩
  have hval : maxDisjointPaths G layer i s t =
      ((Finset.range (Fintype.card V + 1)).filter
        fun m ↦ HasDisjointWellColoredPaths G layer i s t m).max'
        ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),
          hasDisjointWellColoredPaths_zero G layer i s t⟩⟩ := by
    simp [maxDisjointPaths, hi]
  rw [hval]
  exact (mem_filter.mp hmem).2

lemma le_maxDisjointPaths_of_hasDisjoint [Fintype V] {G : SimpleGraph V}
    {layer : V → Option ℕ} {i : ℕ} (hi : 0 < i) {s t : V} {m : ℕ}
    (hm : HasDisjointWellColoredPaths G layer i s t m) :
    m ≤ maxDisjointPaths G layer i s t := by
  classical
  have hval : maxDisjointPaths G layer i s t =
      ((Finset.range (Fintype.card V + 1)).filter
        fun m ↦ HasDisjointWellColoredPaths G layer i s t m).max'
        ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),
          hasDisjointWellColoredPaths_zero G layer i s t⟩⟩ := by
    simp [maxDisjointPaths, hi]
  rw [hval]
  exact Finset.le_max' _ m (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hasDisjointWellColoredPaths_le_card hi hm)), hm⟩)

lemma lt_maxDisjointPaths_iff [Fintype V] {G : SimpleGraph V} {layer : V → Option ℕ}
    {i : ℕ} (hi : 0 < i) {s t : V} {b : ℕ} :
    b < maxDisjointPaths G layer i s t ↔
      HasDisjointWellColoredPaths G layer i s t (b + 1) := by
  constructor
  · intro hlt
    exact hasDisjointWellColoredPaths_mono (Nat.succ_le_of_lt hlt)
      (hasDisjointWellColoredPaths_maxDisjointPaths G layer hi s t)
  · intro h
    exact Nat.lt_of_succ_le (le_maxDisjointPaths_of_hasDisjoint hi h)

lemma maxDisjointPaths_le_iff [Fintype V] {G : SimpleGraph V} {layer : V → Option ℕ}
    {i : ℕ} (hi : 0 < i) {s t : V} {b : ℕ} :
    maxDisjointPaths G layer i s t ≤ b ↔
      ¬ HasDisjointWellColoredPaths G layer i s t (b + 1) := by
  rw [← not_lt, lt_maxDisjointPaths_iff hi]

end WellColoredPaths

end Papers.arxiv_2304_02360
