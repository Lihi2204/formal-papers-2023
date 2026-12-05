module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuma Tateiri, "Efficient Exact
   Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron", arXiv:2306.02559,
   https://arxiv.org/abs/2306.02559, DOI: https://doi.org/10.1142/S0218195923500048. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.AVLTree.Basic
public import CslibFrontier.DataStructure.AVLTree.Erase
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Output-Sensitive Complexity of Geodesic Interval Tree Construction (Section 7)

This module formalizes Section 7 (**Theorem 7.1**, `main.tex:815–820`) of Kazuma Tateiri,
*"Efficient Exact Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron"*
(`arXiv:2306.02559`): constructing a complete or reduced geodesic interval tree `𝒯` containing
`N = |𝒯|` intervals runs in `O(N log N)` time and `O(N)` space.

Both the event priority queue `Q` (Section 5, Algorithms 1–4 & 6) and the per-vertex balanced
binary search trees storing incoming angles modulo `τ` for reduced-GIT angle reduction
(Section 6.2, Algorithm 7) are realized directly using the verified balanced AVL trees of
`CslibFrontier.DataStructure.AVLTree` (`Cslib.DataStructure.AVLTree`), with explicit
node-visit cost accounting bounded via `AVLTree.Valid.cachedHeight_le_two_mul_log`.

## Main definitions

* `Papers.arxiv_2306_02559.avlMaximum`, `avlPredecessor`, `avlMaximumVisits`,
  `avlPredecessorVisits`: symmetric maximum and strict-predecessor queries on
  `Cslib.DataStructure.AVLTree` and their node-visit counts.
* `Papers.arxiv_2306_02559.circularAngleNeighbors`, `circularAngleOpCost`: cyclic adjacent
  incoming-angle lookup and insertion on a vertex's AVL tree (Algorithm 7).
* `Papers.arxiv_2306_02559.EventKey`, `pqPush`, `pqPop`, `pqPushList`: AVL-backed event
  priority queue operations and exact visit-cost accounting.
* `Papers.arxiv_2306_02559.GITMode`, `GITState`, `GITTrace`: operational execution model
  covering both complete (Algorithms 1–4) and reduced (Algorithms 6–7) geodesic interval tree
  construction, tracking generated intervals, processed/pushed events, AVL queue and angle-BST
  states, accumulated time cost, and peak space.
* `Papers.arxiv_2306_02559.gitTimeUpperBound`, `gitSpaceUpperBound`: explicit non-asymptotic
  `O(N log N)` time and `O(N)` space upper bounds.

## Main results

* `Papers.arxiv_2306_02559.avlMaximum_spec`, `avlPredecessor_spec`,
  `avlMaximumVisits_le_cachedHeight`, `avlPredecessorVisits_le_cachedHeight`: correctness and
  height-bounded cost of maximum and predecessor queries on valid AVL trees.
* `Papers.arxiv_2306_02559.circularAngleNeighbors_spec`, `circularAngleOpCost_le`: exact
  specification and `O(log(|T| + 1))` cost of circular angle BST operations.
* `Papers.arxiv_2306_02559.GITTrace.timeCost_le`, `GITTrace.peakSpace_le`: exact
  non-asymptotic bounds `timeCost ≤ N * (9 + 36 * Nat.log 2 (2 * N + 1))` and `peakSpace ≤ 3 * N`
  for every complete or reduced execution generating `N` intervals.
* `Papers.arxiv_2306_02559.gitTimeUpperBound_isBigO`, `gitSpaceUpperBound_isBigO`,
  `git_family_time_isBigO`, `git_family_space_isBigO`: **Theorem 7.1** (`O(N log N)` time and
  `O(N)` space in Mathlib's `Asymptotics.IsBigO`).
-/

public section

namespace Papers.arxiv_2306_02559

open Cslib.DataStructure
open Cslib.DataStructure.OrderedSet

/-! ### Symmetric AVL Maximum and Strict-Predecessor Operations -/

section AVLSymmetric

variable {α : Type*} [LinearOrder α]

/-- Maximum key in an AVL tree, descending along the right spine. -/
def avlMaximum : AVLTree α → Option α
  | .nil => none
  | .node a _ _ r => (avlMaximum r).or (some a)

/-- Strict predecessor of `x` in an AVL tree: greatest stored key strictly less than `x`. -/
def avlPredecessor (x : α) : AVLTree α → Option α
  | .nil => none
  | .node a _ l r => if a < x then (avlPredecessor x r).or (some a) else avlPredecessor x l

/-- Internal-node visits performed by `avlMaximum`. -/
def avlMaximumVisits : AVLTree α → ℕ
  | .nil => 0
  | .node _ _ _ r => 1 + avlMaximumVisits r

/-- Internal-node visits performed by `avlPredecessor`. -/
def avlPredecessorVisits (x : α) : AVLTree α → ℕ
  | .nil => 0
  | .node a _ l r => 1 + if a < x then avlPredecessorVisits x r else avlPredecessorVisits x l

omit [LinearOrder α] in
@[simp]
theorem avlMaximum_nil : avlMaximum (.nil : AVLTree α) = none := by rfl

omit [LinearOrder α] in
@[simp]
theorem avlMaximum_node (a : α) (h : ℕ) (l r : AVLTree α) :
    avlMaximum (.node a h l r) = (avlMaximum r).or (some a) := by rfl

@[simp]
theorem avlPredecessor_nil (x : α) : avlPredecessor x (.nil : AVLTree α) = none := by rfl

@[simp]
theorem avlPredecessor_node (x a : α) (h : ℕ) (l r : AVLTree α) :
    avlPredecessor x (.node a h l r) =
      if a < x then (avlPredecessor x r).or (some a) else avlPredecessor x l := by rfl

/-- Rightmost descent returns the greatest key stored in an ordered AVL tree. -/
theorem avlMaximum_spec {t : AVLTree α} (ht : t.Ordered) :
    GreatestResult t.elements (avlMaximum t) := by
  induction t with
  | nil => rfl
  | node a h l r _ ihr =>
    obtain ⟨_, hr, hla, har⟩ := ht
    have ih := ihr hr
    cases he : avlMaximum r with
    | none =>
      simp only [he, GreatestResult] at ih
      simp only [avlMaximum_node, he, Option.or, GreatestResult]
      refine ⟨by simp, ?_⟩
      intro b hb
      rcases AVLTree.mem_elements_node.mp hb with rfl | hb | hb
      · exact le_rfl
      · exact (hla b hb).le
      · simp [ih] at hb
    | some b =>
      simp only [he, GreatestResult] at ih
      simp only [avlMaximum_node, he, Option.or, GreatestResult]
      refine ⟨by simp [ih.1], ?_⟩
      intro c hc
      rcases AVLTree.mem_elements_node.mp hc with rfl | hc | hc
      · exact (har b ih.1).le
      · exact (lt_trans (hla c hc) (har b ih.1)).le
      · exact ih.2 c hc

/-- `avlPredecessor x t` returns the greatest key in `t` strictly less than `x`, or `none`. -/
theorem avlPredecessor_spec {t : AVLTree α} (ht : t.Ordered) (x : α) :
    GreatestResult (t.elements.filter (· < x)) (avlPredecessor x t) := by
  induction t with
  | nil => rfl
  | node a h l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    simp only [avlPredecessor_node]
    split_ifs with hax
    · have ih := ihr hr
      cases he : avlPredecessor x r with
      | none =>
        simp only [he, GreatestResult] at ih
        simp only [Option.or, GreatestResult]
        refine ⟨by simp [hax], ?_⟩
        intro b hb
        obtain ⟨hb, hbx⟩ := Finset.mem_filter.mp hb
        rcases AVLTree.mem_elements_node.mp hb with rfl | hb | hb
        · exact le_rfl
        · exact (hla b hb).le
        · have : b ∈ r.elements.filter (· < x) := Finset.mem_filter.mpr ⟨hb, hbx⟩
          simp [ih] at this
      | some b =>
        simp only [he, GreatestResult] at ih
        simp only [Option.or, GreatestResult]
        obtain ⟨hbr, hbx⟩ := Finset.mem_filter.mp ih.1
        refine ⟨by simp [hbr, hbx], ?_⟩
        intro c hc
        obtain ⟨hc, hcx⟩ := Finset.mem_filter.mp hc
        rcases AVLTree.mem_elements_node.mp hc with rfl | hc | hc
        · exact (har b hbr).le
        · exact (lt_trans (hla c hc) (har b hbr)).le
        · exact ih.2 c (Finset.mem_filter.mpr ⟨hc, hcx⟩)
    · have hfilt : (AVLTree.node a h l r).elements.filter (· < x) = l.elements.filter (· < x) := by
        ext b
        simp only [Finset.mem_filter, AVLTree.mem_elements_node]
        constructor
        · rintro ⟨rfl | hbl | hbr, hbx⟩
          · exact absurd hbx hax
          · exact ⟨hbl, hbx⟩
          · exact absurd (lt_trans (har b hbr) hbx) hax
        · rintro ⟨hbl, hbx⟩
          exact ⟨Or.inr (Or.inl hbl), hbx⟩
      rw [hfilt]
      exact ihl hl

omit [LinearOrder α] in
/-- `avlMaximum` visits at most `t.cachedHeight` internal nodes. -/
theorem avlMaximumVisits_le_cachedHeight {t : AVLTree α} (hc : t.HeightConsistent) :
    avlMaximumVisits t ≤ t.cachedHeight := by
  induction t with
  | nil => exact le_rfl
  | node a h l r _ ihr =>
    obtain ⟨hh, _, hcr⟩ := hc
    simp only [avlMaximumVisits, AVLTree.cachedHeight_node, hh]
    have := ihr hcr
    omega

/-- `avlPredecessor` visits at most `t.cachedHeight` internal nodes. -/
theorem avlPredecessorVisits_le_cachedHeight {t : AVLTree α} (hc : t.HeightConsistent) (x : α) :
    avlPredecessorVisits x t ≤ t.cachedHeight := by
  induction t with
  | nil => exact le_rfl
  | node a h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    simp only [avlPredecessorVisits, AVLTree.cachedHeight_node, hh]
    split_ifs
    · have := ihr hcr; omega
    · have := ihl hcl; omega

/-- A valid AVL tree with at most `M` nodes has cached height at most `2 * Nat.log 2 (M + 1)`. -/
theorem valid_cachedHeight_le_two_mul_log {t : AVLTree α} (ht : t.Valid) {M : ℕ}
    (hM : t.numNodes ≤ M) : t.cachedHeight ≤ 2 * Nat.log 2 (M + 1) := by
  have h1 := ht.cachedHeight_le_two_mul_log
  rw [AVLTree.card_elements ht.ordered] at h1
  exact h1.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.succ_le_succ hM)))

/-- Inserting a key into a valid AVL tree increases `numNodes` by at most `1`. -/
theorem numNodes_insert_le {t : AVLTree α} (ht : t.Valid) (x : α) :
    (t.insert x).numNodes ≤ t.numNodes + 1 := by
  have hv := AVLTree.valid_insert ht x
  rw [← AVLTree.card_elements hv.ordered, ← AVLTree.card_elements ht.ordered,
    AVLTree.elements_insert]
  exact Finset.card_insert_le x t.elements

/-- Erasing a present key from a valid AVL tree decreases `numNodes` by exactly `1`. -/
theorem numNodes_erase_of_mem {t : AVLTree α} (ht : t.Valid) {x : α} (hx : x ∈ t.elements) :
    (t.erase x).numNodes + 1 = t.numNodes := by
  have hv := AVLTree.valid_erase ht x
  rw [← AVLTree.card_elements hv.ordered, ← AVLTree.card_elements ht.ordered,
    AVLTree.elements_erase ht.ordered x, Finset.card_erase_add_one hx]

end AVLSymmetric

/-! ### Circular BST Angle Lookup and Insertion (Algorithm 7, Section 7) -/

/-- Cyclic adjacent incoming-angle query `(prev, next)` on a hyperbolic vertex's balanced BST:
returns the cyclic predecessor `(avlPredecessor α t).or (avlMaximum t)` and cyclic successor
`(t.successor α).or t.minimum` of `α`. -/
noncomputable def circularAngleNeighbors (α : ℝ) (t : AVLTree ℝ) : Option ℝ × Option ℝ :=
  ((avlPredecessor α t).or (avlMaximum t), (t.successor α).or t.minimum)

/-- Exact AVL operation cost of Algorithm 7's angle query and insertion at a hyperbolic vertex:
membership check (for duplicate-angle detection), cyclic predecessor (`avlPredecessor` +
`avlMaximum`), cyclic successor (`successor` + `minimum`), and insertion (`insert`), plus 1 unit
of constant-time arithmetic overhead. -/
noncomputable def circularAngleOpCost (α : ℝ) (t : AVLTree ℝ) : ℕ :=
  1 + t.searchVisits α + avlPredecessorVisits α t + avlMaximumVisits t +
    t.successorVisits α + t.minimumVisits + t.searchVisits α

/-- Specification of `circularAngleNeighbors`: on any ordered AVL tree `t`, the first component
is the greatest stored key `< α` if one exists and otherwise the greatest stored key; the second
component is the least stored key `> α` if one exists and otherwise the least stored key. -/
theorem circularAngleNeighbors_spec {t : AVLTree ℝ} (ht : t.Ordered) (α : ℝ) :
    ((∃ y ∈ t.elements, y < α) →
        GreatestResult (t.elements.filter (· < α)) (circularAngleNeighbors α t).1) ∧
      ((∀ y ∈ t.elements, α ≤ y) →
        GreatestResult t.elements (circularAngleNeighbors α t).1) ∧
      ((∃ y ∈ t.elements, α < y) →
        LeastResult (t.elements.filter (α < ·)) (circularAngleNeighbors α t).2) ∧
      ((∀ y ∈ t.elements, y ≤ α) →
        LeastResult t.elements (circularAngleNeighbors α t).2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨y, hy, hlt⟩
    have hpred := avlPredecessor_spec ht α
    cases hp : avlPredecessor α t with
    | none =>
      simp only [hp, GreatestResult] at hpred
      have : y ∈ t.elements.filter (· < α) := Finset.mem_filter.mpr ⟨hy, hlt⟩
      simp [hpred] at this
    | some p =>
      simp only [circularAngleNeighbors, hp, Option.or]
      simpa [hp] using hpred
  · intro hall
    have hpred := avlPredecessor_spec ht α
    have hp : avlPredecessor α t = none := by
      cases hp' : avlPredecessor α t with
      | none => rfl
      | some p =>
        simp only [hp', GreatestResult] at hpred
        obtain ⟨hp_mem, hp_lt⟩ := Finset.mem_filter.mp hpred.1
        exact absurd hp_lt (not_lt.mpr (hall p hp_mem))
    simp only [circularAngleNeighbors, hp, Option.or]
    exact avlMaximum_spec ht
  · rintro ⟨y, hy, hlt⟩
    have hsucc := AVLTree.successor_spec ht α
    cases hs : t.successor α with
    | none =>
      simp only [hs, LeastResult] at hsucc
      have : y ∈ t.elements.filter (α < ·) := Finset.mem_filter.mpr ⟨hy, hlt⟩
      simp [hsucc] at this
    | some q =>
      simp only [circularAngleNeighbors, hs, Option.or]
      simpa [hs] using hsucc
  · intro hall
    have hsucc := AVLTree.successor_spec ht α
    have hs : t.successor α = none := by
      cases hs' : t.successor α with
      | none => rfl
      | some q =>
        simp only [hs', LeastResult] at hsucc
        obtain ⟨hq_mem, hq_gt⟩ := Finset.mem_filter.mp hsucc.1
        exact absurd hq_gt (not_lt.mpr (hall q hq_mem))
    simp only [circularAngleNeighbors, hs, Option.or]
    exact AVLTree.minimum_spec ht

/-- Every circular angle BST query + insertion on a valid tree of size `≤ M` costs at most
`1 + 12 * Nat.log 2 (M + 1)` operations (`O(log M)`). -/
theorem circularAngleOpCost_le {t : AVLTree ℝ} (ht : t.Valid) (α : ℝ) {M : ℕ}
    (hM : t.numNodes ≤ M) :
    circularAngleOpCost α t ≤ 1 + 12 * Nat.log 2 (M + 1) := by
  have hc := ht.heightConsistent
  have h1 := AVLTree.searchVisits_le_cachedHeight hc α
  have h2 := avlPredecessorVisits_le_cachedHeight hc α
  have h3 := avlMaximumVisits_le_cachedHeight hc
  have h4 := AVLTree.successorVisits_le_cachedHeight hc α
  have h5 := AVLTree.minimumVisits_le_cachedHeight hc
  have hh := valid_cachedHeight_le_two_mul_log ht hM
  unfold circularAngleOpCost
  omega

/-! ### AVL-Backed Event Priority Queue (Algorithms 1–4 & 6) -/

/-- Discriminator between the two event types in the geodesic interval tree event queue
(Section 5, `main.tex:355–366`). -/
inductive EventKind where
  | edge
  | vertex
  deriving DecidableEq

/-- Priority-queue key for an event in the geodesic interval tree algorithm: ordered primarily by
occurrence time `time`, breaking ties deterministically by interval identifier `intervalId` and
event kind `kind`. -/
@[ext]
structure EventKey where
  /-- Occurrence time (`distance + depth`). -/
  time : ℝ
  /-- Identifier of the interval associated with this event. -/
  intervalId : ℕ
  /-- Whether this event is an edge event or a vertex event. -/
  kind : EventKind

/-- Total-order encoding of `EventKey` into lexicographic triples `ℝ ×ₗ ℕ ×ₗ Bool`. -/
def EventKey.toLexKey (e : EventKey) : ℝ ×ₗ ℕ ×ₗ Bool :=
  toLex (e.time, toLex (e.intervalId, e.kind == .vertex))

theorem EventKey.toLexKey_injective : Function.Injective EventKey.toLexKey := by
  intro a b h
  have h1 := congrArg (fun p => (ofLex p).1) h
  have h2 := congrArg (fun p => (ofLex (ofLex p).2).1) h
  have h3 := congrArg (fun p => (ofLex (ofLex p).2).2) h
  dsimp only [EventKey.toLexKey, ofLex_toLex] at h1 h2 h3
  ext
  · exact h1
  · exact h2
  · cases ha : a.kind <;> cases hb : b.kind <;> simp_all

noncomputable instance : LinearOrder EventKey :=
  LinearOrder.lift' EventKey.toLexKey EventKey.toLexKey_injective

/-- Strict occurrence-time comparison implies `EventKey` order. -/
theorem EventKey.le_of_time_lt {a b : EventKey} (h : a.time < b.time) : a ≤ b :=
  le_of_lt (Prod.Lex.left _ _ h)

/-- Push an event into the AVL-backed priority queue. -/
noncomputable def pqPush (e : EventKey) (q : AVLTree EventKey) : AVLTree EventKey :=
  q.insert e

@[simp]
theorem pqPush_elements (e : EventKey) (q : AVLTree EventKey) :
    (pqPush e q).elements = Insert.insert e q.elements :=
  AVLTree.elements_insert e q

/-- Exact cost of pushing an event into the AVL priority queue. -/
noncomputable def pqPushCost (e : EventKey) (q : AVLTree EventKey) : ℕ :=
  1 + q.searchVisits e

/-- Pop the minimum-time event from the AVL-backed priority queue. -/
noncomputable def pqPop (q : AVLTree EventKey) : Option (EventKey × AVLTree EventKey) :=
  match q.minimum with
  | none => none
  | some e => some (e, q.erase e)

/-- If `e` is the minimum element of an ordered AVL priority queue `q`, then `pqPop q` returns
`some (e, q.erase e)` and the remaining key set is `q.elements.erase e`. -/
theorem pqPop_of_leastResult {q : AVLTree EventKey} (hq : q.Ordered) {e : EventKey}
    (hle : LeastResult q.elements (some e)) :
    pqPop q = some (e, q.erase e) ∧ (q.erase e).elements = q.elements.erase e := by
  have hmin : q.minimum = some e := by
    rw [(AVLTree.minimum_spec hq).eq_least, hle.eq_least]
  exact ⟨by unfold pqPop; simp [hmin], AVLTree.elements_erase hq e⟩

/-- Exact cost of popping the minimum event from the AVL priority queue. -/
noncomputable def pqPopCost (q : AVLTree EventKey) : ℕ :=
  1 + q.minimumVisits + match q.minimum with | none => 0 | some e => q.eraseVisits e

/-- Sequentially push a list of events into the AVL priority queue, returning the updated queue
and the sum of exact push costs. -/
noncomputable def pqPushList : List EventKey → AVLTree EventKey → AVLTree EventKey × ℕ
  | [], q => (q, 0)
  | e :: es, q =>
    let res := pqPushList es (pqPush e q)
    (res.1, pqPushCost e q + res.2)

theorem pqPushList_elements (es : List EventKey) (q : AVLTree EventKey) :
    (pqPushList es q).1.elements = es.toFinset ∪ q.elements := by
  induction es generalizing q with
  | nil => simp [pqPushList]
  | cons e es ih =>
    simp only [pqPushList, ih, pqPush_elements, List.toFinset_cons]
    ext x
    simp

theorem pqPush_valid {q : AVLTree EventKey} (hq : q.Valid) (e : EventKey) :
    (pqPush e q).Valid :=
  AVLTree.valid_insert hq e

theorem pqPush_numNodes_le {q : AVLTree EventKey} (hq : q.Valid) (e : EventKey) :
    (pqPush e q).numNodes ≤ q.numNodes + 1 :=
  numNodes_insert_le hq e

theorem pqPushCost_le {q : AVLTree EventKey} (hq : q.Valid) (e : EventKey) {M : ℕ}
    (hM : q.numNodes ≤ M) : pqPushCost e q ≤ 1 + 2 * Nat.log 2 (M + 1) := by
  have h1 := AVLTree.searchVisits_le_cachedHeight hq.heightConsistent e
  have hh := valid_cachedHeight_le_two_mul_log hq hM
  unfold pqPushCost
  omega

/-- Popping from a valid AVL priority queue returns the minimum-key event, preserves AVL validity,
reduces node count by `1`, and costs at most `1 + 4 * Nat.log 2 (M + 1)`. -/
theorem pqPop_spec {q : AVLTree EventKey} (hq : q.Valid) {e : EventKey} {q' : AVLTree EventKey}
    (hpop : pqPop q = some (e, q')) {M : ℕ} (hM : q.numNodes ≤ M) :
    LeastResult q.elements (some e) ∧ q'.Valid ∧ q'.numNodes + 1 = q.numNodes ∧
      pqPopCost q ≤ 1 + 4 * Nat.log 2 (M + 1) := by
  unfold pqPop at hpop
  cases hmin : q.minimum with
  | none => simp [hmin] at hpop
  | some m =>
    simp only [hmin, Option.some.injEq, Prod.mk.injEq] at hpop
    obtain ⟨rfl, rfl⟩ := hpop
    have hleast : LeastResult q.elements (some m) := by
      simpa [hmin] using AVLTree.minimum_spec hq.ordered
    have hv' := AVLTree.valid_erase hq m
    have hnum := numNodes_erase_of_mem hq hleast.1
    have hcost : pqPopCost q ≤ 1 + 4 * Nat.log 2 (M + 1) := by
      unfold pqPopCost
      simp only [hmin]
      have h1 := AVLTree.minimumVisits_le_cachedHeight hq.heightConsistent
      have h2 := AVLTree.eraseVisits_le_cachedHeight hq.heightConsistent m
      have hh := valid_cachedHeight_le_two_mul_log hq hM
      omega
    exact ⟨hleast, hv', hnum, hcost⟩

/-- Batch pushing `es` preserves AVL validity, increases node count by at most `es.length`, and
incurs total cost at most `es.length * (1 + 2 * Nat.log 2 (M + 1))` whenever
`q.numNodes + es.length ≤ M`. -/
theorem pqPushList_spec (es : List EventKey) {q : AVLTree EventKey} (hq : q.Valid) {M : ℕ}
    (hM : q.numNodes + es.length ≤ M) :
    (pqPushList es q).1.Valid ∧
      (pqPushList es q).1.numNodes ≤ q.numNodes + es.length ∧
      (pqPushList es q).2 ≤ es.length * (1 + 2 * Nat.log 2 (M + 1)) := by
  induction es generalizing q with
  | nil =>
    exact ⟨hq, le_rfl, Nat.zero_le _⟩
  | cons e es ih =>
    simp only [pqPushList, List.length_cons] at hM ⊢
    have hq1 : (pqPush e q).Valid := pqPush_valid hq e
    have hnum1 : (pqPush e q).numNodes ≤ q.numNodes + 1 := pqPush_numNodes_le hq e
    have hM1 : (pqPush e q).numNodes + es.length ≤ M := by omega
    obtain ⟨hv', hnum', hcost'⟩ := ih hq1 hM1
    have hc0 : pqPushCost e q ≤ 1 + 2 * Nat.log 2 (M + 1) :=
      pqPushCost_le hq e (by omega)
    refine ⟨hv', by omega, ?_⟩
    have hmul : (es.length + 1) * (1 + 2 * Nat.log 2 (M + 1)) =
        (1 + 2 * Nat.log 2 (M + 1)) + es.length * (1 + 2 * Nat.log 2 (M + 1)) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

/-! ### Operational Execution Model for Complete and Reduced GIT (Section 7) -/

/-- Execution mode: complete GIT (Algorithms 1–4) or reduced GIT (Algorithms 6–7). -/
inductive GITMode where
  | complete
  | reduced
  deriving DecidableEq

/-- Full algorithmic state during construction of a complete or reduced geodesic interval tree
on a finite vertex set `V`. -/
structure GITState (V : Type*) where
  /-- Total number of intervals generated so far (`|𝒯|`). -/
  intervalsGenerated : ℕ
  /-- Number of edge events popped and processed so far. -/
  edgeEventsProcessed : ℕ
  /-- Number of vertex events popped and processed so far. -/
  vertexEventsProcessed : ℕ
  /-- Cumulative edge events pushed into `queue`. -/
  edgePushes : ℕ
  /-- Cumulative vertex events pushed into `queue`. -/
  vertexPushes : ℕ
  /-- AVL-backed event priority queue `Q`. -/
  queue : AVLTree EventKey
  /-- Per-vertex AVL trees storing processed incoming angles modulo `τ` (used in `reduced` mode;
  empty in `complete` mode). -/
  angleBST : V → AVLTree ℝ
  /-- Cumulative exact operation cost (intervals, dispatch, AVL queue & BST visits). -/
  timeCost : ℕ
  /-- Peak instantaneous space (sum of generated intervals, queue nodes, and BST nodes). -/
  peakSpace : ℕ

/-- Total number of nodes stored across all per-vertex angle BSTs. -/
def totalAngleBSTNodes {V : Type*} [Fintype V] (bst : V → AVLTree ℝ) : ℕ :=
  ∑ v : V, (bst v).numNodes

/-- Instantaneous memory footprint (in constant-size records) of a `GITState`: the generated
intervals `𝒯`, the AVL event queue `Q`, and the per-vertex angle BSTs. -/
def GITState.currentSpace {V : Type*} [Fintype V] (s : GITState V) : ℕ :=
  s.intervalsGenerated + s.queue.numNodes + totalAngleBSTNodes s.angleBST

/-- Initial state produced by Algorithm 2 (`Initialize`) for `k₀` initial intervals. -/
noncomputable def gitInitState {V : Type*} (k₀ : ℕ) (edgeEvs vertexEvs : List EventKey) :
    GITState V :=
  let res := pqPushList (edgeEvs ++ vertexEvs) .nil
  { intervalsGenerated := k₀
    edgeEventsProcessed := 0
    vertexEventsProcessed := 0
    edgePushes := k₀
    vertexPushes := k₀
    queue := res.1
    angleBST := fun _ => .nil
    timeCost := k₀ + res.2
    peakSpace := k₀ + res.1.numNodes }

/-- Next state produced by Algorithm 3 (edge event handling) creating `c` child intervals. -/
noncomputable def gitEdgeStepState {V : Type*} [Fintype V] (s : GITState V)
    (q₁ : AVLTree EventKey) (c : ℕ) (newEdgeEvs newVertexEvs : List EventKey) : GITState V :=
  let res := pqPushList (newEdgeEvs ++ newVertexEvs) q₁
  let curSpace := (s.intervalsGenerated + c) + res.1.numNodes + totalAngleBSTNodes s.angleBST
  { intervalsGenerated := s.intervalsGenerated + c
    edgeEventsProcessed := s.edgeEventsProcessed + 1
    vertexEventsProcessed := s.vertexEventsProcessed
    edgePushes := s.edgePushes + c
    vertexPushes := s.vertexPushes + newVertexEvs.length
    queue := res.1
    angleBST := s.angleBST
    timeCost := s.timeCost + pqPopCost s.queue + 1 + c + res.2
    peakSpace := max s.peakSpace curSpace }

/-- Next state produced by Algorithms 4 / 6 / 7 (vertex event handling) at vertex `v`. -/
noncomputable def gitVertexStepState (mode : GITMode) {V : Type*} [DecidableEq V] [Fintype V]
    (s : GITState V) (q₁ : AVLTree EventKey) (v : V) (α : ℝ) (isHyperbolic : Bool)
    (m : ℕ) (newEdgeEvs newVertexEvs : List EventKey) : GITState V :=
  let bst' := if mode = .reduced ∧ isHyperbolic then
    Function.update s.angleBST v ((s.angleBST v).insert α) else s.angleBST
  let bstCost := if mode = .reduced ∧ isHyperbolic then
    circularAngleOpCost α (s.angleBST v) else 0
  let res := pqPushList (newEdgeEvs ++ newVertexEvs) q₁
  let curSpace := (s.intervalsGenerated + m) + res.1.numNodes + totalAngleBSTNodes bst'
  { intervalsGenerated := s.intervalsGenerated + m
    edgeEventsProcessed := s.edgeEventsProcessed
    vertexEventsProcessed := s.vertexEventsProcessed + 1
    edgePushes := s.edgePushes + m
    vertexPushes := s.vertexPushes + newVertexEvs.length
    queue := res.1
    angleBST := bst'
    timeCost := s.timeCost + pqPopCost s.queue + 1 + bstCost + m + res.2
    peakSpace := max s.peakSpace curSpace }

@[simp]
theorem gitInitState_intervalsGenerated {V : Type*} (k₀ : ℕ) (es vs : List EventKey) :
    (gitInitState (V := V) k₀ es vs).intervalsGenerated = k₀ := by rfl

@[simp]
theorem gitInitState_queue {V : Type*} (k₀ : ℕ) (es vs : List EventKey) :
    (gitInitState (V := V) k₀ es vs).queue = (pqPushList (es ++ vs) .nil).1 := by rfl

@[simp]
theorem gitInitState_angleBST {V : Type*} (k₀ : ℕ) (es vs : List EventKey) (v : V) :
    (gitInitState (V := V) k₀ es vs).angleBST v = .nil := by rfl

@[simp]
theorem gitEdgeStepState_intervalsGenerated {V : Type*} [Fintype V] (s : GITState V)
    (q₁ : AVLTree EventKey) (c : ℕ) (es vs : List EventKey) :
    (gitEdgeStepState s q₁ c es vs).intervalsGenerated = s.intervalsGenerated + c := by rfl

@[simp]
theorem gitEdgeStepState_queue {V : Type*} [Fintype V] (s : GITState V)
    (q₁ : AVLTree EventKey) (c : ℕ) (es vs : List EventKey) :
    (gitEdgeStepState s q₁ c es vs).queue = (pqPushList (es ++ vs) q₁).1 := by rfl

@[simp]
theorem gitEdgeStepState_angleBST {V : Type*} [Fintype V] (s : GITState V)
    (q₁ : AVLTree EventKey) (c : ℕ) (es vs : List EventKey) (v : V) :
    (gitEdgeStepState s q₁ c es vs).angleBST v = s.angleBST v := by rfl

@[simp]
theorem gitVertexStepState_intervalsGenerated (mode : GITMode) {V : Type*} [DecidableEq V]
    [Fintype V] (s : GITState V) (q₁ : AVLTree EventKey) (v : V) (α : ℝ) (isHyp : Bool)
    (m : ℕ) (es vs : List EventKey) :
    (gitVertexStepState mode s q₁ v α isHyp m es vs).intervalsGenerated =
      s.intervalsGenerated + m := by rfl

@[simp]
theorem gitVertexStepState_angleBST_reduced_self {V : Type*} [DecidableEq V] [Fintype V]
    (s : GITState V) (q₁ : AVLTree EventKey) (v : V) (α : ℝ) (m : ℕ) (es vs : List EventKey) :
    (gitVertexStepState .reduced s q₁ v α true m es vs).angleBST v =
      (s.angleBST v).insert α := by
  simp [gitVertexStepState]

/-- Valid operational execution trace of Algorithm 1 (`GITMode.complete`: Algorithms 1–4) or
the improved algorithm (`GITMode.reduced`: Algorithms 6–7) on a polyhedron with vertex set `V`.

Each constructor enforces the exact per-event structural and data-structure transition of the
paper:
* `init` (Algorithm 2): creates `k₀` initial intervals around `s`, pushing `k₀` edge events and
  `k₀` vertex events into the initially empty AVL priority queue.
* `handleEdge` (Algorithm 3): pops the minimum event (of kind `.edge`), performs constant-time
  projection creating `c ∈ {1, 2}` child intervals, pushes `c` edge events and (if `c = 2`) one
  vertex event into the AVL priority queue.
* `handleVertex` (Algorithms 4, 6, 7): pops the minimum event (of kind `.vertex`) at vertex `v`;
  in `reduced` mode, performs the cyclic AVL predecessor/successor lookup and insertion of incoming
  angle `α` in `angleBST v` (charging `circularAngleOpCost α (angleBST v)`); creates `m` new
  pseudo-source intervals and pushes `m` edge events and `m' ≤ m` vertex events into the AVL
  priority queue. -/
inductive GITTrace (mode : GITMode) {V : Type*} [DecidableEq V] [Fintype V] :
    GITState V → Prop where
  | init (k₀ : ℕ) (edgeEvs vertexEvs : List EventKey)
      (he : edgeEvs.length = k₀) (hv : vertexEvs.length = k₀) :
      GITTrace mode (gitInitState k₀ edgeEvs vertexEvs)
  | handleEdge {s : GITState V} (htr : GITTrace mode s)
      (e : EventKey) (q₁ : AVLTree EventKey)
      (hpop : pqPop s.queue = some (e, q₁)) (hkind : e.kind = .edge)
      (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2)
      (newEdgeEvs newVertexEvs : List EventKey)
      (he : newEdgeEvs.length = c)
      (hv : newVertexEvs.length = if c = 2 then 1 else 0) :
      GITTrace mode (gitEdgeStepState s q₁ c newEdgeEvs newVertexEvs)
  | handleVertex {s : GITState V} (htr : GITTrace mode s)
      (e : EventKey) (q₁ : AVLTree EventKey)
      (hpop : pqPop s.queue = some (e, q₁)) (hkind : e.kind = .vertex)
      (v : V) (α : ℝ) (isHyperbolic : Bool)
      (m : ℕ) (newEdgeEvs newVertexEvs : List EventKey)
      (he : newEdgeEvs.length = m) (hv : newVertexEvs.length ≤ m) :
      GITTrace mode (gitVertexStepState mode s q₁ v α isHyperbolic m newEdgeEvs newVertexEvs)

/-! ### Structural Invariants and Exact Non-Asymptotic Complexity Bounds -/

private theorem totalAngleBSTNodes_nil {V : Type*} [Fintype V] :
    totalAngleBSTNodes (fun _ : V => (.nil : AVLTree ℝ)) = 0 := by
  unfold totalAngleBSTNodes
  simp [AVLTree.numNodes_nil]

private theorem totalAngleBSTNodes_update_insert_le {V : Type*} [DecidableEq V] [Fintype V]
    (bst : V → AVLTree ℝ) (v : V) (α : ℝ) (hv : (bst v).Valid) :
    totalAngleBSTNodes (Function.update bst v ((bst v).insert α)) ≤
      totalAngleBSTNodes bst + 1 := by
  unfold totalAngleBSTNodes
  have h1 := Finset.add_sum_erase Finset.univ (fun u => (Function.update bst v
    ((bst v).insert α) u).numNodes) (Finset.mem_univ v)
  have h2 := Finset.add_sum_erase Finset.univ (fun u => (bst u).numNodes) (Finset.mem_univ v)
  rw [← h1, ← h2]
  have hrest : ∑ u ∈ Finset.univ.erase v,
      (Function.update bst v ((bst v).insert α) u).numNodes =
      ∑ u ∈ Finset.univ.erase v, (bst u).numNodes := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  rw [hrest, Function.update_self]
  have hinc := numNodes_insert_le hv α
  omega

private theorem single_angleBST_numNodes_le_total {V : Type*} [Fintype V]
    (bst : V → AVLTree ℝ) (v : V) :
    (bst v).numNodes ≤ totalAngleBSTNodes bst := by
  unfold totalAngleBSTNodes
  exact Finset.single_le_sum (f := fun u => (bst u).numNodes) (fun u _ => Nat.zero_le _)
    (Finset.mem_univ v)

/-- Core structural invariant preserved at every step of any complete or reduced GIT trace:
* The AVL event queue `queue` and every per-vertex angle BST `angleBST v` remain valid AVL trees.
* Total pushed edge events equals `intervalsGenerated`, and total pushed vertex events is at most
  `intervalsGenerated`.
* `queue.numNodes + edgeEventsProcessed + vertexEventsProcessed ≤ edgePushes + vertexPushes`.
* Total nodes across all per-vertex angle BSTs is at most `vertexEventsProcessed` (and `0` in
  `complete` mode).
* `peakSpace ≤ 3 * intervalsGenerated`. -/
theorem GITTrace.invariants {mode : GITMode} {V : Type*} [DecidableEq V] [Fintype V]
    {s : GITState V} (htr : GITTrace mode s) :
    s.queue.Valid ∧
      (∀ v : V, (s.angleBST v).Valid) ∧
      s.edgePushes = s.intervalsGenerated ∧
      s.vertexPushes ≤ s.intervalsGenerated ∧
      s.queue.numNodes + s.edgeEventsProcessed + s.vertexEventsProcessed ≤
        s.edgePushes + s.vertexPushes ∧
      totalAngleBSTNodes s.angleBST ≤ s.vertexEventsProcessed ∧
      s.peakSpace ≤ 3 * s.intervalsGenerated := by
  induction htr with
  | init k₀ edgeEvs vertexEvs he hv =>
    dsimp only [gitInitState]
    have hlen : (edgeEvs ++ vertexEvs).length = 2 * k₀ := by
      simp [List.length_append, he, hv]; omega
    obtain ⟨hqv, hqnum, _⟩ := pqPushList_spec (edgeEvs ++ vertexEvs) AVLTree.valid_nil
      (M := 2 * k₀) (by simp [AVLTree.numNodes_nil, hlen])
    simp only [AVLTree.numNodes_nil, Nat.zero_add, hlen] at hqnum
    refine ⟨hqv, fun _ => AVLTree.valid_nil, rfl, le_rfl, by omega, ?_, by omega⟩
    rw [totalAngleBSTNodes_nil]
  | @handleEdge s' htr e q₁ hpop hkind c hc1 hc2 newEdgeEvs newVertexEvs he hv ih =>
    obtain ⟨hqv, hbstv, hep, hvp, hqbal, hbsttot, hpeak⟩ := ih
    dsimp only [gitEdgeStepState]
    have hM_cur : s'.queue.numNodes ≤ 2 * s'.intervalsGenerated := by omega
    obtain ⟨_, hq1v, hq1num, _⟩ := pqPop_spec hqv hpop hM_cur
    have hlen : (newEdgeEvs ++ newVertexEvs).length = c + newVertexEvs.length := by
      simp [List.length_append, he]
    have hnv_le : newVertexEvs.length ≤ c := by split_ifs at hv <;> omega
    have hM_next : q₁.numNodes + (newEdgeEvs ++ newVertexEvs).length ≤
        2 * (s'.intervalsGenerated + c) := by omega
    obtain ⟨hq2v, hq2num, _⟩ := pqPushList_spec (newEdgeEvs ++ newVertexEvs) hq1v hM_next
    refine ⟨hq2v, hbstv, by omega, by omega, by omega, by omega, ?_⟩
    have hcur_le : (s'.intervalsGenerated + c) +
        (pqPushList (newEdgeEvs ++ newVertexEvs) q₁).1.numNodes +
        totalAngleBSTNodes s'.angleBST ≤ 3 * (s'.intervalsGenerated + c) := by omega
    exact max_le (by omega) hcur_le
  | @handleVertex s' htr e q₁ hpop hkind v α isHyp m newEdgeEvs newVertexEvs he hv ih =>
    obtain ⟨hqv, hbstv, hep, hvp, hqbal, hbsttot, hpeak⟩ := ih
    dsimp only [gitVertexStepState]
    have hM_cur : s'.queue.numNodes ≤ 2 * s'.intervalsGenerated := by omega
    obtain ⟨_, hq1v, hq1num, _⟩ := pqPop_spec hqv hpop hM_cur
    have hlen : (newEdgeEvs ++ newVertexEvs).length = m + newVertexEvs.length := by
      simp [List.length_append, he]
    have hM_next : q₁.numNodes + (newEdgeEvs ++ newVertexEvs).length ≤
        2 * (s'.intervalsGenerated + m) := by omega
    obtain ⟨hq2v, hq2num, _⟩ := pqPushList_spec (newEdgeEvs ++ newVertexEvs) hq1v hM_next
    have hbstv' : ∀ u : V, (if mode = .reduced ∧ isHyp = true then
        Function.update s'.angleBST v ((s'.angleBST v).insert α) else s'.angleBST) u |>.Valid := by
      intro u
      split_ifs
      · by_cases huv : u = v
        · subst huv; rw [Function.update_self]; exact AVLTree.valid_insert (hbstv u) α
        · rw [Function.update_of_ne huv]; exact hbstv u
      · exact hbstv u
    have hbsttot' : totalAngleBSTNodes (if mode = .reduced ∧ isHyp = true then
        Function.update s'.angleBST v ((s'.angleBST v).insert α) else s'.angleBST) ≤
        s'.vertexEventsProcessed + 1 := by
      split_ifs
      · exact (totalAngleBSTNodes_update_insert_le s'.angleBST v α (hbstv v)).trans (by omega)
      · omega
    refine ⟨hq2v, hbstv', by omega, by omega, by omega, hbsttot', ?_⟩
    have hcur_le : (s'.intervalsGenerated + m) +
        (pqPushList (newEdgeEvs ++ newVertexEvs) q₁).1.numNodes +
        totalAngleBSTNodes (if mode = .reduced ∧ isHyp = true then
          Function.update s'.angleBST v ((s'.angleBST v).insert α) else s'.angleBST) ≤
        3 * (s'.intervalsGenerated + m) := by omega
    exact max_le (by omega) hcur_le

/-- Exact per-operation time accounting parameterized by an upper bound `M ≥ s.intervalsGenerated`
on the final tree size. -/
private theorem GITTrace.timeCost_le_of_bound {mode : GITMode} {V : Type*}
    [DecidableEq V] [Fintype V] {s : GITState V} (htr : GITTrace mode s) {M : ℕ}
    (hM : s.intervalsGenerated ≤ M) :
    let L := Nat.log 2 (2 * M + 1)
    s.timeCost ≤
      s.intervalsGenerated + s.edgeEventsProcessed + s.vertexEventsProcessed +
      (s.edgePushes + s.vertexPushes) * (1 + 2 * L) +
      (s.edgeEventsProcessed + s.vertexEventsProcessed) * (1 + 4 * L) +
      s.vertexEventsProcessed * (1 + 12 * L) := by
  induction htr with
  | init k₀ edgeEvs vertexEvs he hv =>
    dsimp only [gitInitState] at hM ⊢
    have hlen : (edgeEvs ++ vertexEvs).length = k₀ + k₀ := by
      simp [List.length_append, he, hv]
    have hM0 : (AVLTree.nil : AVLTree EventKey).numNodes + (edgeEvs ++ vertexEvs).length ≤
        2 * M := by
      simp [AVLTree.numNodes_nil, hlen]; omega
    obtain ⟨_, _, hcost⟩ := pqPushList_spec (edgeEvs ++ vertexEvs) AVLTree.valid_nil hM0
    rw [hlen] at hcost
    omega
  | @handleEdge s' htr e q₁ hpop hkind c hc1 hc2 newEdgeEvs newVertexEvs he hv ih =>
    dsimp only [gitEdgeStepState] at hM ⊢
    have ih' := ih (by omega)
    obtain ⟨hqv, _, hep, hvp, hqbal, _, _⟩ := htr.invariants
    have hqM : s'.queue.numNodes ≤ 2 * M := by omega
    obtain ⟨_, hq1v, hq1num, hpopCost⟩ := pqPop_spec hqv hpop hqM
    have hlen : (newEdgeEvs ++ newVertexEvs).length = c + newVertexEvs.length := by
      simp [List.length_append, he]
    have hnv_le : newVertexEvs.length ≤ c := by split_ifs at hv <;> omega
    have hq1M : q₁.numNodes + (newEdgeEvs ++ newVertexEvs).length ≤ 2 * M := by omega
    obtain ⟨_, _, hpushCost⟩ := pqPushList_spec (newEdgeEvs ++ newVertexEvs) hq1v hq1M
    rw [hlen] at hpushCost
    set L := Nat.log 2 (2 * M + 1)
    have hmul1 : (s'.edgePushes + c + (s'.vertexPushes + newVertexEvs.length)) * (1 + 2 * L) =
        (s'.edgePushes + s'.vertexPushes) * (1 + 2 * L) +
        (c + newVertexEvs.length) * (1 + 2 * L) := by ring
    have hmul2 : (s'.edgeEventsProcessed + 1 + s'.vertexEventsProcessed) * (1 + 4 * L) =
        (s'.edgeEventsProcessed + s'.vertexEventsProcessed) * (1 + 4 * L) + (1 + 4 * L) := by ring
    omega
  | @handleVertex s' htr e q₁ hpop hkind v α isHyp m newEdgeEvs newVertexEvs he hv ih =>
    dsimp only [gitVertexStepState] at hM ⊢
    have ih' := ih (by omega)
    obtain ⟨hqv, hbstv, hep, hvp, hqbal, hbsttot, _⟩ := htr.invariants
    have hqM : s'.queue.numNodes ≤ 2 * M := by omega
    obtain ⟨_, hq1v, hq1num, hpopCost⟩ := pqPop_spec hqv hpop hqM
    have hlen : (newEdgeEvs ++ newVertexEvs).length = m + newVertexEvs.length := by
      simp [List.length_append, he]
    have hq1M : q₁.numNodes + (newEdgeEvs ++ newVertexEvs).length ≤ 2 * M := by omega
    obtain ⟨_, _, hpushCost⟩ := pqPushList_spec (newEdgeEvs ++ newVertexEvs) hq1v hq1M
    rw [hlen] at hpushCost
    have hbstCost : (if mode = .reduced ∧ isHyp = true then
        circularAngleOpCost α (s'.angleBST v) else 0) ≤ 1 + 12 * Nat.log 2 (2 * M + 1) := by
      split_ifs
      · have hv_le : (s'.angleBST v).numNodes ≤ 2 * M :=
          (single_angleBST_numNodes_le_total s'.angleBST v).trans (by omega)
        exact circularAngleOpCost_le (hbstv v) α hv_le
      · exact Nat.zero_le _
    set L := Nat.log 2 (2 * M + 1)
    have hmul1 : (s'.edgePushes + m + (s'.vertexPushes + newVertexEvs.length)) * (1 + 2 * L) =
        (s'.edgePushes + s'.vertexPushes) * (1 + 2 * L) +
        (m + newVertexEvs.length) * (1 + 2 * L) := by ring
    have hmul2 : (s'.edgeEventsProcessed + (s'.vertexEventsProcessed + 1)) * (1 + 4 * L) =
        (s'.edgeEventsProcessed + s'.vertexEventsProcessed) * (1 + 4 * L) + (1 + 4 * L) := by ring
    have hmul3 : (s'.vertexEventsProcessed + 1) * (1 + 12 * L) =
        s'.vertexEventsProcessed * (1 + 12 * L) + (1 + 12 * L) := by ring
    omega

/-- Explicit non-asymptotic upper bound on total operations for constructing a complete or reduced
geodesic interval tree of `N` intervals. -/
def gitTimeUpperBound (N : ℕ) : ℕ :=
  N * (9 + 36 * Nat.log 2 (2 * N + 1))

/-- Explicit non-asymptotic upper bound on peak space (in constant-size records) for constructing
a complete or reduced geodesic interval tree of `N` intervals. -/
def gitSpaceUpperBound (N : ℕ) : ℕ :=
  3 * N

/-- **Exact Non-Asymptotic Time Bound (Theorem 7.1, `main.tex:815–820`)**:
Every execution of the complete or reduced geodesic interval tree algorithm generating
`N = s.intervalsGenerated` intervals performs at most `N * (9 + 36 * Nat.log 2 (2 * N + 1))`
elementary operations (including all AVL priority-queue and per-vertex angle-BST node visits). -/
theorem GITTrace.timeCost_le {mode : GITMode} {V : Type*} [DecidableEq V] [Fintype V]
    {s : GITState V} (htr : GITTrace mode s) :
    s.timeCost ≤ gitTimeUpperBound s.intervalsGenerated := by
  have h1 := htr.timeCost_le_of_bound le_rfl
  obtain ⟨_, _, hep, hvp, hqbal, _, _⟩ := htr.invariants
  dsimp only at h1
  set N := s.intervalsGenerated
  set L := Nat.log 2 (2 * N + 1)
  have hpush_le : s.edgePushes + s.vertexPushes ≤ 2 * N := by omega
  have hpop_le : s.edgeEventsProcessed + s.vertexEventsProcessed ≤ 2 * N := by omega
  have hv_le : s.vertexEventsProcessed ≤ 2 * N := by omega
  have ha : (s.edgePushes + s.vertexPushes) * (1 + 2 * L) ≤ (2 * N) * (1 + 2 * L) :=
    Nat.mul_le_mul_right _ hpush_le
  have hb : (s.edgeEventsProcessed + s.vertexEventsProcessed) * (1 + 4 * L) ≤
      (2 * N) * (1 + 4 * L) :=
    Nat.mul_le_mul_right _ hpop_le
  have hc : s.vertexEventsProcessed * (1 + 12 * L) ≤ (2 * N) * (1 + 12 * L) :=
    Nat.mul_le_mul_right _ hv_le
  have htotal : N + 2 * N + (2 * N) * (1 + 2 * L) + (2 * N) * (1 + 4 * L) +
      (2 * N) * (1 + 12 * L) = gitTimeUpperBound N := by
    unfold gitTimeUpperBound
    ring
  omega

/-- **Exact Non-Asymptotic Space Bound (Theorem 7.1, `main.tex:815–820`)**:
Every execution of the complete or reduced geodesic interval tree algorithm generating
`N = s.intervalsGenerated` intervals uses peak space at most `3 * N` constant-size records
(counting generated intervals, AVL priority-queue nodes, and per-vertex angle-BST nodes). -/
theorem GITTrace.peakSpace_le {mode : GITMode} {V : Type*} [DecidableEq V] [Fintype V]
    {s : GITState V} (htr : GITTrace mode s) :
    s.peakSpace ≤ gitSpaceUpperBound s.intervalsGenerated := by
  unfold gitSpaceUpperBound
  exact htr.invariants.2.2.2.2.2.2

/-- Total events processed in any GIT execution generating `N` intervals is at most `2 * N`
(`O(N)`, matching the opening step of Theorem 7.1's proof). -/
theorem GITTrace.totalEventsProcessed_le {mode : GITMode} {V : Type*} [DecidableEq V] [Fintype V]
    {s : GITState V} (htr : GITTrace mode s) :
    s.edgeEventsProcessed + s.vertexEventsProcessed ≤ 2 * s.intervalsGenerated := by
  obtain ⟨_, _, hep, hvp, hqbal, _, _⟩ := htr.invariants
  omega

/-- At every step of a GIT execution, the event queue size is at most `2 * s.intervalsGenerated`
(`O(N)`). -/
theorem GITTrace.queueSize_le {mode : GITMode} {V : Type*} [DecidableEq V] [Fintype V]
    {s : GITState V} (htr : GITTrace mode s) :
    s.queue.numNodes ≤ 2 * s.intervalsGenerated := by
  obtain ⟨_, _, hep, hvp, hqbal, _, _⟩ := htr.invariants
  omega

/-! ### Asymptotic `BigO` Statement of Theorem 7.1 (`main.tex:815–820`) -/

private theorem nat_log_two_mul_add_one_le_real_log {N : ℕ} (hN : 3 ≤ N) :
    (Nat.log 2 (2 * N + 1) : ℝ) ≤ (2 / Real.log 2) * Real.log N := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : 2 ^ Nat.log 2 (2 * N + 1) ≤ 2 * N + 1 :=
    Nat.pow_log_le_self 2 (by omega)
  have hpow_real : ((2 : ℝ) ^ Nat.log 2 (2 * N + 1)) ≤ (2 * N + 1 : ℝ) := by
    exact_mod_cast hpow
  have hsq : (2 * N + 1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hN' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 (2 * N + 1) := by positivity
  have hlog_le : Real.log ((2 : ℝ) ^ Nat.log 2 (2 * N + 1)) ≤ Real.log ((N : ℝ) ^ 2) :=
    Real.log_le_log hpos1 (hpow_real.trans hsq)
  rw [Real.log_pow, Real.log_pow] at hlog_le
  have hmul : (Nat.log 2 (2 * N + 1) : ℝ) * Real.log 2 ≤ 2 * Real.log N := by
    simpa [Nat.cast_ofNat] using hlog_le
  have hdiv := (le_div_iff₀ hlog2_pos).mpr hmul
  linarith [show 2 * Real.log N / Real.log 2 = (2 / Real.log 2) * Real.log N by ring]

/-- **Theorem 7.1 (Asymptotic Time Complexity, `main.tex:815–820`)**:
The exact time upper bound `gitTimeUpperBound N` is `O(N log N)` as `N → ∞`. -/
theorem gitTimeUpperBound_isBigO :
    (fun N : ℕ => (gitTimeUpperBound N : ℝ)) =O[Filter.atTop]
      (fun N : ℕ => (N : ℝ) * Real.log (N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (81 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ N by omega))
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlog2_le
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (N : ℝ) := by
    rw [one_div, inv_mul_eq_div, one_le_div hlog2_pos]
    exact hlog2_le
  have hlog_nat := nat_log_two_mul_add_one_le_real_log hN
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (mul_nonneg hN_pos.le hlogN_pos.le)]
  unfold gitTimeUpperBound
  push_cast
  have hinner : (9 : ℝ) + 36 * (Nat.log 2 (2 * N + 1) : ℝ) ≤
      (81 / Real.log 2) * Real.log (N : ℝ) := by
    have h9 : (9 : ℝ) ≤ (9 / Real.log 2) * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1_le (by norm_num : (0 : ℝ) ≤ 9)
      linarith [show 9 * (1 / Real.log 2 * Real.log (N : ℝ)) =
        (9 / Real.log 2) * Real.log (N : ℝ) by ring]
    have h36 : 36 * (Nat.log 2 (2 * N + 1) : ℝ) ≤ (72 / Real.log 2) * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_nat (by norm_num : (0 : ℝ) ≤ 36)
      linarith [show 36 * (2 / Real.log 2 * Real.log (N : ℝ)) =
        (72 / Real.log 2) * Real.log (N : ℝ) by ring]
    linarith [show (9 / Real.log 2) * Real.log (N : ℝ) + (72 / Real.log 2) * Real.log (N : ℝ) =
      (81 / Real.log 2) * Real.log (N : ℝ) by ring]
  have hmul := mul_le_mul_of_nonneg_left hinner hN_pos.le
  linarith [show (N : ℝ) * ((81 / Real.log 2) * Real.log (N : ℝ)) =
    81 / Real.log 2 * ((N : ℝ) * Real.log (N : ℝ)) by ring]

/-- **Theorem 7.1 (Asymptotic Space Complexity, `main.tex:815–820`)**:
The exact space upper bound `gitSpaceUpperBound N` is `O(N)` as `N → ∞`. -/
theorem gitSpaceUpperBound_isBigO :
    (fun N : ℕ => (gitSpaceUpperBound N : ℝ)) =O[Filter.atTop] (fun N : ℕ => (N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards with N
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  unfold gitSpaceUpperBound
  push_cast
  linarith

/-- **Theorem 7.1 (Uniform Asymptotic Time Complexity over Execution Families)**:
For any family of valid complete or reduced GIT executions `(s ι)` whose output tree sizes
`N ι = (s ι).intervalsGenerated` tend to `∞` along a filter `l`, the exact operational runtime
`(s ι).timeCost` is `O(N ι * log (N ι))` along `l`. -/
theorem git_family_time_isBigO {ι : Type*} {l : Filter ι} {mode : GITMode}
    {V : Type*} [DecidableEq V] [Fintype V]
    (s : ι → GITState V) (htr : ∀ i, GITTrace mode (s i))
    (htend : Filter.Tendsto (fun i => (s i).intervalsGenerated) l Filter.atTop) :
    (fun i => ((s i).timeCost : ℝ)) =O[l]
      (fun i => ((s i).intervalsGenerated : ℝ) * Real.log ((s i).intervalsGenerated : ℝ)) := by
  have hcomp := gitTimeUpperBound_isBigO.comp_tendsto htend
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans hcomp
  filter_upwards with i
  dsimp only [Function.comp_apply]
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (htr i).timeCost_le

/-- **Theorem 7.1 (Uniform Asymptotic Space Complexity over Execution Families)**:
For any family of valid complete or reduced GIT executions `(s ι)` along any filter `l`, the peak
memory footprint `(s ι).peakSpace` is `O(N ι)` where `N ι = (s ι).intervalsGenerated`. -/
theorem git_family_space_isBigO {ι : Type*} {l : Filter ι} {mode : GITMode}
    {V : Type*} [DecidableEq V] [Fintype V]
    (s : ι → GITState V) (htr : ∀ i, GITTrace mode (s i)) :
    (fun i => ((s i).peakSpace : ℝ)) =O[l] (fun i => ((s i).intervalsGenerated : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards with i
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h := (htr i).peakSpace_le
  unfold gitSpaceUpperBound at h
  exact_mod_cast h

end Papers.arxiv_2306_02559

end
