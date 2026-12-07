module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wetzels, Markus Anders, Christoph
   Garth, "Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive
   Deformation-based Edit Distance", arXiv:2308.08484, https://arxiv.org/abs/2308.08484.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abstract Merge Trees and Rooted-Tree Isomorphisms

Formalizes the finite rooted tree model, node-labeled and edge-labeled abstract merge trees,
their equivalence up to root scalar shift, paths and total persistence, and unweighted and
edge-weighted rooted-tree isomorphisms from Section 1 of Wetzels, Anders, and Garth
(`arXiv:2308.08484`, `main.tex:341-392`).

## Main definitions

* `RootedTree`: finite rooted tree `(V(T), root(T), parent)` with parent edges `(c, parent c)`.
* `NodeMergeTree`: node-labeled abstract merge tree (`main.tex:360-367`).
* `EdgeMergeTree`: edge-labeled abstract merge tree including the empty tree `⊥`
  (`main.tex:353, 369-374`).
* `TreeIso` and `EdgeMergeTree.Iso`: unweighted and edge-weighted rooted-tree isomorphisms.
* `EdgeMergeTree.mapVerts`: vertex reindexing of an `EdgeMergeTree` along an injection.

## Main results

* `NodeMergeTree.toEdgeMergeTree_toNodeMergeTree` and
  `EdgeMergeTree.toNodeMergeTree_toEdgeMergeTree`: interchangeability of node-labeled and
  edge-labeled representations (`main.tex:371-373`).
* `TreeIso.map_isAncestor_iff`, `TreeIso.deg_eq`, `TreeIso.map_isLeaf_iff`, `TreeIso.depth_eq`,
  and `EdgeMergeTree.Iso.totalPersistence_eq`: structural invariants preserved by isomorphisms.
-/

public section

namespace Papers.arxiv_2308_08484

/-! ### Finite rooted trees -/

/-- A finite rooted tree represented by its finite vertex set `verts`, distinguished `root`, and
parent map `parent` (sending `root` to `root` and every other vertex to its parent).
Corresponds to `main.tex:348-353`. -/
structure RootedTree (V : Type*) [DecidableEq V] where
  /-- The finite vertex set `V(T)`. -/
  verts : Finset V
  /-- The unique root vertex `root(T)`. -/
  root : V
  /-- The root belongs to `V(T)`. -/
  root_mem : root ∈ verts
  /-- The parent map sending each non-root vertex to its parent and `root` to `root`. -/
  parent : V → V
  /-- The root is fixed by `parent`. -/
  parent_root : parent root = root
  /-- Every vertex in `V(T)` has its parent in `V(T)`. -/
  parent_mem : ∀ v ∈ verts, parent v ∈ verts
  /-- Every vertex in `V(T)` reaches `root` under iterated `parent` (acyclicity). -/
  reaches_root : ∀ v ∈ verts, ∃ k : ℕ, parent^[k] v = root

namespace RootedTree

variable {V W U : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- Iterating `parent` keeps vertices inside `verts`. -/
theorem iterate_parent_mem (T : RootedTree V) {v : V} (hv : v ∈ T.verts) :
    ∀ k : ℕ, T.parent^[k] v ∈ T.verts := by
  intro k
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T.parent_mem _ ih

/-- Iterating `parent` on `root` stays at `root`. -/
@[simp]
theorem iterate_parent_root (T : RootedTree V) : ∀ k : ℕ, T.parent^[k] T.root = T.root := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, T.parent_root]

/-- Once `parent^[k] v = root`, all further iterates remain at `root`. -/
theorem iterate_parent_eq_root_of_le (T : RootedTree V) {v : V} {k m : ℕ}
    (hk : T.parent^[k] v = T.root) (hkm : k ≤ m) : T.parent^[m] v = T.root := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [add_comm, Function.iterate_add_apply, hk, T.iterate_parent_root]

/-- The finite set of children of `p` in `T`, matching `{c | (c, p) ∈ E(T)}` (`main.tex:351`). -/
def children (T : RootedTree V) (p : V) : Finset V :=
  T.verts.filter fun c ↦ c ≠ T.root ∧ T.parent c = p

/-- Membership characterization for `children`. -/
@[simp]
theorem mem_children {T : RootedTree V} {p c : V} :
    c ∈ T.children p ↔ c ∈ T.verts ∧ c ≠ T.root ∧ T.parent c = p := by
  simp [children]

/-- Children of `p` belong to `verts`. -/
theorem children_subset (T : RootedTree V) (p : V) : T.children p ⊆ T.verts :=
  Finset.filter_subset _ T.verts

/-- The child-degree `deg_T(p)` of a node `p` (`main.tex:351`). -/
def deg (T : RootedTree V) (p : V) : ℕ :=
  (T.children p).card

/-- `deg` is the cardinality of `children`. -/
theorem deg_eq_card_children (T : RootedTree V) (p : V) : T.deg p = (T.children p).card := by rfl

/-- A vertex `v` is a leaf of `T` if it is a non-root vertex with no children. -/
@[expose] def IsLeaf (T : RootedTree V) (v : V) : Prop :=
  v ∈ T.verts ∧ v ≠ T.root ∧ T.deg v = 0

/-- Characterization of `IsLeaf`. -/
theorem isLeaf_iff (T : RootedTree V) {v : V} :
    T.IsLeaf v ↔ v ∈ T.verts ∧ v ≠ T.root ∧ T.deg v = 0 :=
  Iff.refl (v ∈ T.verts ∧ v ≠ T.root ∧ T.deg v = 0)

instance instDecidableIsLeaf (T : RootedTree V) (v : V) : Decidable (T.IsLeaf v) := by
  unfold IsLeaf; infer_instance

/-- The set of leaves of `T`. -/
def leaves (T : RootedTree V) : Finset V :=
  T.verts.filter fun v ↦ v ≠ T.root ∧ T.deg v = 0

/-- Membership characterization for `leaves`. -/
@[simp]
theorem mem_leaves {T : RootedTree V} {v : V} : v ∈ T.leaves ↔ T.IsLeaf v := by
  simp [leaves, IsLeaf]

/-- The depth of a vertex `v` (number of parent steps to reach `root`), defined computably via
fuel `n`. -/
private def depthFuel (T : RootedTree V) : ℕ → V → ℕ
  | 0, _ => 0
  | n + 1, v => if v = T.root then 0 else depthFuel T n (T.parent v) + 1

private theorem iterate_parent_eq_root_lt_card (T : RootedTree V) {v : V} (hv : v ∈ T.verts) :
    ∃ k < T.verts.card, T.parent^[k] v = T.root := by
  classical
  let k := Nat.find (T.reaches_root v hv)
  have hk : T.parent^[k] v = T.root := Nat.find_spec (T.reaches_root v hv)
  have hmin : ∀ j < k, T.parent^[j] v ≠ T.root := fun j hj ↦ Nat.find_min (T.reaches_root v hv) hj
  refine ⟨k, ?_, hk⟩
  by_contra hge
  have hle : T.verts.card ≤ k := Nat.le_of_not_lt hge
  have hcard : (Finset.range (k + 1)).card > T.verts.card := by
    rw [Finset.card_range]; omega
  have hmaps : ∀ i ∈ Finset.range (k + 1), T.parent^[i] v ∈ T.verts :=
    fun i _ ↦ T.iterate_parent_mem hv i
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi hj
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm heq.symm (by omega)
  have hstep : T.parent^[k - (j - i)] v = T.root := by
    have h1 : k = (k - j) + j := by omega
    have h2 : k - (j - i) = (k - j) + i := by omega
    rw [h2, Function.iterate_add_apply, heq, ← Function.iterate_add_apply, ← h1, hk]
  exact hmin (k - (j - i)) (by omega) hstep

/-- Every vertex reaches `root` in at most `verts.card` parent steps. -/
theorem iterate_parent_card (T : RootedTree V) {v : V} (hv : v ∈ T.verts) :
    T.parent^[T.verts.card] v = T.root := by
  obtain ⟨k, hklt, hk⟩ := T.iterate_parent_eq_root_lt_card hv
  exact T.iterate_parent_eq_root_of_le hk (Nat.le_of_lt hklt)

private theorem depthFuel_eq_of_ge (T : RootedTree V) :
    ∀ {k n : ℕ} {v : V}, T.parent^[k] v = T.root → k ≤ n →
      (∀ j < k, T.parent^[j] v ≠ T.root) → depthFuel T n v = k
  | 0, n, v, hk, _, _ => by
    have hv : v = T.root := hk
    cases n <;> simp [depthFuel, hv]
  | k + 1, 0, _, _, hle, _ => by omega
  | k + 1, n + 1, v, hk, hle, hmin => by
    have hne : v ≠ T.root := hmin 0 (Nat.zero_lt_succ k)
    simp only [depthFuel, hne, ↓reduceIte]
    have hk' : T.parent^[k] (T.parent v) = T.root := by
      rwa [Function.iterate_succ_apply] at hk
    have hmin' : ∀ j < k, T.parent^[j] (T.parent v) ≠ T.root := fun j hj ↦ by
      simpa [Function.iterate_succ_apply] using hmin (j + 1) (Nat.succ_lt_succ hj)
    rw [depthFuel_eq_of_ge T hk' (Nat.le_of_succ_le_succ hle) hmin']

/-- The depth of a vertex `v` in `T` (distance in edges from `root`). -/
def depth (T : RootedTree V) (v : V) : ℕ :=
  depthFuel T T.verts.card v

/-- The depth of `root` is `0`. -/
@[simp]
theorem depth_root (T : RootedTree V) : T.depth T.root = 0 := by
  unfold depth
  have hpos : 0 < T.verts.card := Finset.card_pos.mpr ⟨T.root, T.root_mem⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [hn]
  simp [depthFuel]

/-- Iterating `parent` `T.depth v` times from `v ∈ T.verts` reaches `root`. -/
theorem iterate_parent_depth (T : RootedTree V) {v : V} (hv : v ∈ T.verts) :
    T.parent^[T.depth v] v = T.root := by
  classical
  let k := Nat.find (T.reaches_root v hv)
  have hk : T.parent^[k] v = T.root := Nat.find_spec (T.reaches_root v hv)
  have hmin : ∀ j < k, T.parent^[j] v ≠ T.root := fun j hj ↦ Nat.find_min (T.reaches_root v hv) hj
  obtain ⟨k', hk'lt, hk'⟩ := T.iterate_parent_eq_root_lt_card hv
  have hkle : k ≤ k' := Nat.find_min' (T.reaches_root v hv) hk'
  have hdep : T.depth v = k := depthFuel_eq_of_ge T hk (Nat.le_trans hkle (Nat.le_of_lt hk'lt)) hmin
  rw [hdep]
  exact hk

/-- `T.depth v` is strictly smaller than `T.verts.card` for `v ∈ T.verts`. -/
theorem depth_lt_card (T : RootedTree V) {v : V} (hv : v ∈ T.verts) :
    T.depth v < T.verts.card := by
  classical
  let k := Nat.find (T.reaches_root v hv)
  have hk : T.parent^[k] v = T.root := Nat.find_spec (T.reaches_root v hv)
  have hmin : ∀ j < k, T.parent^[j] v ≠ T.root := fun j hj ↦ Nat.find_min (T.reaches_root v hv) hj
  obtain ⟨k', hk'lt, hk'⟩ := T.iterate_parent_eq_root_lt_card hv
  have hkle : k ≤ k' := Nat.find_min' (T.reaches_root v hv) hk'
  have hdep : T.depth v = k := depthFuel_eq_of_ge T hk (Nat.le_trans hkle (Nat.le_of_lt hk'lt)) hmin
  omega

/-- No fewer than `T.depth v` parent steps reach `root`. -/
theorem iterate_parent_ne_root_of_lt_depth (T : RootedTree V) {v : V} (hv : v ∈ T.verts)
    {j : ℕ} (hj : j < T.depth v) : T.parent^[j] v ≠ T.root := by
  classical
  let k := Nat.find (T.reaches_root v hv)
  have hk : T.parent^[k] v = T.root := Nat.find_spec (T.reaches_root v hv)
  have hmin : ∀ m < k, T.parent^[m] v ≠ T.root := fun m hm ↦ Nat.find_min (T.reaches_root v hv) hm
  obtain ⟨k', hk'lt, hk'⟩ := T.iterate_parent_eq_root_lt_card hv
  have hkle : k ≤ k' := Nat.find_min' (T.reaches_root v hv) hk'
  have hdep : T.depth v = k := depthFuel_eq_of_ge T hk (Nat.le_trans hkle (Nat.le_of_lt hk'lt)) hmin
  rw [hdep] at hj
  exact hmin j hj

/-- For a non-root vertex `v ∈ T.verts`, `depth v = depth (parent v) + 1`. -/
theorem depth_eq_succ_parent (T : RootedTree V) {v : V} (hv : v ∈ T.verts) (hne : v ≠ T.root) :
    T.depth v = T.depth (T.parent v) + 1 := by
  have hpv : T.parent v ∈ T.verts := T.parent_mem v hv
  have h1 : T.parent^[T.depth (T.parent v) + 1] v = T.root := by
    rw [Function.iterate_succ_apply, T.iterate_parent_depth hpv]
  have h2 : T.depth v ≤ T.depth (T.parent v) + 1 := by
    by_contra hlt
    exact T.iterate_parent_ne_root_of_lt_depth hv (by omega) h1
  have hpos : 0 < T.depth v := by
    by_contra h0
    have hd0 : T.depth v = 0 := by omega
    have := T.iterate_parent_depth hv
    rw [hd0] at this
    exact hne this
  have h3 : T.parent^[T.depth v - 1] (T.parent v) = T.root := by
    have h := T.iterate_parent_depth hv
    have hs : T.depth v = (T.depth v - 1) + 1 := by omega
    rw [hs, Function.iterate_succ_apply] at h
    exact h
  have h4 : T.depth (T.parent v) ≤ T.depth v - 1 := by
    by_contra hlt
    exact T.iterate_parent_ne_root_of_lt_depth hpv (by omega) h3
  omega

/-- A vertex `v ∈ T.verts` has depth `0` if and only if `v = root`. -/
theorem depth_eq_zero_iff (T : RootedTree V) {v : V} (hv : v ∈ T.verts) :
    T.depth v = 0 ↔ v = T.root := by
  constructor
  · intro h
    have := T.iterate_parent_depth hv
    simpa [h] using this
  · rintro rfl; exact T.depth_root

/-- No non-root vertex is its own parent. -/
theorem parent_ne_self (T : RootedTree V) {v : V} (hv : v ∈ T.verts) (hne : v ≠ T.root) :
    T.parent v ≠ v := by
  intro heq
  have hd := T.depth_eq_succ_parent hv hne
  rw [heq] at hd
  omega

/-- Depth decreases by `k` along `k` parent steps before reaching `root`. -/
theorem depth_iterate_parent (T : RootedTree V) {v : V} (hv : v ∈ T.verts) :
    ∀ {k : ℕ}, k ≤ T.depth v → T.depth (T.parent^[k] v) + k = T.depth v
  | 0, _ => by simp
  | k + 1, hk => by
    have hne : v ≠ T.root := by
      intro h; rw [h, T.depth_root] at hk; omega
    have hdp := T.depth_eq_succ_parent hv hne
    have hkp : k ≤ T.depth (T.parent v) := by omega
    have ih := T.depth_iterate_parent (T.parent_mem v hv) hkp
    rw [Function.iterate_succ_apply]
    omega

/-- `u` is a (reflexive) ancestor of `v` in `T`. -/
def IsAncestor (T : RootedTree V) (u v : V) : Prop :=
  u ∈ T.verts ∧ v ∈ T.verts ∧ ∃ k : ℕ, T.parent^[k] v = u

/-- Characterization of `IsAncestor` via iterated `parent`. -/
theorem isAncestor_iff {T : RootedTree V} {u v : V} :
    T.IsAncestor u v ↔ u ∈ T.verts ∧ v ∈ T.verts ∧ ∃ k : ℕ, T.parent^[k] v = u := by
  rfl

/-- Bounded-step characterization of `IsAncestor`, yielding decidability. -/
theorem isAncestor_iff_exists_lt (T : RootedTree V) (u v : V) :
    T.IsAncestor u v ↔ u ∈ T.verts ∧ v ∈ T.verts ∧ ∃ k < T.verts.card, T.parent^[k] v = u := by
  constructor
  · rintro ⟨hu, hv, k, hk⟩
    refine ⟨hu, hv, ?_⟩
    by_cases hle : k ≤ T.depth v
    · exact ⟨k, lt_of_le_of_lt hle (T.depth_lt_card hv), hk⟩
    · have hroot : u = T.root := by
        rw [← hk]
        exact T.iterate_parent_eq_root_of_le (T.iterate_parent_depth hv) (by omega)
      exact ⟨T.depth v, T.depth_lt_card hv, by rw [T.iterate_parent_depth hv, hroot]⟩
  · rintro ⟨hu, hv, k, _, hk⟩
    exact ⟨hu, hv, k, hk⟩

instance instDecidableIsAncestor (T : RootedTree V) (u v : V) : Decidable (T.IsAncestor u v) :=
  decidable_of_iff _ (T.isAncestor_iff_exists_lt u v).symm

/-- `u` is a strict ancestor of `v` in `T`. -/
@[expose] def IsStrictAncestor (T : RootedTree V) (u v : V) : Prop :=
  T.IsAncestor u v ∧ u ≠ v

instance instDecidableIsStrictAncestor (T : RootedTree V) (u v : V) :
    Decidable (T.IsStrictAncestor u v) := by
  unfold IsStrictAncestor; infer_instance

/-- Ancestor relation is reflexive on `T.verts`. -/
theorem isAncestor_refl (T : RootedTree V) {v : V} (hv : v ∈ T.verts) : T.IsAncestor v v :=
  ⟨hv, hv, 0, rfl⟩

/-- The root is an ancestor of every vertex in `T.verts`. -/
theorem root_isAncestor (T : RootedTree V) {v : V} (hv : v ∈ T.verts) :
    T.IsAncestor T.root v :=
  ⟨T.root_mem, hv, T.depth v, T.iterate_parent_depth hv⟩

/-- The parent of `v` is an ancestor of `v`. -/
theorem parent_isAncestor (T : RootedTree V) {v : V} (hv : v ∈ T.verts) :
    T.IsAncestor (T.parent v) v :=
  ⟨T.parent_mem v hv, hv, 1, rfl⟩

/-- Ancestor relation is transitive. -/
theorem IsAncestor.trans {T : RootedTree V} {u v w : V}
    (huv : T.IsAncestor u v) (hvw : T.IsAncestor v w) : T.IsAncestor u w := by
  rcases huv with ⟨hu, _, k₁, hk₁⟩
  rcases hvw with ⟨_, hw, k₂, hk₂⟩
  exact ⟨hu, hw, k₁ + k₂, by rw [Function.iterate_add_apply, hk₂, hk₁]⟩

/-- Depth is monotone along the ancestor relation. -/
theorem IsAncestor.depth_le {T : RootedTree V} {u v : V} (h : T.IsAncestor u v) :
    T.depth u ≤ T.depth v := by
  rcases h with ⟨_, hv, k, rfl⟩
  by_cases hle : k ≤ T.depth v
  · have := T.depth_iterate_parent hv hle; omega
  · rw [T.iterate_parent_eq_root_of_le (T.iterate_parent_depth hv) (by omega), T.depth_root]
    exact Nat.zero_le _

/-- Strict ancestor relation implies strictly smaller depth. -/
theorem IsStrictAncestor.depth_lt {T : RootedTree V} {u v : V} (h : T.IsStrictAncestor u v) :
    T.depth u < T.depth v := by
  rcases h with ⟨⟨hu, hv, k, hk⟩, hne⟩
  cases k with
  | zero => exact absurd hk.symm hne
  | succ k' =>
    by_cases hle : k' + 1 ≤ T.depth v
    · have := T.depth_iterate_parent hv hle
      rw [hk] at this
      omega
    · have hroot : u = T.root := by
        rw [← hk]
        exact T.iterate_parent_eq_root_of_le (T.iterate_parent_depth hv) (by omega)
      rw [hroot, T.depth_root]
      by_contra h0
      have hv0 : T.depth v = 0 := by omega
      have hvr : v = T.root := (T.depth_eq_zero_iff hv).mp hv0
      exact hne (hroot.trans hvr.symm)

/-- Ancestor relation is antisymmetric. -/
theorem IsAncestor.antisymm {T : RootedTree V} {u v : V}
    (huv : T.IsAncestor u v) (hvu : T.IsAncestor v u) : u = v := by
  by_contra hne
  have h1 := IsStrictAncestor.depth_lt ⟨huv, hne⟩
  have h2 := hvu.depth_le
  omega

/-- Strict ancestor characterization via `parent`. -/
theorem isStrictAncestor_iff_parent (T : RootedTree V) {u v : V} :
    T.IsStrictAncestor u v ↔ v ∈ T.verts ∧ v ≠ T.root ∧ T.IsAncestor u (T.parent v) := by
  constructor
  · rintro ⟨⟨hu, hv, k, hk⟩, hne⟩
    cases k with
    | zero => exact absurd hk.symm hne
    | succ k' =>
      have hvr : v ≠ T.root := by
        rintro rfl
        rw [T.iterate_parent_root] at hk
        exact hne hk.symm
      rw [Function.iterate_succ_apply] at hk
      exact ⟨hv, hvr, hu, T.parent_mem v hv, k', hk⟩
  · rintro ⟨hv, hvr, hup⟩
    have hanc : T.IsAncestor u v := hup.trans (T.parent_isAncestor hv)
    have hne : u ≠ v := by
      rintro rfl
      have h1 := hup.depth_le
      have h2 := T.depth_eq_succ_parent hv hvr
      omega
    exact ⟨hanc, hne⟩

/-- Two ancestors of the same vertex are comparable. -/
theorem isAncestor_total_of_descendant (T : RootedTree V) {u₁ u₂ v : V}
    (h₁ : T.IsAncestor u₁ v) (h₂ : T.IsAncestor u₂ v) :
    T.IsAncestor u₁ u₂ ∨ T.IsAncestor u₂ u₁ := by
  have hd₁ : T.parent^[T.depth v - T.depth u₁] v = u₁ := by
    rcases h₁ with ⟨hu₁, hv, k, hk⟩
    by_cases hle : k ≤ T.depth v
    · have hdk := T.depth_iterate_parent hv hle
      rw [hk] at hdk
      have : T.depth v - T.depth u₁ = k := by omega
      rw [this, hk]
    · have hr : u₁ = T.root := by
        rw [← hk]; exact T.iterate_parent_eq_root_of_le (T.iterate_parent_depth hv) (by omega)
      rw [hr, T.depth_root, Nat.sub_zero, T.iterate_parent_depth hv]
  have hd₂ : T.parent^[T.depth v - T.depth u₂] v = u₂ := by
    rcases h₂ with ⟨hu₂, hv, k, hk⟩
    by_cases hle : k ≤ T.depth v
    · have hdk := T.depth_iterate_parent hv hle
      rw [hk] at hdk
      have : T.depth v - T.depth u₂ = k := by omega
      rw [this, hk]
    · have hr : u₂ = T.root := by
        rw [← hk]; exact T.iterate_parent_eq_root_of_le (T.iterate_parent_depth hv) (by omega)
      rw [hr, T.depth_root, Nat.sub_zero, T.iterate_parent_depth hv]
  by_cases hle : T.depth u₁ ≤ T.depth u₂
  · left
    refine ⟨h₁.1, h₂.1, T.depth u₂ - T.depth u₁, ?_⟩
    have hsum : (T.depth u₂ - T.depth u₁) + (T.depth v - T.depth u₂) = T.depth v - T.depth u₁ := by
      have := h₂.depth_le; omega
    calc T.parent^[T.depth u₂ - T.depth u₁] u₂
        = T.parent^[T.depth u₂ - T.depth u₁] (T.parent^[T.depth v - T.depth u₂] v) := by rw [hd₂]
      _ = T.parent^[(T.depth u₂ - T.depth u₁) + (T.depth v - T.depth u₂)] v :=
          (Function.iterate_add_apply T.parent _ _ v).symm
      _ = T.parent^[T.depth v - T.depth u₁] v := by rw [hsum]
      _ = u₁ := hd₁
  · right
    refine ⟨h₂.1, h₁.1, T.depth u₁ - T.depth u₂, ?_⟩
    have hsum : (T.depth u₁ - T.depth u₂) + (T.depth v - T.depth u₁) = T.depth v - T.depth u₂ := by
      have := h₁.depth_le; omega
    calc T.parent^[T.depth u₁ - T.depth u₂] u₁
        = T.parent^[T.depth u₁ - T.depth u₂] (T.parent^[T.depth v - T.depth u₁] v) := by rw [hd₁]
      _ = T.parent^[(T.depth u₁ - T.depth u₂) + (T.depth v - T.depth u₁)] v :=
          (Function.iterate_add_apply T.parent _ _ v).symm
      _ = T.parent^[T.depth v - T.depth u₂] v := by rw [hsum]
      _ = u₂ := hd₂

/-- The set of all descendants `desc_T(u)` of `u` (including `u` itself; `main.tex:351`). -/
def descendants (T : RootedTree V) (u : V) : Finset V :=
  T.verts.filter fun v ↦ T.IsAncestor u v

/-- Membership characterization for `descendants`. -/
@[simp]
theorem mem_descendants {T : RootedTree V} {u v : V} :
    v ∈ T.descendants u ↔ T.IsAncestor u v := by
  simp only [descendants, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ h.2.1

/-- Every non-root vertex has a leaf descendant. -/
theorem exists_leaf_descendant (T : RootedTree V) {u : V} (hu : u ∈ T.verts) (hne : u ≠ T.root) :
    ∃ l, T.IsLeaf l ∧ T.IsAncestor u l := by
  have hne_desc : (T.descendants u).Nonempty := ⟨u, mem_descendants.mpr (T.isAncestor_refl hu)⟩
  obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_max_image (T.descendants u) T.depth hne_desc
  have hanc : T.IsAncestor u l := mem_descendants.mp hl_mem
  have hl_ne : l ≠ T.root := by
    rintro rfl
    have h1 := hanc.depth_le
    rw [T.depth_root] at h1
    exact hne ((T.depth_eq_zero_iff hu).mp (Nat.eq_zero_of_le_zero h1))
  refine ⟨l, ⟨hanc.2.1, hl_ne, ?_⟩, hanc⟩
  by_contra hdeg
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hdeg)
  rw [mem_children] at hc
  have hc_anc : T.IsAncestor u c :=
    hanc.trans (by rw [← hc.2.2]; exact T.parent_isAncestor hc.1)
  have hle := hl_max c (mem_descendants.mpr hc_anc)
  have hdp := T.depth_eq_succ_parent hc.1 hc.2.1
  rw [hc.2.2] at hdp
  omega

/-- A root-to-leaf-direction path `v_1 ... v_k` in `T` (`main.tex:386-387`). -/
def IsPath (T : RootedTree V) : List V → Prop
  | [] => False
  | [v] => v ∈ T.verts
  | u :: v :: rest =>
    u ∈ T.verts ∧ v ∈ T.verts ∧ v ≠ T.root ∧ T.parent v = u ∧ T.IsPath (v :: rest)

/-- The canonical root-to-`v` path of length `depth v + 1`, built by fuel recursion. -/
private def pathFromRootFuel (T : RootedTree V) : ℕ → V → List V
  | 0, v => [v]
  | n + 1, v => if v = T.root then [T.root] else pathFromRootFuel T n (T.parent v) ++ [v]

/-- The unique path from `root(T)` down to `v`. -/
def pathFromRoot (T : RootedTree V) (v : V) : List V :=
  pathFromRootFuel T T.verts.card v

private theorem pathFromRootFuel_eq_of_ge (T : RootedTree V) :
    ∀ {n m : ℕ} {v : V}, v ∈ T.verts → T.depth v ≤ n → T.depth v ≤ m →
      pathFromRootFuel T n v = pathFromRootFuel T m v
  | 0, m, v, hv, hn, _ => by
    have hvr : v = T.root := (T.depth_eq_zero_iff hv).mp (Nat.eq_zero_of_le_zero hn)
    subst hvr; cases m <;> simp [pathFromRootFuel]
  | n + 1, 0, v, hv, _, hm => by
    have hvr : v = T.root := (T.depth_eq_zero_iff hv).mp (Nat.eq_zero_of_le_zero hm)
    subst hvr; simp [pathFromRootFuel]
  | n + 1, m + 1, v, hv, hn, hm => by
    by_cases hvr : v = T.root
    · subst hvr; simp [pathFromRootFuel]
    · have hdp := T.depth_eq_succ_parent hv hvr
      simp only [pathFromRootFuel, hvr, ↓reduceIte]
      rw [pathFromRootFuel_eq_of_ge T (n := n) (m := m) (T.parent_mem v hv) (by omega) (by omega)]

/-- The path from `root` to `root` is `[root]`. -/
@[simp]
theorem pathFromRoot_root (T : RootedTree V) : T.pathFromRoot T.root = [T.root] := by
  unfold pathFromRoot
  have hpos : 0 < T.verts.card := Finset.card_pos.mpr ⟨T.root, T.root_mem⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [hn]
  simp [pathFromRootFuel]

/-- Unfolding equation for `pathFromRoot` at a non-root vertex. -/
theorem pathFromRoot_of_ne_root (T : RootedTree V) {v : V} (hv : v ∈ T.verts) (hne : v ≠ T.root) :
    T.pathFromRoot v = T.pathFromRoot (T.parent v) ++ [v] := by
  unfold pathFromRoot
  have hlt := T.depth_lt_card hv
  have hdp := T.depth_eq_succ_parent hv hne
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.verts.card ≠ 0)
  have h1 : pathFromRootFuel T T.verts.card v =
      pathFromRootFuel T n (T.parent v) ++ [v] := by
    rw [hn]
    simp only [pathFromRootFuel, hne, ↓reduceIte]
  rw [h1, pathFromRootFuel_eq_of_ge T (n := n) (m := T.verts.card) (T.parent_mem v hv)
    (by omega) (by omega)]

end RootedTree

/-! ### Node-labeled and edge-labeled abstract merge trees -/

/-- A node-labeled abstract merge tree as defined in `main.tex:360-367`:
an unordered rooted tree with `deg(root) = 1`, `deg(v) ≠ 1` for all `v ≠ root`, and strictly
increasing node labels `f(c) > f(p)` along every edge `(c, p)`. -/
structure NodeMergeTree (V : Type*) [DecidableEq V] extends RootedTree V where
  /-- The root has exactly one child. -/
  root_deg : toRootedTree.deg toRootedTree.root = 1
  /-- Every non-root vertex has degree `0` (leaf) or `≥ 2` (inner node). -/
  inner_deg : ∀ v ∈ toRootedTree.verts, v ≠ toRootedTree.root → toRootedTree.deg v ≠ 1
  /-- Node scalar labels `f : V(T) → ℝ`. -/
  nodeLabel : V → ℝ
  /-- Every child has strictly larger scalar label than its parent. -/
  label_strict : ∀ c ∈ toRootedTree.verts, c ≠ toRootedTree.root →
    nodeLabel (toRootedTree.parent c) < nodeLabel c

/-- An edge-labeled abstract merge tree (`main.tex:369-374`), also accommodating the empty tree
`⊥` consisting of a single root node and no edges (`main.tex:353`). Each non-root vertex `c`
stores the positive persistence `weight c > 0` of its parent edge `(c, parent c)`. -/
structure EdgeMergeTree (V : Type*) [DecidableEq V] extends RootedTree V where
  /-- Either `T = ⊥` (one vertex, zero edges) or the root has degree `1`. -/
  root_deg : toRootedTree.verts.card = 1 ∨ toRootedTree.deg toRootedTree.root = 1
  /-- Every non-root vertex has degree `≠ 1`. -/
  inner_deg : ∀ v ∈ toRootedTree.verts, v ≠ toRootedTree.root → toRootedTree.deg v ≠ 1
  /-- Edge persistence function `ℓ((c, parent c)) = weight c`. -/
  weight : V → ℝ
  /-- Every edge has strictly positive persistence. -/
  weight_pos : ∀ c ∈ toRootedTree.verts, c ≠ toRootedTree.root → 0 < weight c

namespace EdgeMergeTree

variable {V W U : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- The empty abstract merge tree `⊥` with single vertex `r` and no edges (`main.tex:353`). -/
@[expose] def bot (r : V) : EdgeMergeTree V where
  verts := {r}
  root := r
  root_mem := Finset.mem_singleton_self r
  parent := fun _ ↦ r
  parent_root := rfl
  parent_mem := fun _ _ ↦ Finset.mem_singleton_self r
  reaches_root := fun _ _ ↦ ⟨1, rfl⟩
  root_deg := Or.inl (Finset.card_singleton r)
  inner_deg := fun _ hv hne ↦ absurd (Finset.mem_singleton.mp hv) hne
  weight := fun _ ↦ 0
  weight_pos := fun _ hc hne ↦ absurd (Finset.mem_singleton.mp hc) hne

/-- The total persistence `‖T‖ = ∑_{e ∈ E(T)} ℓ(e)` (`main.tex:374`). -/
def totalPersistence (T : EdgeMergeTree V) : ℝ :=
  ∑ v ∈ T.verts.erase T.root, T.weight v

/-- Sum expression for `totalPersistence`. -/
theorem totalPersistence_eq_sum (T : EdgeMergeTree V) :
    T.totalPersistence = ∑ v ∈ T.verts.erase T.root, T.weight v := by rfl

/-- Total persistence of `⊥` is `0`. -/
@[simp]
theorem totalPersistence_bot (r : V) : (bot r).totalPersistence = 0 := by
  simp [totalPersistence, bot]

/-- Total persistence is always nonnegative. -/
theorem totalPersistence_nonneg (T : EdgeMergeTree V) : 0 ≤ T.totalPersistence := by
  apply Finset.sum_nonneg
  intro v hv
  rw [Finset.mem_erase] at hv
  exact le_of_lt (T.weight_pos v hv.2 hv.1)

/-- Persistence of a path `v_1 ... v_k` in `T`: `ℓ(v_1 ... v_k) = ∑_{i=2}^k ℓ(v_i, v_{i-1})`
(`main.tex:391`). -/
def pathWeight (T : EdgeMergeTree V) : List V → ℝ
  | [] => 0
  | [_] => 0
  | _ :: v :: rest => T.weight v + T.pathWeight (v :: rest)

/-- `pathWeight` distributes over appending a single vertex to a nonempty path. -/
theorem pathWeight_append_singleton (T : EdgeMergeTree V) :
    ∀ (p : List V), p ≠ [] → ∀ v : V,
      T.pathWeight (p ++ [v]) = T.pathWeight p + T.weight v := by
  intro p hp v
  induction p with
  | nil => exact absurd rfl hp
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathWeight]
    | cons b rest' =>
      change T.weight b + T.pathWeight ((b :: rest') ++ [v]) =
        T.weight b + T.pathWeight (b :: rest') + T.weight v
      rw [ih (List.cons_ne_nil _ _)]
      ring

/-- The cumulative edge weight along the root-to-`v` path. -/
def rootPathWeight (T : EdgeMergeTree V) (v : V) : ℝ :=
  T.pathWeight (T.pathFromRoot v)

/-- The root has cumulative path weight `0`. -/
@[simp]
theorem rootPathWeight_root (T : EdgeMergeTree V) : T.rootPathWeight T.root = 0 := by
  rw [rootPathWeight, T.pathFromRoot_root]; rfl

/-- For a non-root vertex `v`, `rootPathWeight v = rootPathWeight (parent v) + weight v`. -/
theorem rootPathWeight_of_ne_root (T : EdgeMergeTree V) {v : V} (hv : v ∈ T.verts)
    (hne : v ≠ T.root) :
    T.rootPathWeight v = T.rootPathWeight (T.parent v) + T.weight v := by
  unfold rootPathWeight
  rw [T.pathFromRoot_of_ne_root hv hne]
  have hpne : T.pathFromRoot (T.parent v) ≠ [] := by
    intro hempty
    have hmem : T.parent v ∈ T.verts := T.parent_mem v hv
    by_cases hpr : T.parent v = T.root
    · rw [hpr, T.pathFromRoot_root] at hempty; simp at hempty
    · rw [T.pathFromRoot_of_ne_root hmem hpr] at hempty; simp at hempty
  exact T.pathWeight_append_singleton _ hpne v

/-- Convert a non-empty edge-labeled merge tree to a node-labeled abstract merge tree by placing
the root at scalar value `r₀` (`main.tex:373`). -/
@[expose] def toNodeMergeTree (T : EdgeMergeTree V) (h : T.verts.card ≠ 1) (r₀ : ℝ) :
    NodeMergeTree V where
  toRootedTree := T.toRootedTree
  root_deg := T.root_deg.resolve_left h
  inner_deg := T.inner_deg
  nodeLabel := fun v ↦ r₀ + T.rootPathWeight v
  label_strict := fun c hc hne ↦ by
    rw [T.rootPathWeight_of_ne_root hc hne]
    linarith [T.weight_pos c hc hne]

end EdgeMergeTree

namespace NodeMergeTree

variable {V : Type*} [DecidableEq V]

/-- Convert a node-labeled abstract merge tree to its edge-labeled representation via
`ℓ_f((u, v)) = |f(u) - f(v)|` (`main.tex:372`). -/
@[expose] def toEdgeMergeTree (T : NodeMergeTree V) : EdgeMergeTree V where
  toRootedTree := T.toRootedTree
  root_deg := Or.inr T.root_deg
  inner_deg := T.inner_deg
  weight := fun c ↦ |T.nodeLabel c - T.nodeLabel (T.parent c)|
  weight_pos := fun c hc hne ↦ by
    have hlt := T.label_strict c hc hne
    rw [abs_of_pos (sub_pos.mpr hlt)]
    linarith

/-- A `NodeMergeTree` always has at least two vertices (`root` and its unique child). -/
theorem verts_card_ne_one (T : NodeMergeTree V) : T.verts.card ≠ 1 := by
  intro h1
  have hr : (T.children T.root).card = 1 := T.root_deg
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (T.children T.root).card)
  rw [RootedTree.mem_children] at hc
  have hsub : ({T.root, c} : Finset V) ⊆ T.verts := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact T.root_mem
    · exact hc.1
  have h2 : 2 ≤ T.verts.card := by
    calc 2 = ({T.root, c} : Finset V).card := (Finset.card_pair hc.2.1.symm).symm
      _ ≤ T.verts.card := Finset.card_le_card hsub
  omega

/-- Round-trip identity: converting a `NodeMergeTree` to edge labels and back with root value
`f(root)` recovers the exact node labels on `V(T)` (`main.tex:371-373`). -/
theorem toEdgeMergeTree_toNodeMergeTree (T : NodeMergeTree V) {v : V} (hv : v ∈ T.verts) :
    (T.toEdgeMergeTree.toNodeMergeTree T.verts_card_ne_one (T.nodeLabel T.root)).nodeLabel v =
      T.nodeLabel v := by
  suffices ∀ n : ℕ, ∀ u ∈ T.verts, T.depth u = n →
      T.nodeLabel T.root + T.toEdgeMergeTree.rootPathWeight u = T.nodeLabel u from
    this (T.depth v) v hv rfl
  intro n
  induction n with
  | zero =>
    intro u hu hd
    have hur : u = T.root := (T.depth_eq_zero_iff hu).mp hd
    subst hur
    have h0 : T.toEdgeMergeTree.rootPathWeight T.root = 0 := EdgeMergeTree.rootPathWeight_root _
    linarith
  | succ n ih =>
    intro u hu hd
    have hne : u ≠ T.root := by
      rintro rfl; rw [T.depth_root] at hd; omega
    have hdp := T.depth_eq_succ_parent hu hne
    have hp_ih := ih (T.parent u) (T.parent_mem u hu) (by omega)
    have hstep : T.toEdgeMergeTree.rootPathWeight u =
        T.toEdgeMergeTree.rootPathWeight (T.parent u) + T.toEdgeMergeTree.weight u :=
      T.toEdgeMergeTree.rootPathWeight_of_ne_root hu hne
    have hlt := T.label_strict u hu hne
    have hw : T.toEdgeMergeTree.weight u = T.nodeLabel u - T.nodeLabel (T.parent u) := by
      simp only [toEdgeMergeTree]
      exact abs_of_pos (sub_pos.mpr hlt)
    linarith

end NodeMergeTree

/-- Round-trip identity: converting a non-empty `EdgeMergeTree` to node labels (for any root
value `r₀`) and back recovers the exact edge weights on `E(T)` (`main.tex:371-373`). -/
theorem EdgeMergeTree.toNodeMergeTree_toEdgeMergeTree {V : Type*} [DecidableEq V]
    (T : EdgeMergeTree V) (h : T.verts.card ≠ 1) (r₀ : ℝ) {c : V} (hc : c ∈ T.verts)
    (hne : c ≠ T.root) :
    (T.toNodeMergeTree h r₀).toEdgeMergeTree.weight c = T.weight c := by
  simp only [NodeMergeTree.toEdgeMergeTree, toNodeMergeTree]
  rw [T.rootPathWeight_of_ne_root hc hne]
  have hpos := T.weight_pos c hc hne
  have hsub : r₀ + (T.rootPathWeight (T.parent c) + T.weight c) -
      (r₀ + T.rootPathWeight (T.parent c)) = T.weight c := by ring
  rw [hsub, abs_of_pos hpos]

/-! ### Unweighted and edge-weighted rooted-tree isomorphisms -/

/-- An unweighted rooted-tree isomorphism between `T₁` and `T₂`. -/
structure TreeIso {V W : Type*} [DecidableEq V] [DecidableEq W]
    (T₁ : RootedTree V) (T₂ : RootedTree W) where
  /-- Forward vertex map. -/
  toFun : V → W
  /-- Inverse vertex map. -/
  invFun : W → V
  /-- Forward map sends `V(T₁)` into `V(T₂)`. -/
  map_mem : ∀ v ∈ T₁.verts, toFun v ∈ T₂.verts
  /-- Inverse map sends `V(T₂)` into `V(T₁)`. -/
  inv_mem : ∀ w ∈ T₂.verts, invFun w ∈ T₁.verts
  /-- Left inverse on `V(T₁)`. -/
  left_inv : ∀ v ∈ T₁.verts, invFun (toFun v) = v
  /-- Right inverse on `V(T₂)`. -/
  right_inv : ∀ w ∈ T₂.verts, toFun (invFun w) = w
  /-- Preserves the root. -/
  map_root : toFun T₁.root = T₂.root
  /-- Preserves the parent map on `V(T₁)`. -/
  map_parent : ∀ v ∈ T₁.verts, toFun (T₁.parent v) = T₂.parent (toFun v)

namespace TreeIso

variable {V W U : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- Reflexivity of `TreeIso`. -/
@[expose] def refl (T : RootedTree V) : TreeIso T T where
  toFun := id
  invFun := id
  map_mem := fun _ hv ↦ hv
  inv_mem := fun _ hv ↦ hv
  left_inv := fun _ _ ↦ rfl
  right_inv := fun _ _ ↦ rfl
  map_root := rfl
  map_parent := fun _ _ ↦ rfl

/-- Forward map of `TreeIso.refl` is the identity. -/
@[simp]
theorem refl_toFun (T : RootedTree V) (v : V) : (TreeIso.refl T).toFun v = v := rfl

/-- Inverse map of `TreeIso.refl` is the identity. -/
@[simp]
theorem refl_invFun (T : RootedTree V) (v : V) : (TreeIso.refl T).invFun v = v := rfl

/-- Symmetry of `TreeIso`. -/
@[expose] def symm {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂) :
    TreeIso T₂ T₁ where
  toFun := e.invFun
  invFun := e.toFun
  map_mem := e.inv_mem
  inv_mem := e.map_mem
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_root := by rw [← e.map_root, e.left_inv T₁.root T₁.root_mem]
  map_parent := fun w hw ↦ by
    have h1 := e.map_parent (e.invFun w) (e.inv_mem w hw)
    rw [e.right_inv w hw] at h1
    have h2 := congrArg e.invFun h1
    rw [e.left_inv _ (T₁.parent_mem _ (e.inv_mem w hw))] at h2
    exact h2.symm

/-- Forward map of `e.symm` is `e.invFun`. -/
@[simp]
theorem symm_toFun {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂) (w : W) :
    e.symm.toFun w = e.invFun w := rfl

/-- Inverse map of `e.symm` is `e.toFun`. -/
@[simp]
theorem symm_invFun {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂) (v : V) :
    e.symm.invFun v = e.toFun v := rfl

/-- Transitivity of `TreeIso`. -/
@[expose] def trans {T₁ : RootedTree V} {T₂ : RootedTree W} {T₃ : RootedTree U}
    (e₁ : TreeIso T₁ T₂) (e₂ : TreeIso T₂ T₃) : TreeIso T₁ T₃ where
  toFun := fun v ↦ e₂.toFun (e₁.toFun v)
  invFun := fun u ↦ e₁.invFun (e₂.invFun u)
  map_mem := fun v hv ↦ e₂.map_mem _ (e₁.map_mem v hv)
  inv_mem := fun u hu ↦ e₁.inv_mem _ (e₂.inv_mem u hu)
  left_inv := fun v hv ↦ by rw [e₂.left_inv _ (e₁.map_mem v hv), e₁.left_inv v hv]
  right_inv := fun u hu ↦ by rw [e₁.right_inv _ (e₂.inv_mem u hu), e₂.right_inv u hu]
  map_root := by rw [e₁.map_root, e₂.map_root]
  map_parent := fun v hv ↦ by rw [e₁.map_parent v hv, e₂.map_parent _ (e₁.map_mem v hv)]

/-- `TreeIso` is injective on `T₁.verts`. -/
theorem injOn {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂) {u v : V}
    (hu : u ∈ T₁.verts) (hv : v ∈ T₁.verts) (h : e.toFun u = e.toFun v) : u = v := by
  have := congrArg e.invFun h
  rwa [e.left_inv u hu, e.left_inv v hv] at this

/-- `TreeIso` preserves iterated `parent`. -/
theorem map_iterate_parent {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂)
    {v : V} (hv : v ∈ T₁.verts) :
    ∀ k : ℕ, e.toFun (T₁.parent^[k] v) = T₂.parent^[k] (e.toFun v) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      e.map_parent _ (T₁.iterate_parent_mem hv k), ih]

/-- `TreeIso` preserves `IsAncestor`. -/
theorem map_isAncestor_iff {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂)
    {u v : V} (hu : u ∈ T₁.verts) (hv : v ∈ T₁.verts) :
    T₂.IsAncestor (e.toFun u) (e.toFun v) ↔ T₁.IsAncestor u v := by
  constructor
  · rintro ⟨_, _, k, hk⟩
    refine ⟨hu, hv, k, ?_⟩
    rw [← e.map_iterate_parent hv k] at hk
    exact e.injOn (T₁.iterate_parent_mem hv k) hu hk
  · rintro ⟨_, _, k, hk⟩
    exact ⟨e.map_mem u hu, e.map_mem v hv, k, by rw [← e.map_iterate_parent hv k, hk]⟩

/-- `TreeIso` preserves `verts.card`. -/
theorem card_verts_eq {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂) :
    T₁.verts.card = T₂.verts.card :=
  Finset.card_bij (fun v _ ↦ e.toFun v) (fun v hv ↦ e.map_mem v hv)
    (fun _ hu _ hv h ↦ e.injOn hu hv h)
    (fun w hw ↦ ⟨e.invFun w, e.inv_mem w hw, e.right_inv w hw⟩)

/-- `TreeIso` preserves `deg`. -/
theorem deg_eq {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂)
    {p : V} (hp : p ∈ T₁.verts) : T₂.deg (e.toFun p) = T₁.deg p := by
  symm
  refine Finset.card_bij (fun c _ ↦ e.toFun c) (fun c hc ↦ ?_)
    (fun _ hu _ hv h ↦ e.injOn (T₁.children_subset p hu) (T₁.children_subset p hv) h)
    (fun w hw ↦ ?_)
  · rw [RootedTree.mem_children] at hc ⊢
    refine ⟨e.map_mem c hc.1, ?_, by rw [← e.map_parent c hc.1, hc.2.2]⟩
    intro hroot
    rw [← e.map_root] at hroot
    exact hc.2.1 (e.injOn hc.1 T₁.root_mem hroot)
  · rw [RootedTree.mem_children] at hw
    refine ⟨e.invFun w, ?_, e.right_inv w hw.1⟩
    rw [RootedTree.mem_children]
    refine ⟨e.inv_mem w hw.1, ?_, ?_⟩
    · intro hr
      have := congrArg e.toFun hr
      rw [e.right_inv w hw.1, e.map_root] at this
      exact hw.2.1 this
    · have h1 := e.symm.map_parent w hw.1
      rw [hw.2.2] at h1
      simpa [TreeIso.symm, e.left_inv p hp] using h1.symm

/-- `TreeIso` preserves `IsLeaf`. -/
theorem map_isLeaf_iff {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂)
    {v : V} (hv : v ∈ T₁.verts) : T₂.IsLeaf (e.toFun v) ↔ T₁.IsLeaf v := by
  simp only [RootedTree.IsLeaf, hv, e.map_mem v hv, true_and, e.deg_eq hv]
  constructor <;> intro ⟨hne, hdeg⟩
  · refine ⟨?_, hdeg⟩
    rintro rfl; exact hne e.map_root
  · refine ⟨?_, hdeg⟩
    intro hr; rw [← e.map_root] at hr; exact hne (e.injOn hv T₁.root_mem hr)

/-- `TreeIso` preserves `leaves.card`. -/
theorem card_leaves_eq {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂) :
    T₁.leaves.card = T₂.leaves.card :=
  Finset.card_bij (fun v _ ↦ e.toFun v)
    (fun v hv ↦ RootedTree.mem_leaves.mpr
      ((e.map_isLeaf_iff (RootedTree.mem_leaves.mp hv).1).mpr (RootedTree.mem_leaves.mp hv)))
    (fun _ hu _ hv h ↦ e.injOn (RootedTree.mem_leaves.mp hu).1 (RootedTree.mem_leaves.mp hv).1 h)
    (fun w hw ↦ by
      have hw' := RootedTree.mem_leaves.mp hw
      refine ⟨e.invFun w, RootedTree.mem_leaves.mpr ?_, e.right_inv w hw'.1⟩
      have hiff := e.map_isLeaf_iff (e.inv_mem w hw'.1)
      rw [e.right_inv w hw'.1] at hiff
      exact hiff.mp hw')

/-- `TreeIso` preserves `depth`. -/
theorem depth_eq {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂)
    {v : V} (hv : v ∈ T₁.verts) : T₂.depth (e.toFun v) = T₁.depth v := by
  have h1 : T₂.parent^[T₁.depth v] (e.toFun v) = T₂.root := by
    rw [← e.map_iterate_parent hv (T₁.depth v), T₁.iterate_parent_depth hv, e.map_root]
  have h2 : T₂.depth (e.toFun v) ≤ T₁.depth v := by
    by_contra hlt
    exact T₂.iterate_parent_ne_root_of_lt_depth (e.map_mem v hv) (by omega) h1
  have h3 : T₁.parent^[T₂.depth (e.toFun v)] v = T₁.root := by
    have := T₂.iterate_parent_depth (e.map_mem v hv)
    rw [← e.map_iterate_parent hv, ← e.map_root] at this
    exact e.injOn (T₁.iterate_parent_mem hv _) T₁.root_mem this
  have h4 : T₁.depth v ≤ T₂.depth (e.toFun v) := by
    by_contra hlt
    exact T₁.iterate_parent_ne_root_of_lt_depth hv (by omega) h3
  omega

end TreeIso

/-- An edge-labeled rooted-tree isomorphism between two `EdgeMergeTree`s. -/
structure EdgeMergeTree.Iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) extends
    TreeIso T₁.toRootedTree T₂.toRootedTree where
  /-- Edge weights are preserved on all non-root vertices. -/
  map_weight : ∀ v ∈ T₁.verts, v ≠ T₁.root → T₂.weight (toFun v) = T₁.weight v

namespace EdgeMergeTree.Iso

variable {V W U : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- Reflexivity of `EdgeMergeTree.Iso`. -/
@[expose] def refl (T : EdgeMergeTree V) : Iso T T where
  toTreeIso := TreeIso.refl T.toRootedTree
  map_weight := fun _ _ _ ↦ rfl

/-- Symmetry of `EdgeMergeTree.Iso`. -/
@[expose] def symm {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W} (e : Iso T₁ T₂) :
    Iso T₂ T₁ where
  toTreeIso := e.toTreeIso.symm
  map_weight := fun w hw hne ↦ by
    have hinv_ne : e.invFun w ≠ T₁.root := by
      intro hr
      have := congrArg e.toFun hr
      rw [e.right_inv w hw, e.map_root] at this
      exact hne this
    have h := e.map_weight (e.invFun w) (e.inv_mem w hw) hinv_ne
    rw [e.right_inv w hw] at h
    exact h.symm

/-- Transitivity of `EdgeMergeTree.Iso`. -/
@[expose] def trans {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W} {T₃ : EdgeMergeTree U}
    (e₁ : Iso T₁ T₂) (e₂ : Iso T₂ T₃) : Iso T₁ T₃ where
  toTreeIso := e₁.toTreeIso.trans e₂.toTreeIso
  map_weight := fun v hv hne ↦ by
    have hne₂ : e₁.toFun v ≠ T₂.root := by
      intro hr
      rw [← e₁.map_root] at hr
      exact hne (e₁.toTreeIso.injOn hv T₁.root_mem hr)
    exact (e₂.map_weight _ (e₁.map_mem v hv) hne₂).trans (e₁.map_weight v hv hne)

/-- Isomorphic edge merge trees have the same total persistence. -/
theorem totalPersistence_eq {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W} (e : Iso T₁ T₂) :
    T₁.totalPersistence = T₂.totalPersistence := by
  unfold totalPersistence
  refine Finset.sum_bij (fun v _ ↦ e.toFun v) (fun v hv ↦ ?_)
    (fun _ hu _ hv h ↦ e.toTreeIso.injOn (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hv).2 h)
    (fun w hw ↦ ?_) (fun v hv ↦ ?_)
  · rw [Finset.mem_erase] at hv ⊢
    refine ⟨?_, e.map_mem v hv.2⟩
    intro hr; rw [← e.map_root] at hr
    exact hv.1 (e.toTreeIso.injOn hv.2 T₁.root_mem hr)
  · rw [Finset.mem_erase] at hw
    refine ⟨e.invFun w, Finset.mem_erase.mpr ⟨?_, e.inv_mem w hw.2⟩, e.right_inv w hw.2⟩
    intro hr
    have := congrArg e.toFun hr
    rw [e.right_inv w hw.2, e.map_root] at this
    exact hw.1 this
  · rw [Finset.mem_erase] at hv
    exact (e.map_weight v hv.2 hv.1).symm

end EdgeMergeTree.Iso

namespace EdgeMergeTree

variable {V : Type*} [DecidableEq V]

/-- Reindex an `EdgeMergeTree V` into `EdgeMergeTree W` along any injection `f : V → W` on
`T.verts` (used to embed finite abstract merge trees into `EdgeMergeTree ℕ`). -/
noncomputable def mapVerts {W : Type*} [DecidableEq W] (T : EdgeMergeTree V) (f : V → W)
    (hf : Set.InjOn f (T.verts : Set V)) : EdgeMergeTree W := by
  classical
  let g : W → V := fun w ↦ if h : ∃ v ∈ T.verts, f v = w then h.choose else T.root
  have hgf : ∀ v ∈ T.verts, g (f v) = v := fun v hv ↦ by
    have hex : ∃ u ∈ T.verts, f u = f v := ⟨v, hv, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact hf hex.choose_spec.1 hv hex.choose_spec.2
  have hg_mem : ∀ w ∈ T.verts.image f, g w ∈ T.verts := fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    rw [hgf v hv]; exact hv
  let R : RootedTree W :=
    { verts := T.verts.image f
      root := f T.root
      root_mem := Finset.mem_image_of_mem f T.root_mem
      parent := fun w ↦ f (T.parent (g w))
      parent_root := by rw [hgf T.root T.root_mem, T.parent_root]
      parent_mem := fun w hw ↦ Finset.mem_image_of_mem f (T.parent_mem _ (hg_mem w hw))
      reaches_root := fun w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨k, hk⟩ := T.reaches_root v hv
        refine ⟨k, ?_⟩
        suffices ∀ m : ℕ, (fun w ↦ f (T.parent (g w)))^[m] (f v) = f (T.parent^[m] v) by
          rw [this k, hk]
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            hgf _ (T.iterate_parent_mem hv m)] }
  have hch_card : ∀ v ∈ T.verts, R.deg (f v) = T.deg v := by
    intro v hv
    symm
    refine Finset.card_bij (fun c _ ↦ f c) (fun c hc ↦ ?_)
      (fun _ ha _ hb hab ↦ hf (T.children_subset v ha) (T.children_subset v hb) hab)
      (fun w hw ↦ ?_)
    · rw [RootedTree.mem_children] at hc ⊢
      refine ⟨Finset.mem_image_of_mem f hc.1, ?_, ?_⟩
      · intro heq; exact hc.2.1 (hf hc.1 T.root_mem heq)
      · exact (congrArg f (congrArg T.parent (hgf c hc.1))).trans (congrArg f hc.2.2)
    · rw [RootedTree.mem_children] at hw
      obtain ⟨c, hcT, rfl⟩ := Finset.mem_image.mp hw.1
      refine ⟨c, RootedTree.mem_children.mpr ⟨hcT, ?_, ?_⟩, rfl⟩
      · rintro rfl; exact hw.2.1 rfl
      · have hpar : f (T.parent (g (f c))) = f v := hw.2.2
        rw [hgf c hcT] at hpar
        exact hf (T.parent_mem c hcT) hv hpar
  exact
    { toRootedTree := R
      root_deg := by
        rcases T.root_deg with h1 | h1
        · left; change (T.verts.image f).card = 1
          rw [Finset.card_image_of_injOn hf, h1]
        · right; rw [hch_card T.root T.root_mem]; exact h1
      inner_deg := fun w hw hne ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        rw [hch_card v hv]
        exact T.inner_deg v hv (fun hr ↦ hne (hr ▸ rfl))
      weight := fun w ↦ T.weight (g w)
      weight_pos := fun w hw hne ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        rw [hgf v hv]
        exact T.weight_pos v hv (fun hr ↦ hne (hr ▸ rfl)) }

/-- `mapVerts` yields an isomorphic `EdgeMergeTree`. -/
noncomputable def mapVertsIso {W : Type*} [DecidableEq W] (T : EdgeMergeTree V) (f : V → W)
    (hf : Set.InjOn f (T.verts : Set V)) : Iso T (T.mapVerts f hf) := by
  classical
  let g : W → V := fun w ↦ if h : ∃ v ∈ T.verts, f v = w then h.choose else T.root
  have hgf : ∀ v ∈ T.verts, g (f v) = v := fun v hv ↦ by
    have hex : ∃ u ∈ T.verts, f u = f v := ⟨v, hv, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact hf hex.choose_spec.1 hv hex.choose_spec.2
  exact
    { toFun := f
      invFun := g
      map_mem := fun v hv ↦ Finset.mem_image_of_mem f hv
      inv_mem := fun w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        rw [hgf v hv]; exact hv
      left_inv := hgf
      right_inv := fun w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        rw [hgf v hv]
      map_root := rfl
      map_parent := fun v hv ↦ by
        change f (T.parent v) = f (T.parent (g (f v)))
        rw [hgf v hv]
      map_weight := fun v hv _ ↦ by
        change T.weight (g (f v)) = T.weight v
        rw [hgf v hv] }

end EdgeMergeTree

end Papers.arxiv_2308_08484
