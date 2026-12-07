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

public import Papers.arxiv_2308_08484.EditOps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contraction-Valid Vertex Subsets, Pruning, and Canonical Paths

Develops the static subset theory underlying deformation-based edit mappings in Section 2 of
Wetzels, Anders, and Garth (`arXiv:2308.08484`, `main.tex:533-565`). For a subset `K ⊆ V(T)`
containing `root(T)`, we define:

* the nearest-ancestor parent map `parentIn T K` and induced rooted tree `restrictRooted`,
* the active branch count `activeBranchCount T K u` (`∑ (1 - d̂_{c_i})` in `main.tex:549`),
* the pruning predicate `IsPruned T K u` (`u ∉ K` with exactly one active child subtree),
* the canonical upward edge set `canonicalPathSet T K v` from each `v ∈ K \ {root}` to its
  least non-pruned strict ancestor (the imaginary parent in `main.tex:552-555`),
* the induced edge weight `inducedWeight T K v` and deletion cost `delCost T K`.

## Main definitions

* `EdgeMergeTree.ValidSubset`: contraction-valid vertex subset `K ⊆ V(T)`.
* `EdgeMergeTree.restrict`: the induced `EdgeMergeTree` on a contraction-valid subset `K`.
* `EdgeMergeTree.delCost`: total persistence of edges not covered by canonical paths of `K`.

## Main results

* `EdgeMergeTree.canonicalPathSet_disjoint`: canonical paths of distinct vertices in
  `K \ {root}` are pairwise disjoint.
* `EdgeMergeTree.delCost_nonneg`: `delCost T K ≥ 0`, with equality iff `K = V(T)`.
* `EdgeMergeTree.contract_validSubset_iff` and `EdgeMergeTree.contract_inducedWeight_cases`:
  exact behavior of `ValidSubset`, `restrictRooted`, `inducedWeight`, and `delCost` under a
  single edge contraction when `K` survives in the contracted tree.
-/

public section

namespace Papers.arxiv_2308_08484

namespace RootedTree

variable {V : Type*} [DecidableEq V]

/-! ### Nearest strict ancestor in a subset `K` and induced rooted tree -/

/-- Strict ancestors of `v` in `T` that belong to `K`. -/
def strictAncestorsIn (T : RootedTree V) (K : Finset V) (v : V) : Finset V :=
  K.filter fun u ↦ T.IsStrictAncestor u v

/-- Membership characterization for `strictAncestorsIn`. -/
@[simp]
theorem mem_strictAncestorsIn {T : RootedTree V} {K : Finset V} {v u : V} :
    u ∈ T.strictAncestorsIn K v ↔ u ∈ K ∧ T.IsStrictAncestor u v := by
  simp [strictAncestorsIn]

/-- Whenever `root ∈ K` and `v ∈ T.verts`, `v ≠ T.root`, `strictAncestorsIn T K v` is nonempty
(it contains `T.root`). -/
theorem strictAncestorsIn_nonempty (T : RootedTree V) {K : Finset V}
    (hr : T.root ∈ K) {v : V} (hv : v ∈ T.verts) (hne : v ≠ T.root) :
    (T.strictAncestorsIn K v).Nonempty :=
  ⟨T.root, mem_strictAncestorsIn.mpr ⟨hr, T.root_isAncestor hv, hne.symm⟩⟩

/-- Two distinct strict ancestors of `v` have distinct depths. -/
theorem depth_ne_of_strictAncestors {T : RootedTree V} {u₁ u₂ v : V}
    (h₁ : T.IsAncestor u₁ v) (h₂ : T.IsAncestor u₂ v) (hne : u₁ ≠ u₂) :
    T.depth u₁ ≠ T.depth u₂ := by
  intro heq
  rcases T.isAncestor_total_of_descendant h₁ h₂ with h12 | h21
  · have hlt := RootedTree.IsStrictAncestor.depth_lt ⟨h12, hne⟩; omega
  · have hlt := RootedTree.IsStrictAncestor.depth_lt ⟨h21, hne.symm⟩; omega

/-- The nearest strict ancestor of `v` in `K` (maximizing depth among strict ancestors in `K`),
defaulting to `T.root` if `v = T.root` or `strictAncestorsIn` is empty. -/
noncomputable def parentIn (T : RootedTree V) (K : Finset V) (v : V) : V :=
  if h : (T.strictAncestorsIn K v).Nonempty then
    (Finset.exists_max_image (T.strictAncestorsIn K v) T.depth h).choose
  else
    T.root

/-- `parentIn` fixes `T.root`. -/
@[simp]
theorem parentIn_root (T : RootedTree V) (K : Finset V) : T.parentIn K T.root = T.root := by
  unfold parentIn
  have hemp : ¬ (T.strictAncestorsIn K T.root).Nonempty := by
    rintro ⟨u, hu⟩
    rw [mem_strictAncestorsIn] at hu
    have hlt := hu.2.depth_lt
    rw [T.depth_root] at hlt
    omega
  simp [hemp]

/-- Characterization of `parentIn`: for `v ∈ T.verts`, `v ≠ root`, `root ∈ K`, `parentIn T K v`
belongs to `K`, is a strict ancestor of `v`, and has maximum depth among all strict ancestors of
`v` in `K`. -/
theorem parentIn_spec (T : RootedTree V) {K : Finset V} (hr : T.root ∈ K)
    {v : V} (hv : v ∈ T.verts) (hne : v ≠ T.root) :
    T.parentIn K v ∈ K ∧ T.IsStrictAncestor (T.parentIn K v) v ∧
      ∀ u ∈ K, T.IsStrictAncestor u v → T.IsAncestor u (T.parentIn K v) := by
  have hneS := T.strictAncestorsIn_nonempty hr hv hne
  unfold parentIn
  simp only [hneS, ↓reduceDIte]
  have hspec := (Finset.exists_max_image (T.strictAncestorsIn K v) T.depth hneS).choose_spec
  set p := (Finset.exists_max_image (T.strictAncestorsIn K v) T.depth hneS).choose
  have hp_mem : p ∈ K ∧ T.IsStrictAncestor p v := mem_strictAncestorsIn.mp hspec.1
  refine ⟨hp_mem.1, hp_mem.2, fun u hu huv ↦ ?_⟩
  have hle : T.depth u ≤ T.depth p := hspec.2 u (mem_strictAncestorsIn.mpr ⟨hu, huv⟩)
  rcases T.isAncestor_total_of_descendant huv.1 hp_mem.2.1 with hup | hpu
  · exact hup
  · by_cases heq : p = u
    · subst heq; exact T.isAncestor_refl (RootedTree.isAncestor_iff.mp hp_mem.2.1).1
    · have hlt := RootedTree.IsStrictAncestor.depth_lt ⟨hpu, heq⟩
      omega

/-- Uniqueness of `parentIn`: any `p ∈ K` that is a strict ancestor of `v` and has every strict
ancestor of `v` in `K` as an ancestor of `p` equals `parentIn T K v`. -/
theorem parentIn_eq_of_spec (T : RootedTree V) {K : Finset V} (hr : T.root ∈ K)
    {v p : V} (hv : v ∈ T.verts) (hne : v ≠ T.root)
    (hpK : p ∈ K) (hpv : T.IsStrictAncestor p v)
    (hmax : ∀ u ∈ K, T.IsStrictAncestor u v → T.IsAncestor u p) :
    T.parentIn K v = p := by
  have hsp := T.parentIn_spec hr hv hne
  exact (hmax _ hsp.1 hsp.2.1).antisymm (hsp.2.2 p hpK hpv)

/-- The rooted tree induced on a subset `K ⊆ T.verts` with `T.root ∈ K` by `parentIn`. -/
noncomputable def restrictRooted (T : RootedTree V) (K : Finset V) (hsub : K ⊆ T.verts)
    (hr : T.root ∈ K) : RootedTree V where
  verts := K
  root := T.root
  root_mem := hr
  parent := T.parentIn K
  parent_root := T.parentIn_root K
  parent_mem := fun v hv ↦ by
    by_cases hvr : v = T.root
    · rw [hvr, T.parentIn_root]; exact hr
    · exact (T.parentIn_spec hr (hsub hv) hvr).1
  reaches_root := by
    suffices ∀ n : ℕ, ∀ v ∈ K, T.depth v ≤ n → ∃ k : ℕ, (T.parentIn K)^[k] v = T.root from
      fun v hv ↦ this (T.depth v) v hv le_rfl
    intro n
    induction n with
    | zero =>
      intro v hv hle
      exact ⟨0, (T.depth_eq_zero_iff (hsub hv)).mp (Nat.eq_zero_of_le_zero hle)⟩
    | succ n ih =>
      intro v hv hle
      by_cases hvr : v = T.root
      · exact ⟨0, hvr⟩
      · have hsp := T.parentIn_spec hr (hsub hv) hvr
        have hlt := hsp.2.1.depth_lt
        obtain ⟨k, hk⟩ := ih (T.parentIn K v) hsp.1 (by omega)
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- Vertex set of `restrictRooted` is `K`. -/
@[simp]
theorem restrictRooted_verts (T : RootedTree V) (K : Finset V) (hsub : K ⊆ T.verts)
    (hr : T.root ∈ K) : (T.restrictRooted K hsub hr).verts = K := by rfl

/-- Root of `restrictRooted` is `T.root`. -/
@[simp]
theorem restrictRooted_root (T : RootedTree V) (K : Finset V) (hsub : K ⊆ T.verts)
    (hr : T.root ∈ K) : (T.restrictRooted K hsub hr).root = T.root := by rfl

/-- Parent map of `restrictRooted` is `T.parentIn K`. -/
@[simp]
theorem restrictRooted_parent (T : RootedTree V) (K : Finset V) (hsub : K ⊆ T.verts)
    (hr : T.root ∈ K) : (T.restrictRooted K hsub hr).parent = T.parentIn K := by rfl

/-- The ancestor relation in `restrictRooted T K` is the exact restriction of `T.IsAncestor`
to `K`. -/
theorem restrictRooted_isAncestor_iff (T : RootedTree V) {K : Finset V} (hsub : K ⊆ T.verts)
    (hr : T.root ∈ K) {u v : V} (hu : u ∈ K) (hv : v ∈ K) :
    (T.restrictRooted K hsub hr).IsAncestor u v ↔ T.IsAncestor u v := by
  constructor
  · intro hanc
    rcases RootedTree.isAncestor_iff.mp hanc with ⟨_, _, k, hk⟩
    suffices ∀ m : ℕ, ∀ x ∈ K, T.IsAncestor ((T.parentIn K)^[m] x) x by
      rw [← hk]; exact this k v hv
    intro m
    induction m with
    | zero => intro x hx; exact T.isAncestor_refl (hsub hx)
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      by_cases hxr : x = T.root
      · subst hxr; rw [T.parentIn_root]
        exact ih T.root hr
      · have hsp := T.parentIn_spec hr (hsub hx) hxr
        exact (ih _ hsp.1).trans hsp.2.1.1
  · intro hanc
    suffices ∀ n : ℕ, ∀ x ∈ K, T.depth x ≤ n → T.IsAncestor u x →
        (T.restrictRooted K hsub hr).IsAncestor u x from
      this (T.depth v) v hv le_rfl hanc
    intro n
    induction n with
    | zero =>
      intro x hx hle hux
      have hxr : x = T.root := (T.depth_eq_zero_iff (hsub hx)).mp (Nat.eq_zero_of_le_zero hle)
      subst hxr
      have hur : u = T.root := (T.depth_eq_zero_iff (hsub hu)).mp
        (Nat.eq_zero_of_le_zero (by simpa [T.depth_root] using hux.depth_le))
      subst hur
      exact (T.restrictRooted K hsub hr).isAncestor_refl hr
    | succ n ih =>
      intro x hx hle hux
      by_cases heq : u = x
      · subst heq; exact (T.restrictRooted K hsub hr).isAncestor_refl hx
      · have hxr : x ≠ T.root := by
          rintro rfl
          have := RootedTree.IsStrictAncestor.depth_lt ⟨hux, heq⟩
          rw [T.depth_root] at this; omega
        have hsp := T.parentIn_spec hr (hsub hx) hxr
        have hup : T.IsAncestor u (T.parentIn K x) := hsp.2.2 u hu ⟨hux, heq⟩
        have hlt := hsp.2.1.depth_lt
        have h1 := ih (T.parentIn K x) hsp.1 (by omega) hup
        exact h1.trans ((T.restrictRooted K hsub hr).parent_isAncestor hx)

/-- `restrictRooted` depends only on the ancestor order on `K`: if two rooted trees have the
same root and agree on `IsAncestor` on `K`, then their `restrictRooted` trees are equal
(in particular, have identical `parent`, `children`, `deg`, and `IsLeaf` on `K`). -/
theorem parentIn_eq_of_isAncestor_iff {T₁ T₂ : RootedTree V} {K : Finset V}
    (hsub₁ : K ⊆ T₁.verts) (hsub₂ : K ⊆ T₂.verts) (hroot : T₁.root = T₂.root)
    (hr₁ : T₁.root ∈ K)
    (hanc : ∀ u ∈ K, ∀ v ∈ K, T₁.IsAncestor u v ↔ T₂.IsAncestor u v)
    {v : V} (hv : v ∈ K) :
    T₁.parentIn K v = T₂.parentIn K v := by
  have hr₂ : T₂.root ∈ K := hroot ▸ hr₁
  by_cases hvr : v = T₁.root
  · rw [hvr, T₁.parentIn_root, hroot, T₂.parentIn_root]
  · have hvr₂ : v ≠ T₂.root := hroot ▸ hvr
    have hsp₁ := T₁.parentIn_spec hr₁ (hsub₁ hv) hvr
    have hsp₂ := T₂.parentIn_spec hr₂ (hsub₂ hv) hvr₂
    have hp₁_anc₂ : T₂.IsStrictAncestor (T₁.parentIn K v) v :=
      ⟨(hanc _ hsp₁.1 v hv).mp hsp₁.2.1.1, hsp₁.2.1.2⟩
    have hmax₂ : ∀ u ∈ K, T₂.IsStrictAncestor u v → T₂.IsAncestor u (T₁.parentIn K v) :=
      fun u hu huv ↦ (hanc u hu _ hsp₁.1).mp
        (hsp₁.2.2 u hu ⟨(hanc u hu v hv).mpr huv.1, huv.2⟩)
    exact (T₂.parentIn_eq_of_spec hr₂ (hsub₂ hv) hvr₂ hsp₁.1 hp₁_anc₂ hmax₂).symm

/-! ### Active branches, pruning, and canonical paths (`main.tex:535-565`) -/

/-- The set of children of `u` whose subtrees intersect `K` (corresponding to `1 - d̂_{c_i}`
in `main.tex:549`). -/
def activeChildren (T : RootedTree V) (K : Finset V) (u : V) : Finset V :=
  (T.children u).filter fun c ↦ (T.descendants c ∩ K).Nonempty

/-- Membership characterization for `activeChildren`. -/
@[simp]
theorem mem_activeChildren {T : RootedTree V} {K : Finset V} {u c : V} :
    c ∈ T.activeChildren K u ↔ c ∈ T.children u ∧ (T.descendants c ∩ K).Nonempty := by
  simp [activeChildren]

/-- `activeChildren` is a subset of `children`. -/
theorem activeChildren_subset (T : RootedTree V) (K : Finset V) (u : V) :
    T.activeChildren K u ⊆ T.children u :=
  Finset.filter_subset _ (T.children u)

/-- The number of child subtrees of `u` containing at least one vertex of `K`. -/
def activeBranchCount (T : RootedTree V) (K : Finset V) (u : V) : ℕ :=
  (T.activeChildren K u).card

/-- `activeBranchCount` is the cardinality of `activeChildren`. -/
theorem activeBranchCount_eq_card (T : RootedTree V) (K : Finset V) (u : V) :
    T.activeBranchCount K u = (T.activeChildren K u).card := by rfl

/-- A vertex `u` is **pruned** with respect to `K` iff `u ∈ V(T) \ K` and exactly one child
subtree of `u` contains a vertex of `K` (cf. `main.tex:548-549`). -/
@[expose] def IsPruned (T : RootedTree V) (K : Finset V) (u : V) : Prop :=
  u ∈ T.verts ∧ u ∉ K ∧ T.activeBranchCount K u = 1

/-- Characterization of `IsPruned`. -/
theorem isPruned_iff (T : RootedTree V) {K : Finset V} {u : V} :
    T.IsPruned K u ↔ u ∈ T.verts ∧ u ∉ K ∧ T.activeBranchCount K u = 1 :=
  Iff.refl (u ∈ T.verts ∧ u ∉ K ∧ T.activeBranchCount K u = 1)

instance instDecidableIsPruned (T : RootedTree V) (K : Finset V) (u : V) :
    Decidable (T.IsPruned K u) := by
  unfold IsPruned; infer_instance

/-- Every strict ancestor `u` of `v ∈ K` has a unique child `c` that is an ancestor of `v`
(and hence `c ∈ T.activeChildren K u`). -/
theorem exists_unique_child_isAncestor (T : RootedTree V) {u v : V}
    (huv : T.IsStrictAncestor u v) :
    ∃ c ∈ T.children u, T.IsAncestor c v ∧ ∀ c' ∈ T.children u, T.IsAncestor c' v → c' = c := by
  have hlt := huv.depth_lt
  have hv := (RootedTree.isAncestor_iff.mp huv.1).2.1
  let d := T.depth v - T.depth u - 1
  let c := T.parent^[d] v
  have hd_le : d ≤ T.depth v := by omega
  have hcT : c ∈ T.verts := T.iterate_parent_mem hv d
  have hc_dep : T.depth c = T.depth u + 1 := by
    have h1 : T.depth c + d = T.depth v := T.depth_iterate_parent hv hd_le
    omega
  have hc_ne_r : c ≠ T.root := by
    intro hr; rw [hr, T.depth_root] at hc_dep; omega
  have hc_par : T.parent c = u := by
    have hstep : T.parent^[T.depth v - T.depth u] v = u := by
      rcases RootedTree.isAncestor_iff.mp huv.1 with ⟨_, _, k, hk⟩
      by_cases hkle : k ≤ T.depth v
      · have hdk := T.depth_iterate_parent hv hkle
        rw [hk] at hdk
        have : T.depth v - T.depth u = k := by omega
        rw [this, hk]
      · have hr : u = T.root := by
          rw [← hk]; exact T.iterate_parent_eq_root_of_le (T.iterate_parent_depth hv) (by omega)
        rw [hr, T.depth_root, Nat.sub_zero, T.iterate_parent_depth hv]
    have hsucc : d.succ = T.depth v - T.depth u := by omega
    change T.parent (T.parent^[d] v) = u
    rw [← Function.iterate_succ_apply' T.parent, hsucc, hstep]
  have hc_ch : c ∈ T.children u := RootedTree.mem_children.mpr ⟨hcT, hc_ne_r, hc_par⟩
  have hc_anc : T.IsAncestor c v := RootedTree.isAncestor_iff.mpr ⟨hcT, hv, d, rfl⟩
  refine ⟨c, hc_ch, hc_anc, fun c' hc' hanc' ↦ ?_⟩
  have hc'm := RootedTree.mem_children.mp hc'
  have hc'_dep : T.depth c' = T.depth u + 1 := by
    rw [T.depth_eq_succ_parent hc'm.1 hc'm.2.1, hc'm.2.2]
  by_contra hne
  exact T.depth_ne_of_strictAncestors hanc' hc_anc hne (by omega)

/-- A leaf has no strict descendants. -/
theorem not_isStrictAncestor_of_isLeaf {T : RootedTree V} {c v : V}
    (hc : T.IsLeaf c) (hcv : T.IsStrictAncestor c v) : False := by
  obtain ⟨ch, hch, _, _⟩ := T.exists_unique_child_isAncestor hcv
  have h0 : (T.children c).card = 0 := by rw [← RootedTree.deg_eq_card_children]; exact hc.2.2
  rw [Finset.card_eq_zero] at h0
  rw [h0] at hch
  exact Finset.notMem_empty ch hch

/-- Membership in the canonical upward edge set `P_K(v)` for `v ∈ K \ {root}`: `w`'s parent edge
lies on `P_K(v)` iff `w` is an ancestor of `v` and every vertex `x` with `w ≤ x < v` is pruned. -/
@[expose] def InCanonicalPath (T : RootedTree V) (K : Finset V) (v w : V) : Prop :=
  T.IsAncestor w v ∧
    ∀ x ∈ T.verts, T.IsAncestor w x → T.IsStrictAncestor x v → T.IsPruned K x

instance instDecidableInCanonicalPath (T : RootedTree V) (K : Finset V) (v w : V) :
    Decidable (T.InCanonicalPath K v w) := by
  unfold InCanonicalPath; infer_instance

/-- The finite set of non-root vertices whose parent edges form the canonical path `P_K(v)`
from the imaginary parent of `v` down to `v`. -/
def canonicalPathSet (T : RootedTree V) (K : Finset V) (v : V) : Finset V :=
  (T.verts.erase T.root).filter fun w ↦ T.InCanonicalPath K v w

/-- Membership characterization for `canonicalPathSet`. -/
@[simp]
theorem mem_canonicalPathSet {T : RootedTree V} {K : Finset V} {v w : V} :
    w ∈ T.canonicalPathSet K v ↔ w ∈ T.verts ∧ w ≠ T.root ∧ T.InCanonicalPath K v w := by
  simp only [canonicalPathSet, Finset.mem_filter, Finset.mem_erase]
  tauto

/-- Every `v ∈ K \ {root}` belongs to its own `canonicalPathSet`. -/
theorem self_mem_canonicalPathSet (T : RootedTree V) {K : Finset V} {v : V}
    (hv : v ∈ T.verts) (hne : v ≠ T.root) :
    v ∈ T.canonicalPathSet K v := by
  rw [mem_canonicalPathSet]
  refine ⟨hv, hne, T.isAncestor_refl hv, fun x _ hvx hxv ↦ ?_⟩
  have h1 := hvx.depth_le
  have h2 := hxv.depth_lt
  omega

/-- Any non-`v` vertex in `canonicalPathSet T K v` is pruned (hence `∉ K`). -/
theorem isPruned_of_mem_canonicalPathSet_ne {T : RootedTree V} {K : Finset V} {v w : V}
    (hw : w ∈ T.canonicalPathSet K v) (hne : w ≠ v) : T.IsPruned K w := by
  rw [mem_canonicalPathSet] at hw
  exact hw.2.2.2 w hw.1 (T.isAncestor_refl hw.1) ⟨hw.2.2.1, hne⟩

/-- The set of all non-root edges covered by some canonical path of `K`. -/
def coveredEdges (T : RootedTree V) (K : Finset V) : Finset V :=
  (K.erase T.root).biUnion fun v ↦ T.canonicalPathSet K v

/-- Membership characterization for `coveredEdges`. -/
theorem mem_coveredEdges {T : RootedTree V} {K : Finset V} {w : V} :
    w ∈ T.coveredEdges K ↔ ∃ v ∈ K.erase T.root, w ∈ T.canonicalPathSet K v := by
  unfold coveredEdges; exact Finset.mem_biUnion

/-- `coveredEdges T K` is a subset of `T.verts.erase T.root`. -/
theorem coveredEdges_subset (T : RootedTree V) (K : Finset V) :
    T.coveredEdges K ⊆ T.verts.erase T.root := by
  intro w hw
  rw [coveredEdges, Finset.mem_biUnion] at hw
  obtain ⟨v, _, hvw⟩ := hw
  have hm := mem_canonicalPathSet.mp hvw
  exact Finset.mem_erase.mpr ⟨hm.2.1, hm.1⟩

/-- **Disjointness of canonical paths**: for distinct `v₁, v₂ ∈ K \ {root}`, their canonical
path edge sets `canonicalPathSet T K v₁` and `canonicalPathSet T K v₂` are disjoint. -/
theorem canonicalPathSet_disjoint (T : RootedTree V) {K : Finset V} {v₁ v₂ : V}
    (hv₁ : v₁ ∈ K) (hv₂ : v₂ ∈ K) (hne : v₁ ≠ v₂) :
    Disjoint (T.canonicalPathSet K v₁) (T.canonicalPathSet K v₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  suffices ∀ n : ℕ, ∀ u, T.depth v₁ - T.depth u ≤ n →
      u ∈ T.canonicalPathSet K v₁ → u ∈ T.canonicalPathSet K v₂ → False from
    this (T.depth v₁ - T.depth w) w le_rfl hw₁ hw₂
  intro n
  induction n with
  | zero =>
    intro u hle hu₁ hu₂
    have hanc₁ := (mem_canonicalPathSet.mp hu₁).2.2.1
    have hdle := hanc₁.depth_le
    have hdeq : T.depth u = T.depth v₁ := by omega
    have huv₁ : u = v₁ := by
      by_contra h
      have := RootedTree.IsStrictAncestor.depth_lt ⟨hanc₁, h⟩; omega
    subst huv₁
    have hpr : T.IsPruned K u := isPruned_of_mem_canonicalPathSet_ne hu₂ hne
    exact hpr.2.1 hv₁
  | succ n ih =>
    intro u hle hu₁ hu₂
    by_cases heq₁ : u = v₁
    · subst heq₁
      exact (isPruned_of_mem_canonicalPathSet_ne hu₂ hne).2.1 hv₁
    · by_cases heq₂ : u = v₂
      · subst heq₂
        exact (isPruned_of_mem_canonicalPathSet_ne hu₁ hne.symm).2.1 hv₂
      · have hpr : T.IsPruned K u := isPruned_of_mem_canonicalPathSet_ne hu₁ heq₁
        have hm₁ := mem_canonicalPathSet.mp hu₁
        have hm₂ := mem_canonicalPathSet.mp hu₂
        obtain ⟨c₁, hc₁_ch, hc₁_anc, _⟩ :=
          T.exists_unique_child_isAncestor ⟨hm₁.2.2.1, heq₁⟩
        obtain ⟨c₂, hc₂_ch, hc₂_anc, _⟩ :=
          T.exists_unique_child_isAncestor ⟨hm₂.2.2.1, heq₂⟩
        have hc₁_act : c₁ ∈ T.activeChildren K u :=
          mem_activeChildren.mpr
            ⟨hc₁_ch, v₁, Finset.mem_inter.mpr ⟨mem_descendants.mpr hc₁_anc, hv₁⟩⟩
        have hc₂_act : c₂ ∈ T.activeChildren K u :=
          mem_activeChildren.mpr
            ⟨hc₂_ch, v₂, Finset.mem_inter.mpr ⟨mem_descendants.mpr hc₂_anc, hv₂⟩⟩
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hpr.2.2
        rw [hc_eq, Finset.mem_singleton] at hc₁_act hc₂_act
        have hc12 : c₁ = c₂ := hc₁_act.trans hc₂_act.symm
        subst hc12
        have hc₁m := RootedTree.mem_children.mp hc₁_ch
        have hdep : T.depth c₁ = T.depth u + 1 := by
          rw [T.depth_eq_succ_parent hc₁m.1 hc₁m.2.1, hc₁m.2.2]
        have hu_anc_c₁ : T.IsAncestor u c₁ := by
          rw [← hc₁m.2.2]; exact T.parent_isAncestor hc₁m.1
        have hc₁_in₁ : c₁ ∈ T.canonicalPathSet K v₁ := by
          rw [mem_canonicalPathSet]
          refine ⟨hc₁m.1, hc₁m.2.1, hc₁_anc, fun x hx hcx hxv ↦
            hm₁.2.2.2 x hx (hu_anc_c₁.trans hcx) hxv⟩
        have hc₁_in₂ : c₁ ∈ T.canonicalPathSet K v₂ := by
          rw [mem_canonicalPathSet]
          refine ⟨hc₁m.1, hc₁m.2.1, hc₂_anc, fun x hx hcx hxv ↦
            hm₂.2.2.2 x hx (hu_anc_c₁.trans hcx) hxv⟩
        have hlt := RootedTree.IsStrictAncestor.depth_lt ⟨hm₁.2.2.1, heq₁⟩
        exact ih c₁ (by omega) hc₁_in₁ hc₁_in₂

/-- A non-root vertex `w ∉ K` that is NOT pruned never belongs to `coveredEdges T K`. -/
theorem notMem_coveredEdges_of_not_pruned (T : RootedTree V) {K : Finset V} {w : V}
    (hwK : w ∉ K) (hnpr : ¬ T.IsPruned K w) : w ∉ T.coveredEdges K := by
  intro hmem
  rw [coveredEdges, Finset.mem_biUnion] at hmem
  obtain ⟨v, hv, hvw⟩ := hmem
  have hvK : v ∈ K := (Finset.mem_erase.mp hv).2
  have hne : w ≠ v := fun heq ↦ hwK (heq ▸ hvK)
  exact hnpr (isPruned_of_mem_canonicalPathSet_ne hvw hne)

end RootedTree

namespace EdgeMergeTree

open RootedTree

variable {V : Type*} [DecidableEq V]

/-- The canonical induced edge weight `ℓ_{T|_K}(v) = ∑_{w ∈ P_K(v)} ℓ_T(w)` for `v ∈ K \ {root}`. -/
def inducedWeight (T : EdgeMergeTree V) (K : Finset V) (v : V) : ℝ :=
  ∑ w ∈ T.canonicalPathSet K v, T.weight w

/-- Every `v ∈ K \ {root}` has strictly positive `inducedWeight` (`≥ T.weight v > 0`). -/
theorem weight_le_inducedWeight (T : EdgeMergeTree V) {K : Finset V} {v : V}
    (hv : v ∈ T.verts) (hne : v ≠ T.root) :
    T.weight v ≤ T.inducedWeight K v := by
  unfold inducedWeight
  refine Finset.single_le_sum (fun w hw ↦ ?_) (T.self_mem_canonicalPathSet hv hne)
  have hm := RootedTree.mem_canonicalPathSet.mp hw
  exact le_of_lt (T.weight_pos w hm.1 hm.2.1)

/-- Strict positivity of `inducedWeight` for non-root vertices. -/
theorem inducedWeight_pos (T : EdgeMergeTree V) {K : Finset V} {v : V}
    (hv : v ∈ T.verts) (hne : v ≠ T.root) :
    0 < T.inducedWeight K v :=
  lt_of_lt_of_le (T.weight_pos v hv hne) (T.weight_le_inducedWeight hv hne)

/-- The sum of `inducedWeight` over `K \ {root}` equals the sum of `T.weight` over
`coveredEdges T K`. -/
theorem sum_inducedWeight_eq_sum_coveredEdges (T : EdgeMergeTree V) (K : Finset V) :
    ∑ v ∈ K.erase T.root, T.inducedWeight K v = ∑ w ∈ T.coveredEdges K, T.weight w := by
  unfold inducedWeight RootedTree.coveredEdges
  rw [Finset.sum_biUnion]
  intro v₁ hv₁ v₂ hv₂ hne
  exact T.canonicalPathSet_disjoint (Finset.mem_erase.mp hv₁).2 (Finset.mem_erase.mp hv₂).2 hne

/-- The canonical deletion cost `delCost T K = ‖T‖ - ∑_{v ∈ K \ {root}} inducedWeight T K v`. -/
def delCost (T : EdgeMergeTree V) (K : Finset V) : ℝ :=
  T.totalPersistence - ∑ v ∈ K.erase T.root, T.inducedWeight K v

/-- `delCost T K` equals the sum of edge weights outside `coveredEdges T K`. -/
theorem delCost_eq_sum_uncovered (T : EdgeMergeTree V) (K : Finset V) :
    T.delCost K = ∑ w ∈ (T.verts.erase T.root) \ T.coveredEdges K, T.weight w := by
  unfold delCost
  rw [totalPersistence_eq_sum, T.sum_inducedWeight_eq_sum_coveredEdges]
  have hsub := T.coveredEdges_subset K
  have hsum := Finset.sum_sdiff hsub (f := T.weight)
  linarith

/-- `delCost T K` is always nonnegative. -/
theorem delCost_nonneg (T : EdgeMergeTree V) (K : Finset V) : 0 ≤ T.delCost K := by
  rw [T.delCost_eq_sum_uncovered]
  apply Finset.sum_nonneg
  intro w hw
  have hm := Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1
  exact le_of_lt (T.weight_pos w hm.2 hm.1)

/-- `delCost T T.verts = 0`. -/
@[simp]
theorem delCost_verts (T : EdgeMergeTree V) : T.delCost T.verts = 0 := by
  rw [T.delCost_eq_sum_uncovered]
  have hsub : T.verts.erase T.root ⊆ T.coveredEdges T.verts := by
    intro w hw
    rw [RootedTree.coveredEdges, Finset.mem_biUnion]
    have hm := Finset.mem_erase.mp hw
    exact ⟨w, hw, T.self_mem_canonicalPathSet hm.2 hm.1⟩
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.sum_empty]

/-- For `K = T.verts`, `inducedWeight T T.verts v = T.weight v`. -/
@[simp]
theorem inducedWeight_verts (T : EdgeMergeTree V) {v : V} (hv : v ∈ T.verts)
    (hne : v ≠ T.root) : T.inducedWeight T.verts v = T.weight v := by
  unfold inducedWeight
  have hset : T.canonicalPathSet T.verts v = {v} := by
    ext w
    simp only [RootedTree.mem_canonicalPathSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hwT, _, hanc, hpr⟩
      by_contra hne'
      exact (hpr w hwT (T.isAncestor_refl hwT) ⟨hanc, hne'⟩).2.1 hwT
    · rintro rfl
      exact (RootedTree.mem_canonicalPathSet.mp (T.self_mem_canonicalPathSet hv hne))
  rw [hset, Finset.sum_singleton]

/-- If `K ⊆ T.verts` contains `T.root` and `delCost T K = 0`, then `K = T.verts`. -/
theorem eq_verts_of_delCost_eq_zero (T : EdgeMergeTree V) {K : Finset V}
    (hsub : K ⊆ T.verts) (hr : T.root ∈ K) (h0 : T.delCost K = 0) : K = T.verts := by
  rw [T.delCost_eq_sum_uncovered] at h0
  have hemp : (T.verts.erase T.root) \ T.coveredEdges K = ∅ := by
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos : 0 < T.weight w := by
      have hm := Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1
      exact T.weight_pos w hm.2 hm.1
    have hle : T.weight w ≤ ∑ x ∈ (T.verts.erase T.root) \ T.coveredEdges K, T.weight x := by
      refine Finset.single_le_sum (fun x hx ↦ ?_) hw
      have hm := Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1
      exact le_of_lt (T.weight_pos x hm.2 hm.1)
    linarith
  have hall : T.verts.erase T.root ⊆ T.coveredEdges K := Finset.sdiff_eq_empty_iff_subset.mp hemp
  apply Finset.Subset.antisymm hsub
  intro w hw
  by_contra hwK
  have hwr : w ≠ T.root := fun h ↦ hwK (h ▸ hr)
  -- Take a maximal-depth vertex in `T.verts \ K`; it has no inactive children outside `K`,
  -- contradicting `w ∈ coveredEdges K`.
  have hneS : (T.verts \ K).Nonempty := ⟨w, Finset.mem_sdiff.mpr ⟨hw, hwK⟩⟩
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image (T.verts \ K) T.depth hneS
  have huT : u ∈ T.verts := (Finset.mem_sdiff.mp hu_mem).1
  have huK : u ∉ K := (Finset.mem_sdiff.mp hu_mem).2
  have hur : u ≠ T.root := fun h ↦ huK (h ▸ hr)
  have hu_cov : u ∈ T.coveredEdges K := hall (Finset.mem_erase.mpr ⟨hur, huT⟩)
  have hu_pr : T.IsPruned K u := by
    by_contra hnpr
    exact T.notMem_coveredEdges_of_not_pruned huK hnpr hu_cov
  -- Every child of `u` is in `K` (by maximality of `u`'s depth in `T.verts \ K`), so all
  -- children of `u` are active, giving `deg u = 1` and contradicting `inner_deg`.
  have hch_eq : T.activeChildren K u = T.children u := by
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro c hc
    have hcm := RootedTree.mem_children.mp hc
    have hcK : c ∈ K := by
      by_contra hcnot
      have hle := hu_max c (Finset.mem_sdiff.mpr ⟨hcm.1, hcnot⟩)
      have hdp := T.depth_eq_succ_parent hcm.1 hcm.2.1
      rw [hcm.2.2] at hdp
      omega
    exact mem_activeChildren.mpr
      ⟨hc, c, Finset.mem_inter.mpr ⟨mem_descendants.mpr (T.isAncestor_refl hcm.1), hcK⟩⟩
  have hdeg1 : T.deg u = 1 := by
    rw [RootedTree.deg_eq_card_children, ← hch_eq]
    exact hu_pr.2.2
  exact T.inner_deg u huT hur hdeg1

/-! ### Contraction-valid subsets and induced `EdgeMergeTree` -/

/-- A subset `K ⊆ V(T)` is **contraction-valid** if `root(T) ∈ K`, the induced rooted tree
`T|_K` satisfies the merge-tree degree conditions (`|K| = 1` or `deg_{T|_K}(root) = 1`, and
`deg_{T|_K}(v) ≠ 1` for `v ≠ root`), and every leaf of `T|_K` is a leaf of `T`. -/
structure ValidSubset (T : EdgeMergeTree V) (K : Finset V) : Prop where
  /-- `K` is a subset of `V(T)`. -/
  subset : K ⊆ T.verts
  /-- `root(T)` belongs to `K`. -/
  root_mem : T.root ∈ K
  /-- Root degree condition on `T|_K`. -/
  root_deg : K.card = 1 ∨ (T.restrictRooted K subset root_mem).deg T.root = 1
  /-- Inner degree condition on `T|_K`. -/
  inner_deg : ∀ v ∈ K, v ≠ T.root → (T.restrictRooted K subset root_mem).deg v ≠ 1
  /-- Every leaf of `T|_K` is already a leaf of `T`. -/
  leaf_preserving : ∀ v ∈ K, (T.restrictRooted K subset root_mem).IsLeaf v → T.IsLeaf v

/-- The full vertex set `T.verts` is always contraction-valid. -/
theorem validSubset_verts (T : EdgeMergeTree V) : T.ValidSubset T.verts := by
  have hpar : ∀ v ∈ T.verts, T.parentIn T.verts v = T.parent v := by
    intro v hv
    by_cases hvr : v = T.root
    · rw [hvr, T.parentIn_root, T.parent_root]
    · refine T.parentIn_eq_of_spec T.root_mem hv hvr (T.parent_mem v hv)
        (T.isStrictAncestor_iff_parent.mpr ⟨hv, hvr, T.isAncestor_refl (T.parent_mem v hv)⟩)
        (fun u _ huv ↦ (T.isStrictAncestor_iff_parent.mp huv).2.2)
  have hch : ∀ p ∈ T.verts,
      (T.restrictRooted T.verts Finset.Subset.rfl T.root_mem).children p = T.children p := by
    intro p _
    ext c
    simp only [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
      restrictRooted_parent]
    constructor
    · rintro ⟨hc, hcr, hpc⟩; exact ⟨hc, hcr, by rwa [hpar c hc] at hpc⟩
    · rintro ⟨hc, hcr, hpc⟩; exact ⟨hc, hcr, by rw [hpar c hc]; exact hpc⟩
  refine ⟨Finset.Subset.rfl, T.root_mem, ?_, ?_, ?_⟩
  · rcases T.root_deg with h1 | h1
    · exact Or.inl h1
    · right
      rw [RootedTree.deg_eq_card_children, hch T.root T.root_mem, ← RootedTree.deg_eq_card_children]
      exact h1
  · intro v hv hne
    rw [RootedTree.deg_eq_card_children, hch v hv, ← RootedTree.deg_eq_card_children]
    exact T.inner_deg v hv hne
  · intro v hv hleaf
    refine ⟨hv, hleaf.2.1, ?_⟩
    rw [RootedTree.deg_eq_card_children, ← hch v hv, ← RootedTree.deg_eq_card_children]
    exact hleaf.2.2

/-- The singleton `{T.root}` (corresponding to `⊥`) is always contraction-valid. -/
theorem validSubset_singleton_root (T : EdgeMergeTree V) : T.ValidSubset {T.root} :=
  ⟨Finset.singleton_subset_iff.mpr T.root_mem, Finset.mem_singleton_self T.root,
    Or.inl (Finset.card_singleton T.root),
    fun _ hv hne ↦ absurd (Finset.mem_singleton.mp hv) hne,
    fun _ hv hleaf ↦ absurd (Finset.mem_singleton.mp hv) hleaf.2.1⟩

/-- The induced `EdgeMergeTree` `T|_K` on a contraction-valid subset `K`. -/
noncomputable def restrict (T : EdgeMergeTree V) (K : Finset V) (hK : T.ValidSubset K) :
    EdgeMergeTree V where
  toRootedTree := T.restrictRooted K hK.subset hK.root_mem
  root_deg := hK.root_deg
  inner_deg := hK.inner_deg
  weight := T.inducedWeight K
  weight_pos := fun _ hc hne ↦ T.inducedWeight_pos (hK.subset hc) hne

/-- Vertex set of `T.restrict K hK` is `K`. -/
theorem restrict_verts (T : EdgeMergeTree V) (K : Finset V) (hK : T.ValidSubset K) :
    (T.restrict K hK).verts = K := by rfl

/-- Root of `T.restrict K hK` is `T.root`. -/
theorem restrict_root (T : EdgeMergeTree V) (K : Finset V) (hK : T.ValidSubset K) :
    (T.restrict K hK).root = T.root := by rfl

/-- Weight of `T.restrict K hK` is `T.inducedWeight K`. -/
@[simp]
theorem restrict_weight (T : EdgeMergeTree V) (K : Finset V) (hK : T.ValidSubset K) :
    (T.restrict K hK).weight = T.inducedWeight K := by rfl

/-- Total persistence of `T.restrict K hK` plus `delCost T K` equals `T.totalPersistence`. -/
theorem restrict_totalPersistence_add_delCost (T : EdgeMergeTree V) (K : Finset V)
    (hK : T.ValidSubset K) :
    (T.restrict K hK).totalPersistence + T.delCost K = T.totalPersistence := by
  rw [totalPersistence_eq_sum]
  change (∑ v ∈ K.erase T.root, T.inducedWeight K v) +
      (T.totalPersistence - ∑ v ∈ K.erase T.root, T.inducedWeight K v) = T.totalPersistence
  ring

/-- `T.restrict T.verts` is isomorphic to `T`. -/
noncomputable def restrictVertsIso (T : EdgeMergeTree V) :
    Iso (T.restrict T.verts T.validSubset_verts) T := by
  have hpar : ∀ v ∈ T.verts, T.parentIn T.verts v = T.parent v := by
    intro v hv
    by_cases hvr : v = T.root
    · rw [hvr, T.parentIn_root, T.parent_root]
    · exact T.parentIn_eq_of_spec T.root_mem hv hvr (T.parent_mem v hv)
        (T.isStrictAncestor_iff_parent.mpr ⟨hv, hvr, T.isAncestor_refl (T.parent_mem v hv)⟩)
        (fun u _ huv ↦ (T.isStrictAncestor_iff_parent.mp huv).2.2)
  exact
    { toFun := id
      invFun := id
      map_mem := fun _ hv ↦ hv
      inv_mem := fun _ hv ↦ hv
      left_inv := fun _ _ ↦ rfl
      right_inv := fun _ _ ↦ rfl
      map_root := rfl
      map_parent := fun v hv ↦ hpar v hv
      map_weight := fun v hv hne ↦ (T.inducedWeight_verts hv hne).symm }

/-! ### Behavior of `ValidSubset`, `inducedWeight`, and `delCost` under a single contraction -/

/-- If `K ⊆ (T.contract c hc).verts`, then `K` is contraction-valid in `T.contract c hc` iff it
is contraction-valid in `T`, and `restrictRooted` has identical parent maps on `K`. -/
theorem contract_validSubset_iff (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c)
    {K : Finset V} (hKsub : K ⊆ (T.contract c hc).verts) :
    (T.contract c hc).ValidSubset K ↔ T.ValidSubset K := by
  set T' := T.contract c hc
  have hroot : T'.root = T.root := T.contract_root c hc
  have hsubT : K ⊆ T.verts := hKsub.trans (T.contract_verts_subset c hc)
  have hanc : ∀ u ∈ K, ∀ v ∈ K, T'.IsAncestor u v ↔ T.IsAncestor u v :=
    fun u hu v hv ↦ T.contract_isAncestor_iff c hc (hKsub hu) (hKsub hv)
  have hpar_eq : ∀ (hr : T'.root ∈ K), ∀ v ∈ K, T'.parentIn K v = T.parentIn K v :=
    fun hr v hv ↦ parentIn_eq_of_isAncestor_iff hKsub hsubT hroot hr hanc hv
  have hch_eq : ∀ (hr : T'.root ∈ K) (p : V),
      (T'.restrictRooted K hKsub hr).children p =
        (T.restrictRooted K hsubT (hroot ▸ hr)).children p := by
    intro hr p
    ext x
    simp only [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
      restrictRooted_parent, hroot]
    constructor
    · rintro ⟨hxK, hxr, hpx⟩; exact ⟨hxK, hxr, by rwa [hpar_eq hr x hxK] at hpx⟩
    · rintro ⟨hxK, hxr, hpx⟩; exact ⟨hxK, hxr, by rw [hpar_eq hr x hxK]; exact hpx⟩
  constructor
  · intro h
    have hrT : T.root ∈ K := hroot ▸ h.root_mem
    refine ⟨hsubT, hrT, ?_, ?_, ?_⟩
    · rcases h.root_deg with h1 | h1
      · exact Or.inl h1
      · right
        rw [RootedTree.deg_eq_card_children, ← hch_eq h.root_mem, ← hroot,
          ← RootedTree.deg_eq_card_children]
        exact h1
    · intro v hv hne
      rw [RootedTree.deg_eq_card_children, ← hch_eq h.root_mem, ← RootedTree.deg_eq_card_children]
      exact h.inner_deg v hv (hroot.symm ▸ hne)
    · intro v hv hleaf
      have hleaf' : (T'.restrictRooted K hKsub h.root_mem).IsLeaf v := by
        refine ⟨hv, hroot.symm ▸ hleaf.2.1, ?_⟩
        rw [RootedTree.deg_eq_card_children, hch_eq h.root_mem, ← RootedTree.deg_eq_card_children]
        exact hleaf.2.2
      exact (T.contract_isLeaf_iff c hc (hKsub hv)).mp (h.leaf_preserving v hv hleaf')
  · intro h
    have hr' : T'.root ∈ K := hroot.symm ▸ h.root_mem
    refine ⟨hKsub, hr', ?_, ?_, ?_⟩
    · rcases h.root_deg with h1 | h1
      · exact Or.inl h1
      · right
        rw [RootedTree.deg_eq_card_children] at h1 ⊢
        rw [hch_eq hr']
        exact (congrArg (fun p ↦ ((T.restrictRooted K hsubT h.root_mem).children p).card)
          hroot).trans h1
    · intro v hv hne
      rw [RootedTree.deg_eq_card_children, hch_eq hr', ← RootedTree.deg_eq_card_children]
      exact h.inner_deg v hv (hroot ▸ hne)
    · intro v hv hleaf'
      have hleaf : (T.restrictRooted K hsubT h.root_mem).IsLeaf v := by
        refine ⟨hv, hroot ▸ hleaf'.2.1, ?_⟩
        rw [RootedTree.deg_eq_card_children, ← hch_eq hr', ← RootedTree.deg_eq_card_children]
        exact hleaf'.2.2
      exact (T.contract_isLeaf_iff c hc (hKsub hv)).mpr (h.leaf_preserving v hv hleaf)

/-- When `K ⊆ (T.contract c hc).verts`, the induced rooted tree on `K` is isomorphic (by `id`)
before and after contraction. -/
noncomputable def contractRestrictTreeIso (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c)
    {K : Finset V} (hKsub : K ⊆ (T.contract c hc).verts) (hK' : (T.contract c hc).ValidSubset K)
    (hK : T.ValidSubset K) :
    TreeIso ((T.contract c hc).restrict K hK').toRootedTree (T.restrict K hK).toRootedTree where
  toFun := id
  invFun := id
  map_mem := fun _ hv ↦ hv
  inv_mem := fun _ hv ↦ hv
  left_inv := fun _ _ ↦ rfl
  right_inv := fun _ _ ↦ rfl
  map_root := T.contract_root c hc
  map_parent := fun _ hv ↦
    parentIn_eq_of_isAncestor_iff hKsub hK.subset (T.contract_root c hc) hK'.root_mem
      (fun _ hu _ hw ↦ T.contract_isAncestor_iff c hc (hKsub hu) (hKsub hw)) hv

/-- The forward map of `contractRestrictTreeIso` is `id`. -/
@[simp]
theorem contract_restrictTreeIso_toFun (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c)
    {K : Finset V} (hKsub : K ⊆ (T.contract c hc).verts) (hK' : (T.contract c hc).ValidSubset K)
    (hK : T.ValidSubset K) (v : V) :
    (T.contractRestrictTreeIso c hc hKsub hK' hK).toFun v = v := by rfl

/-- Helper: under a contraction `T' = T.contract c hc` with `K ⊆ T'.verts`, `activeBranchCount`
is preserved on all surviving vertices except possibly `p = T.parent c` during an inner
contraction. -/
private theorem contract_isPruned_of_ne_parent (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c)
    {K : Finset V} (hKsub : K ⊆ (T.contract c hc).verts)
    {u : V} (hu : u ∈ (T.contract c hc).verts)
    (hne : T.IsPrunedByContract c → True)
    (hne_p : ¬ T.IsPrunedByContract c → u ≠ T.parent c) :
    (T.contract c hc).IsPruned K u ↔ T.IsPruned K u := by
  set T' := T.contract c hc
  have huT : u ∈ T.verts := T.contract_verts_subset c hc hu
  have hdesc_eq : ∀ x ∈ T'.verts, T'.descendants x ∩ K = T.descendants x ∩ K := by
    intro x hx
    ext y
    simp only [Finset.mem_inter, RootedTree.mem_descendants]
    exact and_congr_left fun hyK ↦ T.contract_isAncestor_iff c hc hx (hKsub hyK)
  have hact_card : T'.activeBranchCount K u = T.activeBranchCount K u := by
    unfold RootedTree.activeBranchCount
    by_cases hpr : T.IsPrunedByContract c
    · -- In pruned case, `c` is a leaf and `p = T.parent c ∉ K` has unique other child `c'`.
      have hp_not_K : T.parent c ∉ K := by
        intro hpK
        have hp_in := hKsub hpK
        rw [contract_verts] at hp_in
        simp only [hpr, ↓reduceIte] at hp_in
        exact Finset.notMem_erase _ _ hp_in
      have hc_not_K : c ∉ K := fun hcK ↦ T.notMem_contract_verts c hc (hKsub hcK)
      have hc_inact : ¬ (T.descendants c ∩ K).Nonempty := by
        rintro ⟨y, hy⟩
        rw [Finset.mem_inter, RootedTree.mem_descendants] at hy
        by_cases hyc : y = c
        · exact hc_not_K (hyc ▸ hy.2)
        · exact not_isStrictAncestor_of_isLeaf hpr.1 ⟨hy.1, fun h ↦ hyc h.symm⟩
      by_cases hupp : u = T.parent (T.parent c)
      · -- `u = p'`: `p` is replaced by `c'`, and `desc p ∩ K = desc c' ∩ K`.
        have hp_mem : T.parent c ∈ T.verts := T.parent_mem c hc.1
        have hch2 : (T.children (T.parent c)).card = 2 := by
          rw [← RootedTree.deg_eq_card_children]; exact hpr.2.2
        have hc_ch : c ∈ T.children (T.parent c) :=
          RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, rfl⟩
        have her : ((T.children (T.parent c)).erase c).card = 1 := by
          rw [Finset.card_erase_of_mem hc_ch, hch2]
        obtain ⟨c', hc'_eq⟩ := Finset.card_eq_one.mp her
        have hc'_mem_er : c' ∈ (T.children (T.parent c)).erase c := by
          rw [hc'_eq]; exact Finset.mem_singleton_self c'
        have hc'_ne : c' ≠ c := (Finset.mem_erase.mp hc'_mem_er).1
        have hc'_ch : c' ∈ T.children (T.parent c) := (Finset.mem_erase.mp hc'_mem_er).2
        have hc'm := RootedTree.mem_children.mp hc'_ch
        have hc'_ne_p : c' ≠ T.parent c := by
          intro heq; rw [heq] at hc'm; exact T.parent_ne_self hp_mem hpr.2.1 hc'm.2.2
        have hc'_in' : c' ∈ T'.verts := by
          rw [contract_verts]; simp only [hpr, ↓reduceIte, Finset.mem_erase]
          exact ⟨hc'_ne_p, hc'_ne, hc'm.1⟩
        have hdesc_pc' : T.descendants (T.parent c) ∩ K = T.descendants c' ∩ K := by
          ext y
          simp only [Finset.mem_inter, RootedTree.mem_descendants]
          refine and_congr_left fun hyK ↦ ⟨fun hpy ↦ ?_, fun hc'y ↦ ?_⟩
          · have hne_py : T.parent c ≠ y := fun h ↦ hp_not_K (h ▸ hyK)
            obtain ⟨ch, hch, hchy, _⟩ := T.exists_unique_child_isAncestor ⟨hpy, hne_py⟩
            have hch_ne_c : ch ≠ c := by
              rintro rfl
              exact hc_inact ⟨y, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hchy, hyK⟩⟩
            have hch_er : ch ∈ (T.children (T.parent c)).erase c :=
              Finset.mem_erase.mpr ⟨hch_ne_c, hch⟩
            rw [hc'_eq, Finset.mem_singleton] at hch_er
            rwa [← hch_er]
          · have hpc' : T.IsAncestor (T.parent c) c' := by
              rw [← hc'm.2.2]; exact T.parent_isAncestor hc'm.1
            exact hpc'.trans hc'y
        have hch_u : T'.children u = insert c' ((T.children u).erase (T.parent c)) := by
          ext x
          simp only [T', RootedTree.mem_children, contract_verts, contract_root, contract_parent,
            hpr, ↓reduceIte, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hxp, hxc, hxT⟩, hxr, hpar⟩
            by_cases htx : T.parent x = T.parent c
            · left
              have hxch : x ∈ (T.children (T.parent c)).erase c :=
                Finset.mem_erase.mpr ⟨hxc, RootedTree.mem_children.mpr ⟨hxT, hxr, htx⟩⟩
              rw [hc'_eq, Finset.mem_singleton] at hxch
              exact hxch
            · right
              simp only [htx, ↓reduceIte] at hpar
              exact ⟨hxp, hxT, hxr, hpar⟩
          · rintro (rfl | ⟨hxp, hxT, hxr, hpar⟩)
            · exact ⟨⟨hc'_ne_p, hc'_ne, hc'm.1⟩, hc'm.2.1, by simp [hc'm.2.2, hupp]⟩
            · have hxc : x ≠ c := by
                rintro rfl; rw [hupp] at hpar; exact T.parent_ne_self hp_mem hpr.2.1 hpar.symm
              exact ⟨⟨hxp, hxc, hxT⟩, hxr, by simp [hpar, hupp]⟩
        have hc'_not_T : c' ∉ (T.children u).erase (T.parent c) := by
          intro hmem
          have h1 := (RootedTree.mem_children.mp (Finset.mem_erase.mp hmem).2).2.2
          rw [hc'm.2.2, hupp] at h1
          exact T.parent_ne_self hp_mem hpr.2.1 h1.symm
        have hp_in_T : T.parent c ∈ T.children u :=
          RootedTree.mem_children.mpr ⟨hp_mem, hpr.2.1, hupp.symm⟩
        refine Finset.card_bij
          (fun x _ ↦ if x = c' then T.parent c else x)
          (fun x hx ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun y hy ↦ ?_)
        · rw [mem_activeChildren] at hx ⊢
          rw [hch_u, Finset.mem_insert] at hx
          rcases hx.1 with hxc' | hxer
          · simp only [hxc', ↓reduceIte]
            exact ⟨hp_in_T, by rw [hdesc_pc', ← hdesc_eq c' hc'_in', ← hxc']; exact hx.2⟩
          · have hne_c' : x ≠ c' := fun h ↦ hc'_not_T (h ▸ hxer)
            simp only [hne_c', ↓reduceIte]
            have hx_in' : x ∈ T'.verts := by
              have hxch := RootedTree.mem_children.mp (Finset.mem_erase.mp hxer).2
              rw [contract_verts]; simp only [hpr, ↓reduceIte, Finset.mem_erase]
              refine ⟨(Finset.mem_erase.mp hxer).1, ?_, hxch.1⟩
              rintro rfl; rw [hupp] at hxch; exact T.parent_ne_self hp_mem hpr.2.1 hxch.2.2.symm
            exact ⟨(Finset.mem_erase.mp hxer).2, by rw [← hdesc_eq x hx_in']; exact hx.2⟩
        · rw [mem_activeChildren] at ha hb
          rw [hch_u, Finset.mem_insert] at ha hb
          rcases ha.1 with hac' | ha' <;> rcases hb.1 with hbc' | hb'
          · exact hac'.trans hbc'.symm
          · have hbne : b ≠ c' := fun h ↦ hc'_not_T (h ▸ hb')
            simp only [hac', hbne, ↓reduceIte] at hab
            exact absurd hab.symm (Finset.mem_erase.mp hb').1
          · have hane : a ≠ c' := fun h ↦ hc'_not_T (h ▸ ha')
            simp only [hane, hbc', ↓reduceIte] at hab
            exact absurd hab (Finset.mem_erase.mp ha').1
          · have hane : a ≠ c' := fun h ↦ hc'_not_T (h ▸ ha')
            have hbne : b ≠ c' := fun h ↦ hc'_not_T (h ▸ hb')
            simpa [hane, hbne] using hab
        · rw [mem_activeChildren] at hy
          by_cases hyp : y = T.parent c
          · refine ⟨c', ?_, by simp [hyp]⟩
            rw [mem_activeChildren, hch_u, hdesc_eq c' hc'_in', ← hdesc_pc']
            exact ⟨Finset.mem_insert_self _ _, hyp ▸ hy.2⟩
          · have hyne_c' : y ≠ c' := fun h ↦ hc'_not_T (Finset.mem_erase.mpr ⟨h ▸ hyp, h ▸ hy.1⟩)
            have hy_in' : y ∈ T'.verts := by
              have hych := RootedTree.mem_children.mp hy.1
              rw [contract_verts]; simp only [hpr, ↓reduceIte, Finset.mem_erase]
              refine ⟨hyp, ?_, hych.1⟩
              rintro rfl; rw [hupp] at hych; exact T.parent_ne_self hp_mem hpr.2.1 hych.2.2.symm
            refine ⟨y, ?_, by simp [hyne_c']⟩
            rw [mem_activeChildren, hch_u, hdesc_eq y hy_in']
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyp, hy.1⟩), hy.2⟩
      · -- `u ≠ p'`: `T'.children u = T.children u`!
        have hch_u : T'.children u = T.children u := by
          have hu' : u ≠ T.parent c ∧ u ≠ c ∧ u ∈ T.verts := by
            rw [show T'.verts = (T.verts.erase c).erase (T.parent c) by
              simp [T', contract_verts, hpr]] at hu
            simpa using hu
          ext x
          simp only [T', RootedTree.mem_children, contract_verts, contract_root, contract_parent,
            hpr, ↓reduceIte, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, _, hxT⟩, hxr, hpar⟩
            by_cases htx : T.parent x = T.parent c
            · simp only [htx, ↓reduceIte] at hpar; exact absurd hpar.symm hupp
            · simp only [htx, ↓reduceIte] at hpar; exact ⟨hxT, hxr, hpar⟩
          · rintro ⟨hxT, hxr, hpar⟩
            have hxp : x ≠ T.parent c := by rintro rfl; exact hupp hpar.symm
            have hxc : x ≠ c := by rintro rfl; exact hu'.1 hpar.symm
            exact ⟨⟨hxp, hxc, hxT⟩, hxr, by simp [hpar, hu'.1]⟩
        have hact_eq : T'.activeChildren K u = T.activeChildren K u := by
          ext x
          simp only [mem_activeChildren, hch_u]
          refine and_congr_right fun hx ↦ ?_
          have hx_in' : x ∈ T'.verts := (T'.children_subset u (hch_u.symm ▸ hx))
          rw [hdesc_eq x hx_in']
        rw [hact_eq]
    · -- Non-pruned case with `u ≠ T.parent c`: `T'.children u = T.children u`.
      have hup := hne_p hpr
      have hu' : u ≠ c ∧ u ∈ T.verts := by
        rw [show T'.verts = T.verts.erase c by simp [T', contract_verts, hpr]] at hu
        simpa using hu
      have hch_u : T'.children u = T.children u := by
        ext x
        simp only [T', RootedTree.mem_children, contract_verts, contract_root, contract_parent,
          hpr, ↓reduceIte, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hxT⟩, hxr, hpar⟩
          by_cases htc : T.parent x = c
          · simp only [htc, ↓reduceIte] at hpar; exact absurd hpar.symm hup
          · simp only [htc, ↓reduceIte] at hpar; exact ⟨hxT, hxr, hpar⟩
        · rintro ⟨hxT, hxr, hpar⟩
          have hxc : x ≠ c := by rintro rfl; exact hup hpar.symm
          exact ⟨⟨hxc, hxT⟩, hxr, by simp [hpar, hu'.1]⟩
      have hact_eq : T'.activeChildren K u = T.activeChildren K u := by
        ext x
        simp only [mem_activeChildren, hch_u]
        refine and_congr_right fun hx ↦ ?_
        have hx_in' : x ∈ T'.verts := (T'.children_subset u (hch_u.symm ▸ hx))
        rw [hdesc_eq x hx_in']
      rw [hact_eq]
  simp only [RootedTree.IsPruned, hu, huT, true_and, hact_card]

/-- Helper for non-pruned contraction at `p = T.parent c`: `activeBranchCount T' K p` is
`activeBranchCount T K p - (if desc c ∩ K nonempty then 1 else 0) + activeBranchCount T K c`. -/
private theorem contract_activeBranchCount_parent_not_pruned (T : EdgeMergeTree V) (c : V)
    (hc : T.CanContract c) (hnpr : ¬ T.IsPrunedByContract c)
    {K : Finset V} (hKsub : K ⊆ (T.contract c hc).verts) :
    (T.contract c hc).activeBranchCount K (T.parent c) +
      (if (T.descendants c ∩ K).Nonempty then 1 else 0) =
      T.activeBranchCount K (T.parent c) + T.activeBranchCount K c := by
  set T' := T.contract c hc
  have hdesc_eq : ∀ x ∈ T'.verts, T'.descendants x ∩ K = T.descendants x ∩ K := by
    intro x hx
    ext y
    simp only [Finset.mem_inter, RootedTree.mem_descendants]
    exact and_congr_left fun hyK ↦ T.contract_isAncestor_iff c hc hx (hKsub hyK)
  have hch_p : T'.children (T.parent c) = ((T.children (T.parent c)).erase c) ∪ T.children c := by
    ext x
    simp only [T', RootedTree.mem_children, contract_verts, contract_root, contract_parent, hnpr,
      ↓reduceIte, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨⟨hxc, hxT⟩, hxr, hpar⟩
      by_cases htc : T.parent x = c
      · exact Or.inr ⟨hxT, hxr, htc⟩
      · simp only [htc, ↓reduceIte] at hpar; exact Or.inl ⟨hxc, hxT, hxr, hpar⟩
    · rintro (⟨hxc, hxT, hxr, hpar⟩ | ⟨hxT, hxr, htc⟩)
      · exact ⟨⟨hxc, hxT⟩, hxr, by simp [hpar, T.parent_ne_self hc.1 hc.2.1]⟩
      · have hxc : x ≠ c := by rintro rfl; exact T.parent_ne_self hc.1 hc.2.1 htc
        exact ⟨⟨hxc, hxT⟩, hxr, by simp [htc]⟩
  have hact_p : T'.activeChildren K (T.parent c) =
      ((T.activeChildren K (T.parent c)).erase c) ∪ T.activeChildren K c := by
    ext x
    simp only [mem_activeChildren, hch_p, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨h1 | h2, hne⟩
      · have hx_in' : x ∈ T'.verts := by
          rw [contract_verts]; simp only [hnpr, ↓reduceIte, Finset.mem_erase]
          exact ⟨h1.1, (RootedTree.mem_children.mp h1.2).1⟩
        rw [hdesc_eq x hx_in'] at hne
        exact Or.inl ⟨h1.1, h1.2, hne⟩
      · have hxc : x ≠ c := by
          rintro rfl; exact T.parent_ne_self hc.1 hc.2.1 (RootedTree.mem_children.mp h2).2.2
        have hx_in' : x ∈ T'.verts := by
          rw [contract_verts]; simp only [hnpr, ↓reduceIte, Finset.mem_erase]
          exact ⟨hxc, (RootedTree.mem_children.mp h2).1⟩
        rw [hdesc_eq x hx_in'] at hne
        exact Or.inr ⟨h2, hne⟩
    · rintro (⟨hxc, hch, hne⟩ | ⟨hch, hne⟩)
      · have hx_in' : x ∈ T'.verts := by
          rw [contract_verts]; simp only [hnpr, ↓reduceIte, Finset.mem_erase]
          exact ⟨hxc, (RootedTree.mem_children.mp hch).1⟩
        rw [← hdesc_eq x hx_in'] at hne
        exact ⟨Or.inl ⟨hxc, hch⟩, hne⟩
      · have hxc : x ≠ c := by
          rintro rfl; exact T.parent_ne_self hc.1 hc.2.1 (RootedTree.mem_children.mp hch).2.2
        have hx_in' : x ∈ T'.verts := by
          rw [contract_verts]; simp only [hnpr, ↓reduceIte, Finset.mem_erase]
          exact ⟨hxc, (RootedTree.mem_children.mp hch).1⟩
        rw [← hdesc_eq x hx_in'] at hne
        exact ⟨Or.inr hch, hne⟩
  have hdisj : Disjoint ((T.activeChildren K (T.parent c)).erase c) (T.activeChildren K c) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 :=
      (RootedTree.mem_children.mp (mem_activeChildren.mp (Finset.mem_erase.mp hx1).2).1).2.2
    have h2 := (RootedTree.mem_children.mp (mem_activeChildren.mp hx2).1).2.2
    rw [h1] at h2
    exact T.parent_ne_self hc.1 hc.2.1 h2
  unfold RootedTree.activeBranchCount
  rw [hact_p, Finset.card_union_of_disjoint hdisj]
  have hc_ch : c ∈ T.children (T.parent c) := RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, rfl⟩
  by_cases hc_act : (T.descendants c ∩ K).Nonempty
  · have hc_mem : c ∈ T.activeChildren K (T.parent c) := mem_activeChildren.mpr ⟨hc_ch, hc_act⟩
    simp only [hc_act, ↓reduceIte]
    have hpos : 1 ≤ (T.activeChildren K (T.parent c)).card := Finset.card_pos.mpr ⟨c, hc_mem⟩
    rw [Finset.card_erase_of_mem hc_mem]
    omega
  · have hc_not : c ∉ T.activeChildren K (T.parent c) := fun h ↦ hc_act (mem_activeChildren.mp h).2
    simp only [hc_act, ↓reduceIte, Finset.erase_eq_of_notMem hc_not, add_zero]

/-- **Core contraction-weight comparison lemma**: when `K ⊆ (T.contract c hc).verts`, contracting
`(c, parent c)` either preserves every `inducedWeight K v` (and reduces `delCost` by `T.weight c`),
or removes `c` from the canonical path of a unique `v₀ ∈ K \ {root}` (reducing `inducedWeight K v₀`
by `T.weight c`, keeping all other `inducedWeight K v` unchanged, and preserving `delCost`). -/
theorem contract_inducedWeight_cases (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c)
    {K : Finset V} (hKsub : K ⊆ (T.contract c hc).verts) :
    ((∀ v ∈ K.erase T.root, (T.contract c hc).inducedWeight K v = T.inducedWeight K v) ∧
      (T.contract c hc).delCost K + T.weight c = T.delCost K) ∨
    (∃ v₀ ∈ K.erase T.root,
      c ∈ T.canonicalPathSet K v₀ ∧
      (T.contract c hc).inducedWeight K v₀ + T.weight c = T.inducedWeight K v₀ ∧
      (∀ v ∈ K.erase T.root, v ≠ v₀ →
        (T.contract c hc).inducedWeight K v = T.inducedWeight K v) ∧
      (T.contract c hc).delCost K = T.delCost K) := by
  set T' := T.contract c hc
  have hsubT : K ⊆ T.verts := hKsub.trans (T.contract_verts_subset c hc)
  have hc_not_K : c ∉ K := fun hcK ↦ T.notMem_contract_verts c hc (hKsub hcK)
  have hp_mem : T.parent c ∈ T.verts := T.parent_mem c hc.1
  -- Case split on whether `c` is pruned with `p`, vs non-pruned contraction.
  by_cases hpr : T.IsPrunedByContract c
  · -- Pruned case: `c` is a leaf, `p ∉ K`, `p` has unique other child `c'`.
    left
    have hp_not_K : T.parent c ∉ K := by
      intro hpK
      have hp_in := hKsub hpK
      rw [contract_verts] at hp_in; simp only [hpr, ↓reduceIte] at hp_in
      exact Finset.notMem_erase _ _ hp_in
    have hch2 : (T.children (T.parent c)).card = 2 := by
      rw [← RootedTree.deg_eq_card_children]; exact hpr.2.2
    have hc_ch : c ∈ T.children (T.parent c) := RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, rfl⟩
    have her : ((T.children (T.parent c)).erase c).card = 1 := by
      rw [Finset.card_erase_of_mem hc_ch, hch2]
    obtain ⟨c', hc'_eq⟩ := Finset.card_eq_one.mp her
    have hc'_mem_er : c' ∈ (T.children (T.parent c)).erase c := by
      rw [hc'_eq]; exact Finset.mem_singleton_self c'
    have hc'_ne : c' ≠ c := (Finset.mem_erase.mp hc'_mem_er).1
    have hc'_ch : c' ∈ T.children (T.parent c) := (Finset.mem_erase.mp hc'_mem_er).2
    have hc'm := RootedTree.mem_children.mp hc'_ch
    have hc'_ne_p : c' ≠ T.parent c := by
      intro heq; rw [heq] at hc'm; exact T.parent_ne_self hp_mem hpr.2.1 hc'm.2.2
    have hc'_in' : c' ∈ T'.verts := by
      rw [contract_verts]; simp only [hpr, ↓reduceIte, Finset.mem_erase]
      exact ⟨hc'_ne_p, hc'_ne, hc'm.1⟩
    have hpr_eq : ∀ u ∈ T'.verts, T'.IsPruned K u ↔ T.IsPruned K u :=
      fun u hu ↦ T.contract_isPruned_of_ne_parent c hc hKsub hu (fun _ ↦ trivial)
        (fun h ↦ absurd hpr h)
    -- Every `v ∈ K \ {root}` has the exact same `inducedWeight` in `T'` as in `T`.
    have hw_eq : ∀ v ∈ K.erase T.root, T'.inducedWeight K v = T.inducedWeight K v := by
      intro v hv
      have hvK : v ∈ K := (Finset.mem_erase.mp hv).2
      have hv' : v ∈ T'.verts := hKsub hvK
      have hvT : v ∈ T.verts := hsubT hvK
      -- First show: `w ∈ T'.canonicalPathSet K v ↔ w ∈ T.canonicalPathSet K v` on `T'.verts`.
      have hmem_iff : ∀ w ∈ T'.verts,
          w ∈ T'.canonicalPathSet K v ↔ w ∈ T.canonicalPathSet K v := by
        intro w hw'
        have hwT : w ∈ T.verts := T.contract_verts_subset c hc hw'
        have hT'r : T'.root = T.root := T.contract_root c hc
        simp only [RootedTree.mem_canonicalPathSet, RootedTree.InCanonicalPath, hw', hwT,
          hT'r, true_and]
        refine and_congr_right fun _ ↦ ?_
        rw [T.contract_isAncestor_iff c hc hw' hv']
        refine and_congr_right fun _ ↦ ⟨fun h1 x hxT hwx hxv ↦ ?_, fun h2 x hx' hwx hxv ↦ ?_⟩
        · by_cases hx' : x ∈ T'.verts
          · exact (hpr_eq x hx').mp (h1 x hx' ((T.contract_isAncestor_iff c hc hw' hx').mpr hwx)
              ⟨(T.contract_isAncestor_iff c hc hx' hv').mpr hxv.1, hxv.2⟩)
          · -- `x ∉ T'.verts`, so `x = c` or `x = p`. `c` is a leaf, so `x = p`.
            have hxp : x = T.parent c := by
              rw [contract_verts] at hx'; simp only [hpr, ↓reduceIte, Finset.mem_erase] at hx'
              by_contra hne_p
              have hxc : x = c := by by_contra hne_c; exact hx' ⟨hne_p, hne_c, hxT⟩
              exact not_isStrictAncestor_of_isLeaf hpr.1 (hxc ▸ hxv)
            rw [hxp]
            refine ⟨hp_mem, hp_not_K, ?_⟩
            have hact : T.activeChildren K (T.parent c) = {c'} := by
              ext z
              simp only [RootedTree.mem_activeChildren, Finset.mem_singleton]
              constructor
              · rintro ⟨hzch, y, hy⟩
                have hz_ne_c : z ≠ c := by
                  intro hzc
                  rw [hzc, Finset.mem_inter, RootedTree.mem_descendants] at hy
                  by_cases hyc : y = c
                  · exact hc_not_K (hyc ▸ hy.2)
                  · exact not_isStrictAncestor_of_isLeaf hpr.1 ⟨hy.1, fun h ↦ hyc h.symm⟩
                have hzer : z ∈ (T.children (T.parent c)).erase c :=
                  Finset.mem_erase.mpr ⟨hz_ne_c, hzch⟩
                rw [hc'_eq, Finset.mem_singleton] at hzer; exact hzer
              · rintro rfl
                refine ⟨hc'_ch, v, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr ?_, hvK⟩⟩
                rw [hxp] at hxv
                obtain ⟨ch, hch, hchv, _⟩ := T.exists_unique_child_isAncestor hxv
                have hch_ne_c : ch ≠ c := fun hchc ↦
                  not_isStrictAncestor_of_isLeaf hpr.1
                    ⟨hchc ▸ hchv, fun h ↦ hc_not_K (h ▸ hvK)⟩
                have hcher : ch ∈ (T.children (T.parent c)).erase c :=
                  Finset.mem_erase.mpr ⟨hch_ne_c, hch⟩
                rw [hc'_eq, Finset.mem_singleton] at hcher
                rwa [← hcher]
            unfold RootedTree.activeBranchCount
            rw [hact, Finset.card_singleton]
        · have hxT : x ∈ T.verts := T.contract_verts_subset c hc hx'
          exact (hpr_eq x hx').mpr (h2 x hxT ((T.contract_isAncestor_iff c hc hw' hx').mp hwx)
            ⟨(T.contract_isAncestor_iff c hc hx' hv').mp hxv.1, hxv.2⟩)
      -- Also `c ∉ T.canonicalPathSet K v` (since `c` is a leaf and `c ∉ K`).
      have hc_not_path : c ∉ T.canonicalPathSet K v := fun hcm ↦
        not_isStrictAncestor_of_isLeaf hpr.1
          ⟨(RootedTree.mem_canonicalPathSet.mp hcm).2.2.1, fun h ↦ hc_not_K (h ▸ hvK)⟩
      -- And `T.parent c ∈ T.canonicalPathSet K v ↔ c' ∈ T.canonicalPathSet K v`!
      have hp_iff_c' : T.parent c ∈ T.canonicalPathSet K v ↔ c' ∈ T.canonicalPathSet K v := by
        constructor
        · intro hpm
          have hpm' := RootedTree.mem_canonicalPathSet.mp hpm
          have hne_pv : T.parent c ≠ v := fun h ↦ hp_not_K (h ▸ hvK)
          obtain ⟨ch, hch, hchv, _⟩ := T.exists_unique_child_isAncestor ⟨hpm'.2.2.1, hne_pv⟩
          have hch_ne_c : ch ≠ c := fun hchc ↦
            not_isStrictAncestor_of_isLeaf hpr.1 ⟨hchc ▸ hchv, fun h ↦ hc_not_K (h ▸ hvK)⟩
          have hcher : ch ∈ (T.children (T.parent c)).erase c :=
            Finset.mem_erase.mpr ⟨hch_ne_c, hch⟩
          rw [hc'_eq, Finset.mem_singleton] at hcher
          rw [hcher] at hchv
          have hpc'_anc : T.IsAncestor (T.parent c) c' := by
            rw [← hc'm.2.2]; exact T.parent_isAncestor hc'm.1
          rw [RootedTree.mem_canonicalPathSet]
          exact ⟨hc'm.1, hc'm.2.1, hchv, fun x hx hcx hxv ↦
            hpm'.2.2.2 x hx (hpc'_anc.trans hcx) hxv⟩
        · intro hc'm_path
          have hc'p := RootedTree.mem_canonicalPathSet.mp hc'm_path
          have hpc'_anc : T.IsAncestor (T.parent c) c' := by
            rw [← hc'm.2.2]; exact T.parent_isAncestor hc'm.1
          have hpv : T.IsAncestor (T.parent c) v := hpc'_anc.trans hc'p.2.2.1
          have hp_pr : T.IsPruned K (T.parent c) := by
            refine ⟨hp_mem, hp_not_K, ?_⟩
            have hact : T.activeChildren K (T.parent c) = {c'} := by
              ext z
              simp only [RootedTree.mem_activeChildren, Finset.mem_singleton]
              constructor
              · rintro ⟨hzch, y, hy⟩
                have hz_ne_c : z ≠ c := by
                  intro hzc
                  rw [hzc, Finset.mem_inter, RootedTree.mem_descendants] at hy
                  by_cases hyc : y = c
                  · exact hc_not_K (hyc ▸ hy.2)
                  · exact not_isStrictAncestor_of_isLeaf hpr.1 ⟨hy.1, fun h ↦ hyc h.symm⟩
                have hzer : z ∈ (T.children (T.parent c)).erase c :=
                  Finset.mem_erase.mpr ⟨hz_ne_c, hzch⟩
                rw [hc'_eq, Finset.mem_singleton] at hzer; exact hzer
              · rintro rfl
                exact ⟨hc'_ch, v, Finset.mem_inter.mpr
                  ⟨RootedTree.mem_descendants.mpr hc'p.2.2.1, hvK⟩⟩
            unfold RootedTree.activeBranchCount
            rw [hact, Finset.card_singleton]
          rw [RootedTree.mem_canonicalPathSet]
          refine ⟨hp_mem, hpr.2.1, hpv, fun x hx hpx hxv ↦ ?_⟩
          by_cases hxp : x = T.parent c
          · exact hxp ▸ hp_pr
          · obtain ⟨ch, hch, hchx, _⟩ :=
              T.exists_unique_child_isAncestor ⟨hpx, fun h ↦ hxp h.symm⟩
            have hch_ne_c : ch ≠ c := fun hchc ↦
              not_isStrictAncestor_of_isLeaf hpr.1
                ⟨(hchc ▸ hchx).trans hxv.1, fun h ↦ hc_not_K (h ▸ hvK)⟩
            have hcher : ch ∈ (T.children (T.parent c)).erase c :=
              Finset.mem_erase.mpr ⟨hch_ne_c, hch⟩
            rw [hc'_eq, Finset.mem_singleton] at hcher
            rw [hcher] at hchx
            exact hc'p.2.2.2 x hx hchx hxv
      -- Now compute `T'.inducedWeight K v` vs `T.inducedWeight K v`.
      unfold inducedWeight
      by_cases hc'_in_path : c' ∈ T.canonicalPathSet K v
      · have hp_in_path : T.parent c ∈ T.canonicalPathSet K v := hp_iff_c'.mpr hc'_in_path
        have hc'_in_path' : c' ∈ T'.canonicalPathSet K v := (hmem_iff c' hc'_in').mpr hc'_in_path
        have hset_eq : T'.canonicalPathSet K v = (T.canonicalPathSet K v).erase (T.parent c) := by
          ext w
          simp only [Finset.mem_erase]
          constructor
          · intro hw'
            have hwV' : w ∈ T'.verts := (RootedTree.mem_canonicalPathSet.mp hw').1
            have hwp : w ≠ T.parent c := by
              intro h; rw [h, contract_verts] at hwV'; simp only [hpr, ↓reduceIte] at hwV'
              exact Finset.notMem_erase _ _ hwV'
            exact ⟨hwp, (hmem_iff w hwV').mp hw'⟩
          · rintro ⟨hwp, hw⟩
            have hwc : w ≠ c := fun h ↦ hc_not_path (h ▸ hw)
            have hwV' : w ∈ T'.verts := by
              rw [contract_verts]; simp only [hpr, ↓reduceIte, Finset.mem_erase]
              exact ⟨hwp, hwc, (RootedTree.mem_canonicalPathSet.mp hw).1⟩
            exact (hmem_iff w hwV').mpr hw
        rw [← Finset.add_sum_erase _ _ hc'_in_path', ← Finset.add_sum_erase _ _ hp_in_path]
        have hc'_in_er : c' ∈ (T.canonicalPathSet K v).erase (T.parent c) :=
          Finset.mem_erase.mpr ⟨hc'_ne_p, hc'_in_path⟩
        rw [← Finset.add_sum_erase _ _ hc'_in_er]
        have hrest : ∑ w ∈ (T'.canonicalPathSet K v).erase c', T'.weight w =
            ∑ w ∈ ((T.canonicalPathSet K v).erase (T.parent c)).erase c', T.weight w := by
          rw [hset_eq]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [contract_weight]; simp only [hpr, ↓reduceIte]
          have hwp : T.parent w ≠ T.parent c := by
            intro heq
            have hw_path := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
            have hwm := RootedTree.mem_canonicalPathSet.mp hw_path
            have hwch : w ∈ T.children (T.parent c) :=
              RootedTree.mem_children.mpr ⟨hwm.1, hwm.2.1, heq⟩
            have hwc : w ≠ c := fun h ↦ hc_not_path (h ▸ hw_path)
            have hwer : w ∈ (T.children (T.parent c)).erase c := Finset.mem_erase.mpr ⟨hwc, hwch⟩
            rw [hc'_eq, Finset.mem_singleton] at hwer
            exact (Finset.mem_erase.mp hw).1 hwer
          simp [hwp]
        rw [hrest, contract_weight]; simp only [hpr, hc'm.2.2, ↓reduceIte]; ring
      · have hp_not_path : T.parent c ∉ T.canonicalPathSet K v := fun h ↦
          hc'_in_path (hp_iff_c'.mp h)
        have hset_eq : T'.canonicalPathSet K v = T.canonicalPathSet K v := by
          ext w
          constructor
          · intro hw'
            exact (hmem_iff w (RootedTree.mem_canonicalPathSet.mp hw').1).mp hw'
          · intro hw
            have hwp : w ≠ T.parent c := fun h ↦ hp_not_path (h ▸ hw)
            have hwc : w ≠ c := fun h ↦ hc_not_path (h ▸ hw)
            have hwV' : w ∈ T'.verts := by
              rw [contract_verts]; simp only [hpr, ↓reduceIte, Finset.mem_erase]
              exact ⟨hwp, hwc, (RootedTree.mem_canonicalPathSet.mp hw).1⟩
            exact (hmem_iff w hwV').mpr hw
        rw [hset_eq]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [contract_weight]; simp only [hpr, ↓reduceIte]
        have hwp : T.parent w ≠ T.parent c := by
          intro heq
          have hwm := RootedTree.mem_canonicalPathSet.mp hw
          have hwch : w ∈ T.children (T.parent c) :=
            RootedTree.mem_children.mpr ⟨hwm.1, hwm.2.1, heq⟩
          have hwc : w ≠ c := fun h ↦ hc_not_path (h ▸ hw)
          have hwer : w ∈ (T.children (T.parent c)).erase c := Finset.mem_erase.mpr ⟨hwc, hwch⟩
          rw [hc'_eq, Finset.mem_singleton] at hwer
          exact hc'_in_path (hwer ▸ hw)
        simp [hwp]
    refine ⟨hw_eq, ?_⟩
    unfold delCost
    have hsum : ∑ v ∈ K.erase T.root, T'.inducedWeight K v =
        ∑ v ∈ K.erase T.root, T.inducedWeight K v :=
      Finset.sum_congr rfl hw_eq
    rw [contract_root, hsum]
    linarith [T.contract_totalPersistence c hc]
  · -- Non-pruned case (`T'.verts = T.verts.erase c`, `T'.weight = T.weight`).
    have hact_p : T'.activeBranchCount K (T.parent c) +
        (if (T.descendants c ∩ K).Nonempty then 1 else 0) =
        T.activeBranchCount K (T.parent c) + T.activeBranchCount K c :=
      T.contract_activeBranchCount_parent_not_pruned c hc hpr hKsub
    have hpr_ne : ∀ u ∈ T'.verts, u ≠ T.parent c → (T'.IsPruned K u ↔ T.IsPruned K u) :=
      fun u hu hup ↦ T.contract_isPruned_of_ne_parent c hc hKsub hu (fun h ↦ absurd h hpr)
        (fun _ ↦ hup)
    have hc_act_zero : ¬ (T.descendants c ∩ K).Nonempty → T.activeBranchCount K c = 0 := by
      intro hna
      by_contra hnz
      obtain ⟨ch, hch⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hnz)
      obtain ⟨hch_m, y, hy⟩ := RootedTree.mem_activeChildren.mp hch
      rw [Finset.mem_inter, RootedTree.mem_descendants] at hy
      have hcm := RootedTree.mem_children.mp hch_m
      have hc_anc_ch : T.IsAncestor c ch := by
        rw [← hcm.2.2]; exact T.parent_isAncestor hcm.1
      exact hna ⟨y, Finset.mem_inter.mpr
        ⟨RootedTree.mem_descendants.mpr (hc_anc_ch.trans hy.1), hy.2⟩⟩
    have hc_act_pos : (T.descendants c ∩ K).Nonempty →
        1 ≤ T.activeBranchCount K (T.parent c) ∧ 1 ≤ T.activeBranchCount K c := by
      intro hact
      refine ⟨Finset.card_pos.mpr ⟨c, RootedTree.mem_activeChildren.mpr
        ⟨RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, rfl⟩, hact⟩⟩, ?_⟩
      obtain ⟨y, hy⟩ := hact
      rw [Finset.mem_inter, RootedTree.mem_descendants] at hy
      have hne_cy : c ≠ y := fun h ↦ hc_not_K (h ▸ hy.2)
      obtain ⟨ch, hch, hchy, _⟩ := T.exists_unique_child_isAncestor ⟨hy.1, hne_cy⟩
      exact Finset.card_pos.mpr ⟨ch, RootedTree.mem_activeChildren.mpr
        ⟨hch, y, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hchy, hy.2⟩⟩⟩
    have hmem_iff_all : ∀ v ∈ K.erase T.root, ∀ w ∈ T'.verts,
        w ∈ T'.canonicalPathSet K v ↔ w ∈ T.canonicalPathSet K v := by
      intro v hv w hw'
      have hvK : v ∈ K := (Finset.mem_erase.mp hv).2
      have hv' : v ∈ T'.verts := hKsub hvK
      have hwT : w ∈ T.verts := T.contract_verts_subset c hc hw'
      have hT'r : T'.root = T.root := T.contract_root c hc
      simp only [RootedTree.mem_canonicalPathSet, RootedTree.InCanonicalPath, hw', hwT,
        hT'r, true_and]
      refine and_congr_right fun _ ↦ ?_
      rw [T.contract_isAncestor_iff c hc hw' hv']
      refine and_congr_right fun hwv ↦ ?_
      constructor
      · intro h1 x hxT hwx hxv
        by_cases hxc : x = c
        · rw [hxc] at hwx hxv ⊢
          have hwc : w ≠ c := by rintro rfl; exact T.notMem_contract_verts w hc hw'
          have hwp : T.IsAncestor w (T.parent c) :=
            (T.isStrictAncestor_iff_parent.mp ⟨hwx, hwc⟩).2.2
          have hpv : T.IsStrictAncestor (T.parent c) v :=
            ⟨(T.parent_isAncestor hc.1).trans hxv.1, fun h ↦ by
              have h1' := (T.parent_isAncestor hc.1).depth_le
              have h2' := hxv.depth_lt
              have hdp := T.depth_eq_succ_parent hc.1 hc.2.1
              rw [h] at h1' hdp; omega⟩
          have hp_in' : T.parent c ∈ T'.verts := by
            rw [show T'.verts = T.verts.erase c by simp [T', contract_verts, hpr],
              Finset.mem_erase]
            exact ⟨T.parent_ne_self hc.1 hc.2.1, hp_mem⟩
          have hp_pr' : T'.IsPruned K (T.parent c) :=
            h1 (T.parent c) hp_in' ((T.contract_isAncestor_iff c hc hw' hp_in').mpr hwp)
              ⟨(T.contract_isAncestor_iff c hc hp_in' hv').mpr hpv.1, hpv.2⟩
          have hc_act : (T.descendants c ∩ K).Nonempty :=
            ⟨v, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hxv.1, hvK⟩⟩
          obtain ⟨hp_pos, hc_pos⟩ := hc_act_pos hc_act
          simp only [hc_act, ↓reduceIte] at hact_p
          have hp_eq1 : T'.activeBranchCount K (T.parent c) = 1 := hp_pr'.2.2
          exact ⟨hc.1, hc_not_K, by omega⟩
        · have hx' : x ∈ T'.verts := by
            rw [show T'.verts = T.verts.erase c by simp [T', contract_verts, hpr],
              Finset.mem_erase]
            exact ⟨hxc, hxT⟩
          have hpr_x' : T'.IsPruned K x :=
            h1 x hx' ((T.contract_isAncestor_iff c hc hw' hx').mpr hwx)
              ⟨(T.contract_isAncestor_iff c hc hx' hv').mpr hxv.1, hxv.2⟩
          by_cases hxp : x = T.parent c
          · rw [hxp] at hpr_x' ⊢
            refine ⟨hp_mem, hpr_x'.2.1, ?_⟩
            have hp_eq1 : T'.activeBranchCount K (T.parent c) = 1 := hpr_x'.2.2
            by_cases hc_act : (T.descendants c ∩ K).Nonempty
            · simp only [hc_act, ↓reduceIte] at hact_p
              obtain ⟨hp_pos, hc_pos⟩ := hc_act_pos hc_act
              omega
            · simp only [hc_act, ↓reduceIte] at hact_p
              have hc_zero := hc_act_zero hc_act
              omega
          · exact (hpr_ne x hx' hxp).mp hpr_x'
      · intro h2 x hx' hwx hxv
        have hxT : x ∈ T.verts := T.contract_verts_subset c hc hx'
        have hwxT := (T.contract_isAncestor_iff c hc hw' hx').mp hwx
        have hxvT : T.IsStrictAncestor x v :=
          ⟨(T.contract_isAncestor_iff c hc hx' hv').mp hxv.1, hxv.2⟩
        have hpr_x : T.IsPruned K x := h2 x hxT hwxT hxvT
        by_cases hxp : x = T.parent c
        · rw [hxp] at hx' hwxT hxvT hpr_x ⊢
          refine ⟨hx', hpr_x.2.1, ?_⟩
          have hp1 : T.activeBranchCount K (T.parent c) = 1 := hpr_x.2.2
          by_cases hc_act : (T.descendants c ∩ K).Nonempty
          · simp only [hc_act, ↓reduceIte] at hact_p
            obtain ⟨ch, hch, hchv, _⟩ := T.exists_unique_child_isAncestor hxvT
            have hch_act : ch ∈ T.activeChildren K (T.parent c) :=
              RootedTree.mem_activeChildren.mpr
                ⟨hch, v, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hchv, hvK⟩⟩
            have hc_in_act : c ∈ T.activeChildren K (T.parent c) :=
              RootedTree.mem_activeChildren.mpr
                ⟨RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, rfl⟩, hc_act⟩
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hpr_x.2.2
            rw [hz, Finset.mem_singleton] at hch_act hc_in_act
            have hch_eq_c : ch = c := hch_act.trans hc_in_act.symm
            rw [hch_eq_c] at hchv
            have hpc_anc : T.IsAncestor (T.parent c) c := T.parent_isAncestor hc.1
            have hcv : T.IsStrictAncestor c v := ⟨hchv, fun h ↦ hc_not_K (h ▸ hvK)⟩
            have hc_pr : T.IsPruned K c := h2 c hc.1 (hwxT.trans hpc_anc) hcv
            have hc1 : T.activeBranchCount K c = 1 := hc_pr.2.2
            omega
          · simp only [hc_act, ↓reduceIte] at hact_p
            have hc_zero := hc_act_zero hc_act
            omega
        · exact (hpr_ne x hx' hxp).mpr hpr_x
    -- For every `v ∈ K \ {root}`, `T'.canonicalPathSet K v = (T.canonicalPathSet K v).erase c`!
    have hpath_eq : ∀ v ∈ K.erase T.root,
        T'.canonicalPathSet K v = (T.canonicalPathSet K v).erase c := by
      intro v hv
      ext w
      simp only [Finset.mem_erase]
      constructor
      · intro hw'
        have hwV' := (RootedTree.mem_canonicalPathSet.mp hw').1
        have hwc : w ≠ c := by rintro rfl; exact T.notMem_contract_verts w hc hwV'
        exact ⟨hwc, (hmem_iff_all v hv w hwV').mp hw'⟩
      · rintro ⟨hwc, hw⟩
        have hwV' : w ∈ T'.verts := by
          rw [contract_verts]; simp only [hpr, ↓reduceIte, Finset.mem_erase]
          exact ⟨hwc, (RootedTree.mem_canonicalPathSet.mp hw).1⟩
        exact (hmem_iff_all v hv w hwV').mpr hw
    have hw_same : ∀ v ∈ K.erase T.root,
        T'.inducedWeight K v = ∑ w ∈ (T.canonicalPathSet K v).erase c, T.weight w := by
      intro v hv
      unfold inducedWeight
      rw [hpath_eq v hv]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [contract_weight]; simp only [hpr, ↓reduceIte]
    by_cases hex : ∃ v₀ ∈ K.erase T.root, c ∈ T.canonicalPathSet K v₀
    · right
      obtain ⟨v₀, hv₀, hc_in_v₀⟩ := hex
      have huniq : ∀ v ∈ K.erase T.root, v ≠ v₀ → c ∉ T.canonicalPathSet K v := by
        intro v hv hne hcv
        exact Finset.disjoint_left.mp
          (T.canonicalPathSet_disjoint (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv₀).2 hne)
          hcv hc_in_v₀
      have hv₀_eq : T'.inducedWeight K v₀ + T.weight c = T.inducedWeight K v₀ := by
        rw [hw_same v₀ hv₀]; unfold inducedWeight; rw [add_comm, Finset.add_sum_erase _ _ hc_in_v₀]
      have hother : ∀ v ∈ K.erase T.root, v ≠ v₀ → T'.inducedWeight K v = T.inducedWeight K v :=
        fun v hv hne ↦ by rw [hw_same v hv, Finset.erase_eq_of_notMem (huniq v hv hne)]; rfl
      refine ⟨v₀, hv₀, hc_in_v₀, hv₀_eq, hother, ?_⟩
      unfold delCost
      rw [contract_root, ← Finset.add_sum_erase _ _ hv₀, ← Finset.add_sum_erase _ _ hv₀,
        Finset.sum_congr rfl fun v hv ↦
          hother v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1]
      linarith [T.contract_totalPersistence c hc]
    · left; push Not at hex
      have hall : ∀ v ∈ K.erase T.root, T'.inducedWeight K v = T.inducedWeight K v :=
        fun v hv ↦ by rw [hw_same v hv, Finset.erase_eq_of_notMem (hex v hv)]; rfl
      refine ⟨hall, ?_⟩
      unfold delCost; rw [contract_root, Finset.sum_congr rfl hall]
      linarith [T.contract_totalPersistence c hc]

/-- `inducedWeight` as a sum over `canonicalPathSet`. -/
theorem inducedWeight_eq_sum (T : EdgeMergeTree V) (K : Finset V) (v : V) :
    T.inducedWeight K v = ∑ w ∈ T.canonicalPathSet K v, T.weight w := by rfl

/-- `delCost` as `totalPersistence` minus the sum of induced weights. -/
theorem delCost_eq_sub (T : EdgeMergeTree V) (K : Finset V) :
    T.delCost K = T.totalPersistence - ∑ v ∈ K.erase T.root, T.inducedWeight K v := by rfl

/-- The underlying rooted tree of `T.restrict K hK` is `T.restrictRooted K`. -/
@[simp] theorem restrict_toRootedTree (T : EdgeMergeTree V) (K : Finset V) (hK : T.ValidSubset K) :
    (T.restrict K hK).toRootedTree = T.restrictRooted K hK.subset hK.root_mem := by rfl

/-- `invFun` of `contractRestrictTreeIso` is the identity. -/
theorem contract_restrictTreeIso_invFun (T : EdgeMergeTree V) (c : V) (hc : T.CanContract c)
    {K : Finset V} (hKsub : K ⊆ (T.contract c hc).verts)
    (hK' : (T.contract c hc).ValidSubset K) (hK : T.ValidSubset K) :
    (T.contractRestrictTreeIso c hc hKsub hK' hK).invFun = id := by rfl

end EdgeMergeTree

end Papers.arxiv_2308_08484
