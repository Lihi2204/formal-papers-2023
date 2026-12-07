module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Gao, Hong Liu, "Many
   Hamiltonian subsets in large graphs with given density", arXiv:2301.07467
   (arXiv:2301.07467v1), https://arxiv.org/abs/2301.07467,
   DOI: https://doi.org/10.1017/s0963548323000317. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07467.Defs
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# $\ell$-Chains and $\ell$-Wheels with Exponential Hamiltonian-Subset Bounds (`arXiv:2301.07467v1`)

This module formalizes under standard Lean axioms Definition 2.6 ($\ell$-chains and $\ell$-wheels,
`\label{defn:wheel}`) from `arXiv:2301.07467v1` on genuine `SimpleGraph.Walk` structures, together
with their core Hamiltonian-subset lower bounds:

1. **Two-branch cycle decomposition**: splitting a simple cycle `c : G.Walk u u` at any distinct
   vertex `v ∈ c.support` into two internally disjoint `u`–`v` paths `branchFalse` and `branchTrue`
   whose lengths sum to `c.length ≥ 3`.
2. **$\ell$-Wheels (`Wheel G l`)**: genuine graphs obtained from a cycle by replacing `l` edges with
   `l` vertex-disjoint cycles (`CycleNode`) connected cyclically by `l` spine paths, together with
   injective construction of `2^l` distinct Hamiltonian subsets
   (`Wheel.two_pow_le_hamiltonianSubsetCount`), `2^(l - 1)` distinct Hamiltonian subsets containing
   any specified wheel vertex (`Wheel.two_pow_sub_one_le_hamiltonianSubsetCountAt`), and existence
   of a wheel vertex outside `S` for wheels in `bipartiteSubgraph G S`
   (`Wheel.exists_notMem_two_pow_sub_one_le_bipartiteSubgraph`).
3. **$\ell$-Chains (`Chain G l`)**: genuine walks formed by alternating `l` vertex-disjoint
   `CycleNode`s with `l - 1` simple linking paths, together with `CycleNode.reroot` and
   `CycleNode.flip`.

## Main declarations

- `Papers.«arxiv-2301.07467».CycleNode`, `Papers.«arxiv-2301.07467».Wheel`,
  `Papers.«arxiv-2301.07467».Chain`
- `Papers.«arxiv-2301.07467».CycleNode.reroot`, `Papers.«arxiv-2301.07467».CycleNode.flip`
- `Papers.«arxiv-2301.07467».Wheel.hamiltonianSubsetOfBool`
- `Papers.«arxiv-2301.07467».Wheel.two_pow_le_hamiltonianSubsetCount`
- `Papers.«arxiv-2301.07467».Wheel.two_pow_sub_one_le_hamiltonianSubsetCountAt`
- `Papers.«arxiv-2301.07467».Wheel.exists_notMem_two_pow_sub_one_le_bipartiteSubgraph`

## Source correspondence

- Section 2.2 (`main.tex`, `arXiv:2301.07467v1`, lines 192–276, Definition 2.6
  `\label{defn:wheel}`): `CycleNode`, `Chain`, `Wheel`, and the `2^l` / `2^(l-1)` Hamiltonian
  subset lower bounds.
- Section 4 (`main.tex`, `arXiv:2301.07467v1`, lines 674–684):
  `Wheel.exists_notMem_two_pow_sub_one_le_bipartiteSubgraph`.

## Formalization notes

None.
-/

@[expose] public section

open Finset Function SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2301_07467

section WheelsAndChains

variable {V : Type*}

/-- A cycle node with two distinct attachment vertices `inV` and `outV` on a simple cycle `cycle`
in `G`, representing one edge replaced by a cycle in an $\ell$-wheel or $\ell$-chain. -/
structure CycleNode (G : SimpleGraph V) where
  /-- Entry vertex of the cycle node. -/
  inV : V
  /-- Exit vertex of the cycle node. -/
  outV : V
  /-- Simple cycle witnessing the cycle node. -/
  cycle : G.Walk inV inV
  /-- Proof that `cycle` is a simple cycle. -/
  isCycle : cycle.IsCycle
  /-- Proof that `outV` lies on `cycle`. -/
  outV_mem : outV ∈ cycle.support
  /-- Proof that `inV` and `outV` are distinct vertices. -/
  ne : inV ≠ outV

namespace CycleNode

/-- The first (`false`) path from `inV` to `outV` along `cycle`. -/
def branchFalse [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G) : G.Walk C.inV C.outV :=
  C.cycle.takeUntil C.outV C.outV_mem

/-- The second (`true`) path from `inV` to `outV` along `cycle`. -/
def branchTrue [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G) : G.Walk C.inV C.outV :=
  (C.cycle.dropUntil C.outV C.outV_mem).reverse

/-- Dispatching on `b : Bool` between the two `inV`–`outV` paths of `C`. -/
def branch [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G) (b : Bool) :
    G.Walk C.inV C.outV :=
  if b then C.branchTrue else C.branchFalse

/-- All vertices of `C.cycle`. -/
noncomputable def verts {G : SimpleGraph V} (C : CycleNode G) : Finset V := by
  classical exact C.cycle.support.toFinset

/-- Internal vertices of a walk `p` (all vertices strictly between its endpoints). -/
def internalVertsList {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : List V :=
  p.support.tail.dropLast

/-- Both `branchFalse` and `branchTrue` are simple paths. -/
theorem isPath_branch [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G) (b : Bool) :
    (C.branch b).IsPath := by
  cases b
  · exact C.isCycle.isPath_takeUntil C.outV_mem
  · simp only [branch, ↓reduceIte, branchTrue, Walk.isPath_reverse_iff]
    have hcyc : ((C.cycle.takeUntil C.outV C.outV_mem).append
        (C.cycle.dropUntil C.outV C.outV_mem)).IsCycle := by
      rw [C.cycle.take_spec C.outV_mem]; exact C.isCycle
    exact hcyc.isPath_of_append_right (Walk.not_nil_of_ne C.ne)

/-- Both branches of `C` have length at least `1`. -/
theorem one_le_length_branch [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G) (b : Bool) :
    1 ≤ (C.branch b).length := by
  have hne : ¬(C.branch b).Nil := Walk.not_nil_of_ne C.ne
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  exact hne (Walk.length_eq_zero_iff.mp h0)

/-- The sum of the lengths of `branchFalse` and `branchTrue` equals `C.cycle.length ≥ 3`. -/
theorem length_branchFalse_add_branchTrue [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G) :
    C.branchFalse.length + C.branchTrue.length = C.cycle.length := by
  rw [branchFalse, branchTrue, Walk.length_reverse, ← Walk.length_append, C.cycle.take_spec]

/-- At least one branch of `C` has length at least `2`, hence a nonempty internal vertex list. -/
theorem two_le_length_branch_true_or_false [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G) :
    2 ≤ C.branchFalse.length ∨ 2 ≤ C.branchTrue.length := by
  have hsum := C.length_branchFalse_add_branchTrue
  have h3 := C.isCycle.three_le_length
  omega

/-- Every vertex of `branch C b` lies in `C.cycle.support`. -/
theorem support_branch_subset [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G) (b : Bool) :
    ∀ v ∈ (C.branch b).support, v ∈ C.cycle.support := by
  cases b
  · exact fun v hv ↦ C.cycle.support_takeUntil_subset_support C.outV_mem hv
  · intro v hv
    simp only [branch, ↓reduceIte, branchTrue, Walk.support_reverse, List.mem_reverse] at hv
    exact C.cycle.support_dropUntil_subset_support C.outV_mem hv

/-- Every vertex of `C.cycle` lies on `branchFalse` or `branchTrue`. -/
theorem mem_support_cycle_iff [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G) {v : V} :
    v ∈ C.cycle.support ↔ v ∈ C.branchFalse.support ∨ v ∈ C.branchTrue.support := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv.elim (C.support_branch_subset false v)
    (C.support_branch_subset true v)⟩
  have hv' := hv
  rw [← C.cycle.take_spec C.outV_mem, Walk.support_append_eq_support_dropLast_append,
    List.mem_append] at hv'
  rcases hv' with h1 | h2
  · exact Or.inl (List.mem_of_mem_dropLast h1)
  · exact Or.inr (by simpa [branchTrue] using h2)

/-- Internal vertices of `branchFalse` and `branchTrue` are disjoint. -/
theorem disjoint_internalVerts_branch [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G) :
    (internalVertsList C.branchFalse).Disjoint (internalVertsList C.branchTrue) := by
  intro v hvF hvT
  have hp : C.branchFalse.support.tail.Disjoint
      (C.cycle.dropUntil C.outV C.outV_mem).support.tail := by
    have hnd := C.isCycle.support_nodup
    rw [← C.cycle.take_spec C.outV_mem, Walk.tail_support_append] at hnd
    exact List.disjoint_of_nodup_append hnd
  have hvF' : v ∈ C.branchFalse.support.tail := List.mem_of_mem_dropLast hvF
  have hrev_eq : C.branchTrue.support = (C.cycle.dropUntil C.outV C.outV_mem).support.reverse := by
    simp [branchTrue]
  have hdrop_tail : ∀ l : List V, l.tail.dropLast = l.dropLast.tail
    | [] | [_] => rfl
    | _ :: _ :: _ => rfl
  have hvT_in : v ∈ (C.cycle.dropUntil C.outV C.outV_mem).support.tail := by
    have h1 : v ∈ C.branchTrue.support.dropLast.tail := by rwa [← hdrop_tail]
    have h2 : v ∈ C.branchTrue.support.dropLast := List.mem_of_mem_tail h1
    rw [hrev_eq, List.dropLast_reverse] at h2
    exact List.mem_reverse.mp h2
  exact hp hvF' hvT_in

/-- The two branches of `C` have distinct internal vertex sets (`Finset` form). -/
theorem branchFalse_internal_ne_branchTrue [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G) :
    (internalVertsList C.branchFalse).toFinset ≠ (internalVertsList C.branchTrue).toFinset := by
  intro heq
  have hdisj := C.disjoint_internalVerts_branch
  rcases C.two_le_length_branch_true_or_false with h2 | h2
  · have hlen : 0 < (internalVertsList C.branchFalse).length := by
      rw [internalVertsList, List.length_dropLast, List.length_tail, Walk.length_support]; omega
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos hlen
    have hv' : v ∈ internalVertsList C.branchTrue := by
      rw [← List.mem_toFinset, ← heq, List.mem_toFinset]; exact hv
    exact hdisj hv hv'
  · have hlen : 0 < (internalVertsList C.branchTrue).length := by
      rw [internalVertsList, List.length_dropLast, List.length_tail, Walk.length_support]; omega
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos hlen
    have hv' : v ∈ internalVertsList C.branchFalse := by
      rw [← List.mem_toFinset, heq, List.mem_toFinset]; exact hv
    exact hdisj hv' hv

/-- Every member of `internalVertsList p` lies in `p.support`. -/
theorem internalVertsList_subset_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ x ∈ internalVertsList p, x ∈ p.support := fun _ hx ↦
  List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)

theorem internalVertsList_nodup {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (internalVertsList p).Nodup :=
  hp.support_nodup.tail.sublist (List.dropLast_sublist _)

theorem mem_internalVertsList_ne_endpoints {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {x : V} (hx : x ∈ internalVertsList p) : x ≠ u ∧ x ≠ v := by
  have hnd := hp.support_nodup
  cases p with
  | nil => simp [internalVertsList] at hx
  | cons hadj q =>
    rename_i w
    simp only [internalVertsList, Walk.support_cons, List.tail_cons] at hx
    have hxu : x ≠ u := by
      rintro rfl
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (List.mem_of_mem_dropLast hx)
    have hxv : x ≠ v := by
      rintro rfl
      have hnd_q := hp.of_cons.support_nodup
      rw [← Walk.dropLast_support_concat q, List.nodup_append] at hnd_q
      exact hnd_q.2.2 x hx x (by simp) rfl
    exact ⟨hxu, hxv⟩

/-- Rotating a `CycleNode G` to enter at `u` and exit at `v` along the same cycle when `u ≠ v`. -/
def reroot [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G)
    {u v : V} (hu : u ∈ C.cycle.support) (hv : v ∈ C.cycle.support) (huv : u ≠ v) :
    CycleNode G where
  inV := u
  outV := v
  cycle := C.cycle.rotate u hu
  isCycle := C.isCycle.rotate hu
  outV_mem := (C.cycle.mem_support_rotate_iff u hu).mpr hv
  ne := huv

@[simp]
theorem mem_support_reroot_iff [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G)
    {u v w : V} (hu : u ∈ C.cycle.support) (hv : v ∈ C.cycle.support) (huv : u ≠ v) :
    w ∈ (C.reroot hu hv huv).cycle.support ↔ w ∈ C.cycle.support :=
  C.cycle.mem_support_rotate_iff u hu

@[simp]
theorem reroot_inV [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G)
    {u v : V} (hu : u ∈ C.cycle.support) (hv : v ∈ C.cycle.support) (huv : u ≠ v) :
    (C.reroot hu hv huv).inV = u := rfl

@[simp]
theorem reroot_outV [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G)
    {u v : V} (hu : u ∈ C.cycle.support) (hv : v ∈ C.cycle.support) (huv : u ≠ v) :
    (C.reroot hu hv huv).outV = v := rfl

/-- Reversing a `CycleNode G` (swapping `inV` and `outV`) along the rotated cycle. -/
def flip [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G) : CycleNode G :=
  C.reroot C.outV_mem C.cycle.start_mem_support C.ne.symm

end CycleNode

/-- A closed walk `p : G.Walk u u` with `3 ≤ p.length` and `p.support.dropLast.Nodup` is a
simple cycle (`p.IsCycle`). -/
theorem isCycle_of_three_le_length_of_nodup_dropLast {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (h3 : 3 ≤ p.length) (hnd : p.support.dropLast.Nodup) : p.IsCycle := by
  rw [Walk.isCycle_iff_isPath_dropLast_and_le_length]
  refine ⟨?_, h3⟩
  rw [Walk.isPath_def]
  have hne : ¬p.Nil := fun hnil ↦ by
    have : p.length = 0 := Walk.length_eq_zero_iff.mpr hnil
    omega
  rwa [Walk.support_dropLast hne]

/-- An **$\ell$-wheel** (`Wheel G l`) in `G`: a closed spine of `l` vertex-disjoint `CycleNode`s
connected cyclically by `l` spine paths `links`, with all spine vertices and internal cycle
vertices pairwise disjoint and at least `3` spine vertices. For `l = 0`, a `0`-wheel is a single
simple cycle. -/
structure Wheel (G : SimpleGraph V) (l : ℕ) where
  /-- Fallback root vertex used when `l = 0`. -/
  baseRoot : V
  /-- Fallback closed walk used when `l = 0`. -/
  baseCycle : G.Walk baseRoot baseRoot
  /-- Proof that `baseCycle` is a simple cycle when `l = 0`. -/
  baseCycle_isCycle : l = 0 → baseCycle.IsCycle
  /-- The `l` cycle nodes replacing `l` edges of the original cycle. -/
  nodes : Fin l → CycleNode G
  /-- For `l > 0`, the connecting path from `(nodes i).outV` to `(nodes (i + 1)).inV`. -/
  links : (i : Fin l) → G.Walk (nodes i).outV (nodes ⟨(i.1 + 1) % l, Nat.mod_lt _ i.pos⟩).inV
  /-- Each connecting link is a simple path. -/
  links_isPath : ∀ i : Fin l, (links i).IsPath
  /-- All spine vertices (`inV i :: (links i).support.dropLast`) are pairwise distinct. -/
  spine_nodup : (List.flatten (List.ofFn fun i : Fin l ↦
    (nodes i).inV :: (links i).support.dropLast)).Nodup
  /-- The spine has at least `3` vertices (ensuring every cycle choice has length `≥ 3`). -/
  three_le_spine_length : l = 0 ∨ 3 ≤ (List.flatten (List.ofFn fun i : Fin l ↦
    (nodes i).inV :: (links i).support.dropLast)).length
  /-- Every cycle node's internal vertices are disjoint from the spine vertices. -/
  disjoint_cycle_spine : ∀ i : Fin l, ∀ v ∈ (nodes i).cycle.support,
    v ∈ (List.flatten (List.ofFn fun j : Fin l ↦
      (nodes j).inV :: (links j).support.dropLast)) →
    v = (nodes i).inV ∨ v = (nodes i).outV
  /-- Distinct cycle nodes `i ≠ j` can intersect only at a shared attachment endpoint. -/
  disjoint_cycles : ∀ i j : Fin l, i ≠ j → ∀ v ∈ (nodes i).cycle.support,
    v ∈ (nodes j).cycle.support →
    (v = (nodes i).inV ∨ v = (nodes i).outV) ∧ (v = (nodes j).inV ∨ v = (nodes j).outV)

namespace Wheel

private def spineSegment {G : SimpleGraph V} {l : ℕ} (W : Wheel G l) (i : Fin l) : List V :=
  (W.nodes i).inV :: (W.links i).support.dropLast

private def spineList {G : SimpleGraph V} {l : ℕ} (W : Wheel G l) : List V :=
  List.flatten (List.ofFn W.spineSegment)

private lemma mem_spineList_inV {G : SimpleGraph V} {l : ℕ} (W : Wheel G l) (i : Fin l) :
    (W.nodes i).inV ∈ W.spineList := by
  rw [spineList, List.mem_flatten]
  exact ⟨W.spineSegment i, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp [spineSegment]⟩

private lemma mem_spineList_of_link {G : SimpleGraph V} {l : ℕ} (W : Wheel G l) (i : Fin l)
    {v : V} (hv : v ∈ (W.links i).support.dropLast) : v ∈ W.spineList := by
  rw [spineList, List.mem_flatten]
  exact ⟨W.spineSegment i, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_cons_of_mem _ hv⟩

private lemma support_dropLast_append_walk {x y z : V} {G : SimpleGraph V}
    (p : G.Walk x y) (q : G.Walk y z) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  cases q with
  | nil => simp
  | cons _ _ =>
    rw [Walk.support_append_eq_support_dropLast_append,
      List.dropLast_append_of_ne_nil (Walk.support_ne_nil _)]

private lemma support_dropLast_cons_head_tail {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : ¬p.Nil) :
    p.support.dropLast = u :: p.support.tail.dropLast := by
  cases p with
  | nil => exact absurd Walk.Nil.nil hne
  | cons _ q =>
    simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)]

private lemma branch_support_dropLast [DecidableEq V] {G : SimpleGraph V} (C : CycleNode G)
    (b : Bool) :
    (C.branch b).support.dropLast = C.inV :: CycleNode.internalVertsList (C.branch b) :=
  support_dropLast_cons_head_tail (C.branch b) (Walk.not_nil_of_ne C.ne)

/-- Auxiliary walk along `W` starting at step `k` up to step `l`. -/
def walkAux [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (W : Wheel G l) (hl : 0 < l)
    (b : Fin l → Bool) :
    ∀ k : ℕ, k ≤ l → G.Walk (W.nodes ⟨k % l, Nat.mod_lt _ hl⟩).inV (W.nodes ⟨0, hl⟩).inV
  | k, hk =>
    if hlt : k < l then
      let i : Fin l := ⟨k, hlt⟩
      let j : Fin l := ⟨(k + 1) % l, Nat.mod_lt _ hl⟩
      let seg : G.Walk (W.nodes i).inV (W.nodes j).inV :=
        ((W.nodes i).branch (b i)).append (W.links i)
      let rest : G.Walk (W.nodes j).inV (W.nodes ⟨0, hl⟩).inV :=
        walkAux W hl b (k + 1) (by omega)
      (seg.append rest).copy (congrArg (fun m ↦ (W.nodes m).inV)
        (Fin.ext (Nat.mod_eq_of_lt hlt).symm)) rfl
    else
      have hk0 : k % l = 0 := by
        have hkl : k = l := by omega
        subst hkl; simp
      Walk.nil.copy (congrArg (fun m ↦ (W.nodes m).inV) (Fin.ext hk0.symm)) rfl
termination_by k => l - k

private lemma support_dropLast_walkAux [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (W : Wheel G l)
    (hl : 0 < l) (b : Fin l → Bool) :
    ∀ k : ℕ, (hk : k ≤ l) →
      (W.walkAux hl b k hk).support.dropLast =
        List.flatten ((List.finRange l).drop k |>.map fun i : Fin l ↦
          (W.nodes i).inV :: CycleNode.internalVertsList ((W.nodes i).branch (b i)) ++
            (W.links i).support.dropLast) := by
  intro k hk
  induction hk_dec : l - k generalizing k with
  | zero =>
    have hkl : k = l := by omega
    subst hkl
    rw [walkAux, dite_eq_right (fun h ↦ absurd h (lt_irrefl _))]
    rw [Walk.support_copy, Walk.support_nil, List.dropLast_singleton,
      List.drop_of_length_le (by simp)]
    rfl
  | succ m ih =>
    have hlt : k < l := by omega
    let i : Fin l := ⟨k, hlt⟩
    let j : Fin l := ⟨(k + 1) % l, Nat.mod_lt _ hl⟩
    let seg : G.Walk (W.nodes i).inV (W.nodes j).inV :=
      ((W.nodes i).branch (b i)).append (W.links i)
    let rest := W.walkAux hl b (k + 1) (by omega)
    have hrec : (W.walkAux hl b k hk).support = (seg.append rest).support := by
      conv_lhs => rw [walkAux]
      simp only [hlt, ↓reduceDIte, Walk.support_copy]
      rfl
    rw [hrec, support_dropLast_append_walk seg rest,
      support_dropLast_append_walk ((W.nodes i).branch (b i)) (W.links i),
      branch_support_dropLast (W.nodes i) (b i)]
    have ih_k := ih (k + 1) (by omega) (by omega)
    have hdrop : (List.finRange l).drop k = i :: (List.finRange l).drop (k + 1) := by
      have hlt_len : k < (List.finRange l).length := by simpa using hlt
      rw [← List.getElem_cons_drop hlt_len]
      simp [i]
    rw [hdrop, List.map_cons, List.flatten_cons, ih_k]

/-- The closed walk around `W` selecting branch `b i` at each cycle node `i`. -/
def cycleOfBool [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (W : Wheel G l) (b : Fin l → Bool) :
    G.Walk (if hl : 0 < l then (W.nodes ⟨0, hl⟩).inV else W.baseRoot)
      (if hl : 0 < l then (W.nodes ⟨0, hl⟩).inV else W.baseRoot) :=
  if hl : 0 < l then
    (W.walkAux hl b 0 hl.le).copy
      (by simp [hl]) (by simp [hl])
  else
    W.baseCycle.copy (by simp [hl]) (by simp [hl])

private lemma support_cycleOfBool_pos [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (W : Wheel G l)
    (hl : 0 < l) (b : Fin l → Bool) :
    (W.cycleOfBool b).support.dropLast =
      (W.walkAux hl b 0 hl.le).support.dropLast := by
  simp only [cycleOfBool, hl, ↓reduceDIte, Walk.support_copy]

private lemma list_sum_le_sum {α : Type*} (L : List α) (f g : α → ℕ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)))

private lemma isCycle_copy_iff' {G : SimpleGraph V} {u v u' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = u') :
    (p.copy hu hv).IsCycle ↔ (p.copy rfl (hv.trans hu.symm)).IsCycle := by
  subst hu; subst hv; rfl

/-- Every branch selection `b : Fin l → Bool` yields a simple cycle in `G`. -/
theorem isCycle_cycleOfBool [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (W : Wheel G l)
    (b : Fin l → Bool) : (W.cycleOfBool b).IsCycle := by
  by_cases hl : 0 < l
  · simp only [cycleOfBool, hl, ↓reduceDIte]
    rw [isCycle_copy_iff']
    let p0 : G.Walk (W.nodes ⟨0 % l, Nat.mod_lt _ hl⟩).inV
        (W.nodes ⟨0 % l, Nat.mod_lt _ hl⟩).inV :=
      (W.walkAux hl b 0 hl.le).copy rfl (by simp [Nat.zero_mod])
    change p0.IsCycle
    have hdl : p0.support.dropLast = (W.walkAux hl b 0 hl.le).support.dropLast :=
      congrArg List.dropLast (Walk.support_copy _ _ _)
    rw [support_dropLast_walkAux] at hdl
    simp only [List.drop_zero] at hdl
    have hsp_eq : W.spineList = List.flatten (List.ofFn fun i : Fin l ↦
        (W.nodes i).inV :: (W.links i).support.dropLast) := rfl
    have hsp_len : 3 ≤ W.spineList.length := by
      rcases W.three_le_spine_length with rfl | h3
      · omega
      · exact h3
    have hlen_ge : W.spineList.length ≤ p0.support.dropLast.length := by
      rw [hdl, hsp_eq, List.length_flatten, List.length_flatten, List.ofFn_eq_map,
        List.map_map, List.map_map]
      refine list_sum_le_sum (List.finRange l) _ _ fun i _ ↦ ?_
      simp only [Function.comp_apply, List.length_cons, List.length_append]
      omega
    have h3 : 3 ≤ p0.length := by
      have hlen_supp : p0.support.dropLast.length = p0.length := by
        rw [List.length_dropLast, Walk.length_support]; omega
      omega
    refine isCycle_of_three_le_length_of_nodup_dropLast h3 ?_
    rw [hdl, List.nodup_flatten]
    constructor
    · intro xs hxs
      rw [List.mem_map] at hxs
      obtain ⟨i, _, rfl⟩ := hxs
      have hseg_nd : ((W.nodes i).inV :: (W.links i).support.dropLast).Nodup :=
        (List.nodup_flatten.mp W.spine_nodup).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have hint_nd : (CycleNode.internalVertsList ((W.nodes i).branch (b i))).Nodup :=
        CycleNode.internalVertsList_nodup ((W.nodes i).isPath_branch (b i))
      have hint_not_seg : ∀ v ∈ CycleNode.internalVertsList ((W.nodes i).branch (b i)),
          v ∉ (W.nodes i).inV :: (W.links i).support.dropLast := by
        intro v hv hmem
        have hv_cyc : v ∈ (W.nodes i).cycle.support :=
          (W.nodes i).support_branch_subset (b i) v
            (CycleNode.internalVertsList_subset_support _ v hv)
        have hv_sp : v ∈ W.spineList := by
          rw [spineList, List.mem_flatten]
          exact ⟨W.spineSegment i, List.mem_ofFn.mpr ⟨i, rfl⟩, hmem⟩
        have hne := CycleNode.mem_internalVertsList_ne_endpoints
          ((W.nodes i).isPath_branch (b i)) hv
        rcases W.disjoint_cycle_spine i v hv_cyc hv_sp with h | h
        · exact hne.1 h
        · exact hne.2 h
      rw [List.cons_append, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hmem with h1 | h2
        · exact (CycleNode.mem_internalVertsList_ne_endpoints
            ((W.nodes i).isPath_branch (b i)) h1).1 rfl
        · exact (List.nodup_cons.mp hseg_nd).1 h2
      · rw [List.nodup_append]
        refine ⟨hint_nd, (List.nodup_cons.mp hseg_nd).2, fun a ha b' hb hab ↦ ?_⟩
        subst hab
        exact hint_not_seg a ha (List.mem_cons_of_mem _ hb)
    · rw [List.pairwise_map]
      have hpair_sp := List.nodup_flatten.mp W.spine_nodup |>.2
      rw [List.ofFn_eq_map, List.pairwise_map] at hpair_sp
      have hpw_fin : (List.finRange l).Pairwise (· ≠ ·) := List.nodup_finRange l
      refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.and hpair_sp hpw_fin)
      intro i j _ _ ⟨hsp_ij, hij⟩
      rw [List.disjoint_left]
      intro v hvi hvj
      have hmem_seg : ∀ k x,
          x ∈ (W.nodes k).inV :: CycleNode.internalVertsList ((W.nodes k).branch (b k)) ++
            (W.links k).support.dropLast →
          x ∈ W.spineSegment k ∨
            x ∈ CycleNode.internalVertsList ((W.nodes k).branch (b k)) := by
        intro k x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl (by simp [spineSegment])
        · rcases List.mem_append.mp hx' with h1 | h2
          · exact Or.inr h1
          · exact Or.inl (List.mem_cons_of_mem _ h2)
      rcases hmem_seg i v hvi with hsi | hci <;> rcases hmem_seg j v hvj with hsj | hcj
      · exact hsp_ij hsi hsj
      · have hv_sp : v ∈ W.spineList := by
          rw [spineList, List.mem_flatten]
          exact ⟨W.spineSegment i, List.mem_ofFn.mpr ⟨i, rfl⟩, hsi⟩
        have hv_cyc : v ∈ (W.nodes j).cycle.support :=
          (W.nodes j).support_branch_subset (b j) v
            (CycleNode.internalVertsList_subset_support _ v hcj)
        have hne := CycleNode.mem_internalVertsList_ne_endpoints
          ((W.nodes j).isPath_branch (b j)) hcj
        rcases W.disjoint_cycle_spine j v hv_cyc hv_sp with h | h
        · exact hne.1 h
        · exact hne.2 h
      · have hv_sp : v ∈ W.spineList := by
          rw [spineList, List.mem_flatten]
          exact ⟨W.spineSegment j, List.mem_ofFn.mpr ⟨j, rfl⟩, hsj⟩
        have hv_cyc : v ∈ (W.nodes i).cycle.support :=
          (W.nodes i).support_branch_subset (b i) v
            (CycleNode.internalVertsList_subset_support _ v hci)
        have hne := CycleNode.mem_internalVertsList_ne_endpoints
          ((W.nodes i).isPath_branch (b i)) hci
        rcases W.disjoint_cycle_spine i v hv_cyc hv_sp with h | h
        · exact hne.1 h
        · exact hne.2 h
      · have hv_i : v ∈ (W.nodes i).cycle.support :=
          (W.nodes i).support_branch_subset (b i) v
            (CycleNode.internalVertsList_subset_support _ v hci)
        have hv_j : v ∈ (W.nodes j).cycle.support :=
          (W.nodes j).support_branch_subset (b j) v
            (CycleNode.internalVertsList_subset_support _ v hcj)
        have hne_i := CycleNode.mem_internalVertsList_ne_endpoints
          ((W.nodes i).isPath_branch (b i)) hci
        rcases (W.disjoint_cycles i j hij v hv_i hv_j).1 with h | h
        · exact hne_i.1 h
        · exact hne_i.2 h
  · have hl0 : l = 0 := by omega
    simpa [cycleOfBool, hl] using W.baseCycle_isCycle hl0

/-- The Hamiltonian subset of `G` determined by branch selection `b : Fin l → Bool`. -/
noncomputable def hamiltonianSubsetOfBool [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (W : Wheel G l) (b : Fin l → Bool) : Finset V :=
  (W.cycleOfBool b).support.tail.toFinset

/-- Every `W.hamiltonianSubsetOfBool b` is a Hamiltonian subset of `G`. -/
theorem isHamiltonianSubset_hamiltonianSubsetOfBool [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (W : Wheel G l) (b : Fin l → Bool) :
    IsHamiltonianSubset G (W.hamiltonianSubsetOfBool b) :=
  ⟨_, W.cycleOfBool b, W.isCycle_cycleOfBool b, fun v ↦ by simp [hamiltonianSubsetOfBool]⟩

/-- Distinct branch selections `b₁ ≠ b₂` produce distinct Hamiltonian subsets. -/
theorem hamiltonianSubsetOfBool_injective [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (W : Wheel G l) : Injective W.hamiltonianSubsetOfBool := by
  intro b₁ b₂ heq
  by_contra hne
  have hex : ∃ i : Fin l, b₁ i ≠ b₂ i := by
    by_contra hnone; push Not at hnone; exact hne (funext hnone)
  obtain ⟨i, hi⟩ := hex
  have hl : 0 < l := i.pos
  let C := W.nodes i
  have h1 : ∀ b : Fin l → Bool, ∀ v ∈ CycleNode.internalVertsList (C.branch (b i)),
      v ∈ W.hamiltonianSubsetOfBool b := by
    intro b v hv
    rw [hamiltonianSubsetOfBool, List.mem_toFinset,
      (W.cycleOfBool b).tail_support_perm_dropLast_support.mem_iff,
      support_cycleOfBool_pos W hl b, support_dropLast_walkAux]
    simp only [List.drop_zero, List.mem_flatten, List.mem_map]
    exact ⟨_, ⟨i, List.mem_finRange i, rfl⟩, List.mem_cons_of_mem _ (List.mem_append_left _ hv)⟩
  have hin_one : ∃ v, (v ∈ CycleNode.internalVertsList (C.branch (b₁ i)) ∧
      v ∉ CycleNode.internalVertsList (C.branch (b₂ i))) ∨
      (v ∈ CycleNode.internalVertsList (C.branch (b₂ i)) ∧
      v ∉ CycleNode.internalVertsList (C.branch (b₁ i))) := by
    have hdiff_ne : b₂ i = !(b₁ i) := by cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
    cases hb1 : b₁ i
    · rw [hb1] at hdiff_ne
      rcases C.two_le_length_branch_true_or_false with h2 | h2
      · have hlen : 0 < (CycleNode.internalVertsList C.branchFalse).length := by
          rw [CycleNode.internalVertsList, List.length_dropLast, List.length_tail,
            Walk.length_support]; omega
        obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos hlen
        exact ⟨v, Or.inl ⟨by simpa [CycleNode.branch, hb1] using hv, fun hv2 ↦
          C.disjoint_internalVerts_branch hv (by simpa [CycleNode.branch, hdiff_ne] using hv2)⟩⟩
      · have hlen : 0 < (CycleNode.internalVertsList C.branchTrue).length := by
          rw [CycleNode.internalVertsList, List.length_dropLast, List.length_tail,
            Walk.length_support]; omega
        obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos hlen
        exact ⟨v, Or.inr ⟨by simpa [CycleNode.branch, hdiff_ne] using hv, fun hv1 ↦
          C.disjoint_internalVerts_branch (by simpa [CycleNode.branch, hb1] using hv1) hv⟩⟩
    · rw [hb1] at hdiff_ne
      rcases C.two_le_length_branch_true_or_false with h2 | h2
      · have hlen : 0 < (CycleNode.internalVertsList C.branchFalse).length := by
          rw [CycleNode.internalVertsList, List.length_dropLast, List.length_tail,
            Walk.length_support]; omega
        obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos hlen
        exact ⟨v, Or.inr ⟨by simpa [CycleNode.branch, hdiff_ne] using hv, fun hv1 ↦
          C.disjoint_internalVerts_branch hv (by simpa [CycleNode.branch, hb1] using hv1)⟩⟩
      · have hlen : 0 < (CycleNode.internalVertsList C.branchTrue).length := by
          rw [CycleNode.internalVertsList, List.length_dropLast, List.length_tail,
            Walk.length_support]; omega
        obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos hlen
        exact ⟨v, Or.inl ⟨by simpa [CycleNode.branch, hb1] using hv, fun hv2 ↦
          C.disjoint_internalVerts_branch (by simpa [CycleNode.branch, hdiff_ne] using hv2) hv⟩⟩
  have hcontra : ∀ (ba bb : Fin l → Bool) (v : V),
      v ∈ CycleNode.internalVertsList (C.branch (ba i)) →
      v ∉ CycleNode.internalVertsList (C.branch (bb i)) →
      W.hamiltonianSubsetOfBool ba = W.hamiltonianSubsetOfBool bb → False := by
    intro ba bb v hva hvb h_eq
    have hmem : v ∈ W.hamiltonianSubsetOfBool ba := h1 ba v hva
    rw [h_eq, hamiltonianSubsetOfBool, List.mem_toFinset,
      (W.cycleOfBool bb).tail_support_perm_dropLast_support.mem_iff,
      support_cycleOfBool_pos W hl bb, support_dropLast_walkAux] at hmem
    simp only [List.drop_zero, List.mem_flatten, List.mem_map] at hmem
    obtain ⟨_, ⟨j, _, rfl⟩, hj⟩ := hmem
    have hv_cyc : v ∈ C.cycle.support :=
      C.support_branch_subset (ba i) v (CycleNode.internalVertsList_subset_support _ v hva)
    have hne_end := CycleNode.mem_internalVertsList_ne_endpoints (C.isPath_branch (ba i)) hva
    by_cases hij : j = i
    · rcases hij with rfl
      rcases List.mem_cons.mp hj with heq0 | hj'
      · exact hne_end.1 (by simpa [C] using heq0)
      · rcases List.mem_append.mp hj' with hbr | hlk
        · exact hvb hbr
        · rcases W.disjoint_cycle_spine j v hv_cyc (W.mem_spineList_of_link j hlk) with h | h
          · exact hne_end.1 h
          · exact hne_end.2 h
    · have hv_sp_or_cyc : v ∈ W.spineList ∨
          v ∈ CycleNode.internalVertsList ((W.nodes j).branch (bb j)) := by
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact Or.inl (W.mem_spineList_inV j)
        · rcases List.mem_append.mp hj' with hbr | hlk
          · exact Or.inr hbr
          · exact Or.inl (W.mem_spineList_of_link j hlk)
      rcases hv_sp_or_cyc with hv_sp | hbr
      · rcases W.disjoint_cycle_spine i v hv_cyc hv_sp with h | h
        · exact hne_end.1 h
        · exact hne_end.2 h
      · have hv_j : v ∈ (W.nodes j).cycle.support :=
          (W.nodes j).support_branch_subset (bb j) v
            (CycleNode.internalVertsList_subset_support _ v hbr)
        rcases (W.disjoint_cycles i j (Ne.symm hij) v hv_cyc hv_j).1 with h | h
        · exact hne_end.1 h
        · exact hne_end.2 h
  obtain ⟨v, ⟨hv1, hv2⟩ | ⟨hv2, hv1⟩⟩ := hin_one
  · exact hcontra b₁ b₂ v hv1 hv2 heq
  · exact hcontra b₂ b₁ v hv2 hv1 heq.symm

/-- Every $\ell$-wheel in `G` yields at least $2^\ell$ distinct Hamiltonian subsets:
$2^\ell \le h(G)$. -/
theorem two_pow_le_hamiltonianSubsetCount [Fintype V] {G : SimpleGraph V} {l : ℕ}
    (W : Wheel G l) : 2 ^ l ≤ hamiltonianSubsetCount G := by
  classical
  have hcard : #(Finset.univ.image W.hamiltonianSubsetOfBool) = 2 ^ l := by
    rw [Finset.card_image_of_injective _ W.hamiltonianSubsetOfBool_injective,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard, hamiltonianSubsetCount_def]
  refine Finset.card_le_card fun A hA ↦ ?_
  rw [Finset.mem_image] at hA
  obtain ⟨b, _, rfl⟩ := hA
  exact mem_hamiltonianSubsets_iff.mpr (W.isHamiltonianSubset_hamiltonianSubsetOfBool b)

/-- The set of all vertices belonging to the $\ell$-wheel `W`. -/
noncomputable def verts [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (W : Wheel G l) : Finset V :=
  if _hl : 0 < l then
    Finset.univ.biUnion fun i : Fin l ↦
      ((W.nodes i).cycle.support ++ (W.links i).support).toFinset
  else W.baseCycle.support.toFinset

/-- Membership characterization for `Wheel.verts` when `0 < l`. -/
theorem mem_verts_iff_of_pos [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (W : Wheel G l)
    (hl : 0 < l) {v : V} :
    v ∈ W.verts ↔ ∃ i : Fin l, v ∈ (W.nodes i).cycle.support ∨ v ∈ (W.links i).support := by
  simp only [verts, hl, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_append]

/-- Every vertex of an $\ell$-wheel `W` is contained in at least $2^{\ell - 1}$ Hamiltonian subsets
of `G`. -/
theorem two_pow_sub_one_le_hamiltonianSubsetCountAt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {l : ℕ} (W : Wheel G l) {v : V} (hv : v ∈ W.verts) :
    2 ^ (l - 1) ≤ hamiltonianSubsetCountAt G v := by
  classical
  by_cases hl : 0 < l
  · simp only [verts, hl, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_append] at hv
    obtain ⟨i₀, hi₀⟩ := hv
    have hmem_branch : ∀ (b : Fin l → Bool), v ∈ ((W.nodes i₀).branch (b i₀)).support →
        v ∈ W.hamiltonianSubsetOfBool b := by
      intro b hv_br
      rw [hamiltonianSubsetOfBool, List.mem_toFinset,
        (W.cycleOfBool b).tail_support_perm_dropLast_support.mem_iff,
        support_cycleOfBool_pos W hl b, support_dropLast_walkAux]
      simp only [List.drop_zero, List.mem_flatten, List.mem_map]
      rw [← Walk.dropLast_support_concat ((W.nodes i₀).branch (b i₀)),
        branch_support_dropLast, List.mem_append, List.mem_singleton] at hv_br
      rcases hv_br with hv_dl | rfl
      · exact ⟨_, ⟨i₀, List.mem_finRange i₀, rfl⟩,
          List.mem_cons.mpr (Or.imp_right (List.mem_append_left _) (List.mem_cons.mp hv_dl))⟩
      · by_cases hnil : (W.links i₀).Nil
        · have hout : (W.nodes i₀).outV =
              (W.nodes ⟨(i₀.1 + 1) % l, Nat.mod_lt _ hl⟩).inV := hnil.eq
          rw [hout]
          exact ⟨_, ⟨⟨(i₀.1 + 1) % l, Nat.mod_lt _ hl⟩, List.mem_finRange _, rfl⟩, by simp⟩
        · have hcons := support_dropLast_cons_head_tail (W.links i₀) hnil
          refine ⟨_, ⟨i₀, List.mem_finRange i₀, rfl⟩, List.mem_cons_of_mem _
            (List.mem_append_right _ ?_)⟩
          rw [hcons]; simp
    have hv_in_bit : ∃ bit : Bool, ∀ b : Fin l → Bool, b i₀ = bit →
        v ∈ W.hamiltonianSubsetOfBool b := by
      rcases hi₀ with hcyc | hlink
      · rcases (W.nodes i₀).mem_support_cycle_iff.mp hcyc with hF | hT
        · exact ⟨false, fun b hb ↦ hmem_branch b (by simpa [CycleNode.branch, hb] using hF)⟩
        · exact ⟨true, fun b hb ↦ hmem_branch b (by simpa [CycleNode.branch, hb] using hT)⟩
      · refine ⟨false, fun b _ ↦ ?_⟩
        rw [hamiltonianSubsetOfBool, List.mem_toFinset,
          (W.cycleOfBool b).tail_support_perm_dropLast_support.mem_iff,
          support_cycleOfBool_pos W hl b, support_dropLast_walkAux]
        simp only [List.drop_zero, List.mem_flatten, List.mem_map]
        rw [← Walk.dropLast_support_concat (W.links i₀), List.mem_append,
          List.mem_singleton] at hlink
        rcases hlink with hdl | rfl
        · exact ⟨_, ⟨i₀, List.mem_finRange i₀, rfl⟩,
            List.mem_cons_of_mem _ (List.mem_append_right _ hdl)⟩
        · exact ⟨_, ⟨⟨(i₀.1 + 1) % l, Nat.mod_lt _ hl⟩, List.mem_finRange _, rfl⟩, by simp⟩
    obtain ⟨bit, hbit⟩ := hv_in_bit
    let S_b := (Finset.univ : Finset (Fin l → Bool)).filter (fun b ↦ b i₀ = bit)
    have hcard_Sb : #S_b = 2 ^ (l - 1) := by
      let e : {j : Fin l // j ≠ i₀} ≃ Fin (l - 1) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
      have hbij : #S_b = #(Finset.univ : Finset (Fin (l - 1) → Bool)) := by
        refine Finset.card_bij
          (fun b _ k ↦ b (e.symm k).1)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun b₁ hb₁ b₂ hb₂ heq ↦ funext fun j ↦ by
            by_cases hj : j = i₀
            · subst hj
              exact (Finset.mem_filter.mp hb₁).2.trans (Finset.mem_filter.mp hb₂).2.symm
            · have := congrFun heq (e ⟨j, hj⟩)
              simpa [e.symm_apply_apply] using this)
          (fun f _ ↦ ⟨fun j ↦ if hj : j = i₀ then bit else f (e ⟨j, hj⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
            funext fun k ↦ by simp [(e.symm k).2]⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← hcard_Sb, ← Finset.card_image_of_injective S_b W.hamiltonianSubsetOfBool_injective,
      hamiltonianSubsetCountAt_def]
    refine Finset.card_le_card fun A hA ↦ ?_
    rw [Finset.mem_image] at hA
    obtain ⟨b, hb, rfl⟩ := hA
    exact mem_hamiltonianSubsetsContaining_iff.mpr
      ⟨W.isHamiltonianSubset_hamiltonianSubsetOfBool b, hbit b (Finset.mem_filter.mp hb).2⟩
  · have hl0 : l = 0 := by omega
    subst hl0
    simp only [Nat.zero_sub, pow_zero, hamiltonianSubsetCountAt_def]
    rw [Finset.one_le_card]
    let A := W.baseCycle.support.tail.toFinset
    refine ⟨A, mem_hamiltonianSubsetsContaining_iff.mpr ⟨⟨W.baseRoot, W.baseCycle,
      W.baseCycle_isCycle rfl, fun w ↦ by simp [A]⟩, ?_⟩⟩
    simp only [verts, lt_self_iff_false, ↓reduceDIte, List.mem_toFinset] at hv
    rw [← W.baseCycle.cons_tail_support, List.mem_cons] at hv
    rcases hv with rfl | h'
    · simpa [A] using W.baseCycle.end_mem_tail_support (W.baseCycle_isCycle rfl).not_nil
    · simpa [A] using h'

/-- If `W` is an $\ell$-wheel in the bipartite cut subgraph `bipartiteSubgraph G S`, then there
exists a vertex `v ∉ S` belonging to `W`, and hence belonging to at least $2^{\ell - 1}$ Hamiltonian
subsets of `G`. -/
theorem exists_notMem_two_pow_sub_one_le_bipartiteSubgraph [Fintype V]
    {G : SimpleGraph V} {S : Finset V} {l : ℕ} (W : Wheel (bipartiteSubgraph G (S : Set V)) l) :
    ∃ v : V, v ∉ S ∧ 2 ^ (l - 1) ≤ hamiltonianSubsetCountAt G v := by
  classical
  let b : Fin l → Bool := fun _ ↦ false
  let A := W.hamiltonianSubsetOfBool b
  have hA_bip : IsHamiltonianSubset (bipartiteSubgraph G (S : Set V)) A :=
    W.isHamiltonianSubset_hamiltonianSubsetOfBool b
  have hhalf := two_mul_card_inter_eq_card_of_isHamiltonianSubset_bipartiteSubgraph hA_bip
  have h3 := hA_bip.three_le_card
  have hex : (A \ S).Nonempty := by
    rw [← Finset.card_pos]
    have hsum : #(A ∩ S) + #(A \ S) = #A := Finset.card_inter_add_card_sdiff A S
    omega
  obtain ⟨v, hv⟩ := hex
  rw [Finset.mem_sdiff] at hv
  have hv_verts : v ∈ W.verts := by
    have hvA : v ∈ (W.cycleOfBool b).support := by
      have := hv.1
      simp only [A, hamiltonianSubsetOfBool, List.mem_toFinset] at this
      exact List.mem_of_mem_tail this
    by_cases hl : 0 < l
    · simp only [verts, hl, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_append]
      have hv_dl : v ∈ (W.cycleOfBool b).support.dropLast := by
        have := hv.1
        simp only [A, hamiltonianSubsetOfBool, List.mem_toFinset,
          (W.cycleOfBool b).tail_support_perm_dropLast_support.mem_iff] at this
        exact this
      rw [support_cycleOfBool_pos W hl b, support_dropLast_walkAux] at hv_dl
      simp only [List.drop_zero, List.mem_flatten, List.mem_map] at hv_dl
      obtain ⟨_, ⟨i, _, rfl⟩, hi⟩ := hv_dl
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact ⟨i, Or.inl (W.nodes i).cycle.start_mem_support⟩
      · rcases List.mem_append.mp hi' with hbr | hlk
        · exact ⟨i, Or.inl ((W.nodes i).support_branch_subset (b i) v
            (CycleNode.internalVertsList_subset_support _ v hbr))⟩
        · exact ⟨i, Or.inr (List.mem_of_mem_dropLast hlk)⟩
    · simp only [verts, hl, ↓reduceDIte, List.mem_toFinset]
      simpa [cycleOfBool, hl] using hvA
  have hle_bip : 2 ^ (l - 1) ≤ hamiltonianSubsetCountAt (bipartiteSubgraph G (S : Set V)) v :=
    W.two_pow_sub_one_le_hamiltonianSubsetCountAt hv_verts
  exact ⟨v, hv.2,
    hle_bip.trans (hamiltonianSubsetCountAt_mono (bipartiteSubgraph_le G (S : Set V)) v)⟩

end Wheel

/-- An **$\ell$-chain** (`Chain G l`) in `G`: `l` vertex-disjoint `CycleNode`s connected linearly by
`l - 1` simple paths `links i` from `(nodes i).outV` to `(nodes (i + 1)).inV` (allowing length `0`
when `(nodes i).outV = (nodes (i + 1)).inV`). -/
structure Chain (G : SimpleGraph V) (l : ℕ) where
  /-- The `l` cycle nodes of the chain. -/
  nodes : Fin l → CycleNode G
  /-- Linking path from `(nodes i).outV` to `(nodes (i + 1)).inV` for `i.1 + 1 < l`. -/
  links : (i : Fin l) → (hi : i.1 + 1 < l) →
    G.Walk (nodes i).outV (nodes ⟨i.1 + 1, hi⟩).inV
  /-- Each linking path is a simple path. -/
  links_isPath : ∀ (i : Fin l) (hi : i.1 + 1 < l), (links i hi).IsPath
  /-- All spine vertices along the chain are pairwise distinct. -/
  spine_nodup : (List.flatten (List.ofFn fun i : Fin l ↦
    (nodes i).inV ::
      if hi : i.1 + 1 < l then (links i hi).support.dropLast else [(nodes i).outV])).Nodup
  /-- Cycle node internal vertices are disjoint from the chain's spine vertices. -/
  disjoint_cycle_spine : ∀ i : Fin l, ∀ v ∈ (nodes i).cycle.support,
    v ∈ (List.flatten (List.ofFn fun j : Fin l ↦
      (nodes j).inV ::
        if hj : j.1 + 1 < l then (links j hj).support.dropLast else [(nodes j).outV])) →
    v = (nodes i).inV ∨ v = (nodes i).outV
  /-- Distinct cycle nodes `i ≠ j` intersect only at shared attachment endpoints. -/
  disjoint_cycles : ∀ i j : Fin l, i ≠ j → ∀ v ∈ (nodes i).cycle.support,
    v ∈ (nodes j).cycle.support →
    (v = (nodes i).inV ∨ v = (nodes i).outV) ∧ (v = (nodes j).inV ∨ v = (nodes j).outV)

namespace Chain

/-- Total vertex set of an $\ell$-chain `C`. -/
noncomputable def verts [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (C : Chain G l) : Finset V :=
  Finset.univ.biUnion fun i : Fin l ↦
    (C.nodes i).cycle.support.toFinset ∪
      (if hi : i.1 + 1 < l then (C.links i hi).support.toFinset else ∅)

/-- Membership characterization for `Chain.verts`. -/
theorem mem_verts_iff [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (C : Chain G l) {v : V} :
    v ∈ C.verts ↔ ∃ i : Fin l, v ∈ (C.nodes i).cycle.support ∨
      ∃ hi : i.1 + 1 < l, v ∈ (C.links i hi).support := by
  simp only [verts, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    List.mem_toFinset]
  constructor
  · rintro ⟨i, hi | hlk⟩
    · exact ⟨i, Or.inl hi⟩
    · by_cases hi' : i.1 + 1 < l
      · simp only [hi', ↓reduceDIte, List.mem_toFinset] at hlk; exact ⟨i, Or.inr ⟨hi', hlk⟩⟩
      · simp [hi'] at hlk
  · rintro ⟨i, hi | ⟨hi', hlk⟩⟩
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr (by simp [hi', hlk])⟩

end Chain

end WheelsAndChains

end Papers.arxiv_2301_07467
