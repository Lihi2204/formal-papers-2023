module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs,
   "Resource Augmentation Analysis of the Greedy Algorithm for the Online Transportation
   Problem", arXiv:2307.08832, https://arxiv.org/abs/2307.08832. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08832.ResponseGraph
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Response Trees, Tree Decomposition, Leaf Distance, and Weighted Tree Cost

This module formalizes Section 2.1 (Definitions 2.3–2.7 and the tree decomposition construction)
of Arndt, Ascher, and Pruhs (`arXiv:2307.08832`).

In a unit-capacity instance (`a_j = 1`, `c_j = k`) with injective adversary assignment `τ` and
`k`-valid online assignment `σ`, each response tree `T` is a rooted `k`-ary tree of requests
where every request `r_j` has unique child server `s_{τ(j)}`, every non-leaf server `s_{τ(j)}`
has `k` distinct child requests assigned to it by `σ`, and every leaf server `s_{τ(q)}` had an
unused online server available when any request `r_j ∈ T` arrived.

## Main definitions

* `Papers.arxiv_2307_08832.ResponseTree`: inductive rooted response tree of branching factor `k`.
* `Papers.arxiv_2307_08832.ResponseTree.IsValid`: validity of a response tree inside the
  response graph (distinct requests, online parent-child edges, and leaf availability).
* `Papers.arxiv_2307_08832.TreeDecomposition`: partition of the response graph into valid
  response trees (Definition 2.3).
* `Papers.arxiv_2307_08832.ResponseTree.optCost`: adversary cost `OPT(T)` (Definition 2.4).
* `Papers.arxiv_2307_08832.ResponseTree.onCost`: online cost `ON(T)` (Definition 2.5).
* `Papers.arxiv_2307_08832.ResponseTree.LeafPath`: root-to-leaf path in `T` with edge-weight
  sum `LeafPath.length`.
* `Papers.arxiv_2307_08832.ResponseTree.leafDist`: minimum tree distance `ld(r)` from root
  request to a leaf, together with `serverLeafDist` and `rootOnlineServerLeafDist`
  (Definition 2.6).
* `Papers.arxiv_2307_08832.ResponseTree.weightedTreeCost`: recursive weighted tree cost `W(r)`
  (Definition 2.7).
* `Papers.arxiv_2307_08832.ResponseTree.levelRequests`: adversary edges `D_ℓ` at adversary-edge
  depth `ℓ` from the root.

## Main results

* `Papers.arxiv_2307_08832.exists_treeDecomposition`: every unit-capacity response graph
  admits a valid tree decomposition.
* `Papers.arxiv_2307_08832.TreeDecomposition.edge_partition`: every edge of `G` either belongs
  to a unique response tree or is the online edge incident to the root of a unique tree, and not
  both.
* `Papers.arxiv_2307_08832.ResponseTree.leafDist_le_leafPath_length` and
  `Papers.arxiv_2307_08832.ResponseTree.exists_leafPath_length_eq`: equivalence between the
  recursive `leafDist` and minimum root-to-leaf path distance in `T`.
-/

public section

namespace Papers.arxiv_2307_08832

/-- A rooted response tree of branching factor `k` on requests `Fin n`.
Each node stores a request `r`; its implicit unique child in the response graph is its adversary
server `s_{τ(r)}`, which is either a leaf (`leaf r`) or an internal server with `k` child
response subtrees (`branch r children`). -/
inductive ResponseTree (k n : ℕ) : Type
  /-- Request `req` whose adversary server `s_{τ(req)}` is a leaf of the tree. -/
  | leaf (req : Fin n) : ResponseTree k n
  /-- Request `req` whose adversary server `s_{τ(req)}` has `k` child response subtrees. -/
  | branch (req : Fin n) (children : Fin k → ResponseTree k n) : ResponseTree k n

namespace ResponseTree

variable {k n m : ℕ}

/-- The root request of a response tree. -/
def root : ResponseTree k n → Fin n
  | .leaf r => r
  | .branch r _ => r

/-- Preorder list of all requests appearing in the response tree. -/
def requestList : ResponseTree k n → List (Fin n)
  | .leaf r => [r]
  | .branch r ch => r :: (List.finRange k).flatMap (fun p ↦ (ch p).requestList)

/-- Finset of all requests appearing in the response tree. -/
def requests (T : ResponseTree k n) : Finset (Fin n) :=
  T.requestList.toFinset

/-- List of all leaf requests (whose adversary servers are the leaves of the response tree). -/
def leafRequestList : ResponseTree k n → List (Fin n)
  | .leaf r => [r]
  | .branch _ ch => (List.finRange k).flatMap (fun p ↦ (ch p).leafRequestList)

/-- Finset of all leaf requests in the response tree. -/
def leafRequests (T : ResponseTree k n) : Finset (Fin n) :=
  T.leafRequestList.toFinset

/-- Preorder list of all request-rooted subtrees of the response tree. -/
def subtrees : ResponseTree k n → List (ResponseTree k n)
  | .leaf r => [.leaf r]
  | .branch r ch => .branch r ch :: (List.finRange k).flatMap (fun p ↦ (ch p).subtrees)

/-- Height of a response tree (measured in number of request-server levels: a single-request
leaf tree has height `1`, matching Section 2.2 of the paper). -/
def height : ResponseTree k n → ℕ
  | .leaf _ => 1
  | .branch _ ch => 1 + Finset.univ.sup (fun p : Fin k ↦ (ch p).height)

/-- Set of requests `r_j` in `T` such that the path from `T.root` to `s_{τ(j)}` passes through
exactly `ℓ` adversary edges (`D_ℓ` in Lemma `lm:recursive-formula`). -/
def levelRequests : ResponseTree k n → ℕ → Finset (Fin n)
  | .leaf r, 1 => {r}
  | .leaf _, _ => ∅
  | .branch _ _, 0 => ∅
  | .branch r _, 1 => {r}
  | .branch _ ch, ℓ + 2 => Finset.univ.biUnion (fun p : Fin k ↦ (ch p).levelRequests (ℓ + 1))

/-- Adversary edges contained in `T`: `(r_j, s_{τ(j)})` for each `r_j ∈ T`. -/
def optEdgeSet (T : ResponseTree k n) : Finset (RespEdge n) :=
  T.requests.image RespEdge.opt

/-- Online edges contained in `T`: `(s_{σ(j)}, r_j)` for each non-root request `r_j ∈ T`. -/
def onEdgeSet (T : ResponseTree k n) : Finset (RespEdge n) :=
  (T.requests.erase T.root).image RespEdge.on

/-- All edges of the response graph contained in `T`. -/
def edges (T : ResponseTree k n) : Finset (RespEdge n) :=
  T.optEdgeSet ∪ T.onEdgeSet

/-- Every non-leaf server `s_{τ(r)}` in `T` is connected to each child request `(ch p).root` by
an online edge of `G`, i.e., `σ (ch p).root = τ r`. -/
def HasValidParentEdges (τ σ : Fin n → Fin m) : ResponseTree k n → Prop
  | .leaf _ => True
  | .branch r ch => ∀ p : Fin k, σ (ch p).root = τ r ∧ (ch p).HasValidParentEdges τ σ

/-- A response tree `T` is valid for `(τ, σ)` if its requests are pairwise distinct (making it a
genuine simple rooted tree subgraph of `G`), its server-to-request edges are online edges of `G`,
and every leaf server `s_{τ(q)}` had an unused online server when every request `r_j ∈ T`
arrived. -/
def IsValid (τ σ : Fin n → Fin m) (T : ResponseTree k n) : Prop :=
  T.requestList.Nodup ∧
    T.HasValidParentEdges τ σ ∧
    ∀ j ∈ T.requests, ∀ q ∈ T.leafRequests, loadBefore σ (τ q) j < k

/-- Root belongs to `requestList`. -/
theorem root_mem_requestList (T : ResponseTree k n) : T.root ∈ T.requestList := by
  cases T <;> simp [root, requestList]

/-- Root belongs to `requests`. -/
theorem root_mem_requests (T : ResponseTree k n) : T.root ∈ T.requests :=
  List.mem_toFinset.mpr T.root_mem_requestList

/-- Membership in `requests` for a leaf tree. -/
@[simp]
theorem requests_leaf (r : Fin n) : (leaf (k := k) r).requests = {r} := by
  simp [requests, requestList]

/-- Membership in `requests` for a branch tree. -/
theorem requests_branch (r : Fin n) (ch : Fin k → ResponseTree k n) :
    (branch r ch).requests =
      insert r (Finset.univ.biUnion fun p : Fin k ↦ (ch p).requests) := by
  ext x
  simp [requests, requestList]

/-- Membership in `leafRequests` for a leaf tree. -/
@[simp]
theorem leafRequests_leaf (r : Fin n) : (leaf (k := k) r).leafRequests = {r} := by
  simp [leafRequests, leafRequestList]

/-- Membership in `leafRequests` for a branch tree. -/
theorem leafRequests_branch (r : Fin n) (ch : Fin k → ResponseTree k n) :
    (branch r ch).leafRequests =
      Finset.univ.biUnion (fun p : Fin k ↦ (ch p).leafRequests) := by
  ext x
  simp [leafRequests, leafRequestList]

/-- Every leaf request is a request in the tree. -/
theorem leafRequests_subset_requests (T : ResponseTree k n) : T.leafRequests ⊆ T.requests := by
  induction T with
  | leaf r => simp
  | branch r ch ih =>
    rw [leafRequests_branch, requests_branch]
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨p, _, hxp⟩
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ih p hxp⟩)

/-- Every response tree has height at least `1`. -/
theorem one_le_height (T : ResponseTree k n) : 1 ≤ T.height := by
  cases T <;> simp [height]

/-- Each child of a branch tree has strictly smaller height. -/
theorem height_lt_branch (r : Fin n) (ch : Fin k → ResponseTree k n) (p : Fin k) :
    (ch p).height < (branch r ch).height := by
  simp only [height]
  have hle : (ch p).height ≤ Finset.univ.sup (fun q : Fin k ↦ (ch q).height) :=
    Finset.le_sup (f := fun q : Fin k ↦ (ch q).height) (Finset.mem_univ p)
  omega

/-- Mapping `root` over `subtrees` recovers `requestList`. -/
theorem map_root_subtrees (T : ResponseTree k n) : T.subtrees.map root = T.requestList := by
  induction T with
  | leaf r => rfl
  | branch r ch ih =>
    simp only [subtrees, requestList, List.map_cons, root, List.map_flatMap, List.cons.injEq,
      true_and]
    congr 1
    funext p
    exact ih p

/-- `T` itself is a member of `T.subtrees`. -/
theorem self_mem_subtrees (T : ResponseTree k n) : T ∈ T.subtrees := by
  cases T <;> simp [subtrees]

/-- Any subtree `S ∈ T.subtrees` has `S.requests ⊆ T.requests`. -/
theorem requests_subset_of_mem_subtrees :
    ∀ {T S : ResponseTree k n}, S ∈ T.subtrees → S.requests ⊆ T.requests
  | .leaf r, S, hS => by
      simp only [subtrees, List.mem_singleton] at hS
      subst hS
      exact Finset.Subset.rfl
  | .branch r ch, S, hS => by
      simp only [subtrees, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hS
      rcases hS with rfl | ⟨p, hp⟩
      · exact Finset.Subset.rfl
      · intro x hx
        rw [requests_branch]
        exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, requests_subset_of_mem_subtrees hp hx⟩)

/-- Any subtree `S ∈ T.subtrees` has `S.leafRequests ⊆ T.leafRequests`. -/
theorem leafRequests_subset_of_mem_subtrees :
    ∀ {T S : ResponseTree k n}, S ∈ T.subtrees → S.leafRequests ⊆ T.leafRequests
  | .leaf r, S, hS => by
      simp only [subtrees, List.mem_singleton] at hS
      subst hS
      exact Finset.Subset.rfl
  | .branch r ch, S, hS => by
      simp only [subtrees, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hS
      rcases hS with rfl | ⟨p, hp⟩
      · exact Finset.Subset.rfl
      · intro x hx
        rw [leafRequests_branch]
        exact Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_univ _, leafRequests_subset_of_mem_subtrees hp hx⟩

/-- In a `Nodup` branch tree, the root is not in any child, each child is `Nodup`, and distinct
children have disjoint request sets. -/
theorem branch_nodup_decomp {r : Fin n} {ch : Fin k → ResponseTree k n}
    (hnd : (branch r ch).requestList.Nodup) :
    (∀ p : Fin k, r ∉ (ch p).requests) ∧
    (∀ p : Fin k, (ch p).requestList.Nodup) ∧
    (∀ p₁ p₂ : Fin k, p₁ ≠ p₂ → Disjoint (ch p₁).requests (ch p₂).requests) := by
  rw [requestList, List.nodup_cons] at hnd
  rcases hnd with ⟨hr_not, hflat⟩
  have hdisj := List.nodup_flatMap.mp hflat
  refine ⟨?_, ?_, ?_⟩
  · intro p hrp
    exact hr_not (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, List.mem_toFinset.mp hrp⟩)
  · intro p
    exact hdisj.1 p (List.mem_finRange p)
  · intro p₁ p₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hdisj_list : List.Disjoint (ch p₁).requestList (ch p₂).requestList := by
      have hpw := hdisj.2
      rw [List.pairwise_iff_getElem] at hpw
      have hfr := List.nodup_finRange k
      by_cases hlt : p₁.1 < p₂.1
      · have h1 : (List.finRange k)[p₁.1]'(by simp) = p₁ := by simp
        have h2 : (List.finRange k)[p₂.1]'(by simp) = p₂ := by simp
        have hd := hpw p₁.1 p₂.1 (by simp) (by simp) hlt
        rwa [h1, h2] at hd
      · have hgt : p₂.1 < p₁.1 :=
          lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h ↦ hne (Fin.ext h.symm))
        have h1 : (List.finRange k)[p₁.1]'(by simp) = p₁ := by simp
        have h2 : (List.finRange k)[p₂.1]'(by simp) = p₂ := by simp
        have hd := hpw p₂.1 p₁.1 (by simp) (by simp) hgt
        rw [h1, h2] at hd
        exact hd.symm
    exact hdisj_list (List.mem_toFinset.mp hx₁) (List.mem_toFinset.mp hx₂)

/-- Every child of a valid branch tree is itself valid. -/
theorem IsValid.child {τ σ : Fin n → Fin m} {r : Fin n} {ch : Fin k → ResponseTree k n}
    (hv : (branch r ch).IsValid τ σ) (p : Fin k) : (ch p).IsValid τ σ := by
  have hdec := branch_nodup_decomp hv.1
  refine ⟨hdec.2.1 p, (hv.2.1 p).2, fun j hj q hq ↦ ?_⟩
  refine hv.2.2 j ?_ q ?_
  · rw [requests_branch]
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hj⟩)
  · rw [leafRequests_branch]
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hq⟩

/-- Every subtree of a valid response tree is valid. -/
theorem IsValid.of_mem_subtrees {τ σ : Fin n → Fin m} :
    ∀ {T S : ResponseTree k n}, T.IsValid τ σ → S ∈ T.subtrees → S.IsValid τ σ
  | .leaf _, S, hv, hS => by
      simp only [subtrees, List.mem_singleton] at hS
      rwa [hS]
  | .branch r ch, S, hv, hS => by
      simp only [subtrees, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hS
      rcases hS with rfl | ⟨p, hp⟩
      · exact hv
      · exact IsValid.of_mem_subtrees (hv.child p) hp

/-- Every request in `T` is the root of some subtree of `T`. -/
theorem exists_subtree_root_eq (T : ResponseTree k n) {r : Fin n} (hr : r ∈ T.requests) :
    ∃ S ∈ T.subtrees, S.root = r := by
  have hmem : r ∈ T.subtrees.map root := by
    rw [T.map_root_subtrees]
    exact List.mem_toFinset.mp hr
  exact List.mem_map.mp hmem

/-- In a `Nodup` response tree, subtrees are uniquely determined by their root request. -/
theorem subtree_eq_of_root_eq :
    ∀ {T S₁ S₂ : ResponseTree k n}, T.requestList.Nodup →
      S₁ ∈ T.subtrees → S₂ ∈ T.subtrees → S₁.root = S₂.root → S₁ = S₂
  | .leaf _, S₁, S₂, _, h₁, h₂, _ => by
      simp only [subtrees, List.mem_singleton] at h₁ h₂
      exact h₁.trans h₂.symm
  | .branch r ch, S₁, S₂, hnd, h₁, h₂, hroot => by
      have hdec := branch_nodup_decomp hnd
      simp only [subtrees, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at h₁ h₂
      rcases h₁ with rfl | ⟨p₁, hp₁⟩ <;> rcases h₂ with rfl | ⟨p₂, hp₂⟩
      · rfl
      · exfalso
        have hr : r ∈ (ch p₂).requests := by
          have : S₂.root ∈ (ch p₂).requests :=
            requests_subset_of_mem_subtrees hp₂ S₂.root_mem_requests
          rwa [← hroot] at this
        exact hdec.1 p₂ hr
      · exfalso
        have hr : r ∈ (ch p₁).requests := by
          have : S₁.root ∈ (ch p₁).requests :=
            requests_subset_of_mem_subtrees hp₁ S₁.root_mem_requests
          rwa [hroot] at this
        exact hdec.1 p₁ hr
      · have hp : p₁ = p₂ := by
          by_contra hne
          have h1 : S₁.root ∈ (ch p₁).requests :=
            requests_subset_of_mem_subtrees hp₁ S₁.root_mem_requests
          have h2 : S₁.root ∈ (ch p₂).requests := by
            rw [hroot]
            exact requests_subset_of_mem_subtrees hp₂ S₂.root_mem_requests
          exact Finset.disjoint_left.mp (hdec.2.2 p₁ p₂ hne) h1 h2
        subst hp
        exact subtree_eq_of_root_eq (hdec.2.1 p₁) hp₁ hp₂ hroot

/-- The unique subtree `T(r_j)` of `T` rooted at a request `r_j ∈ T.requests`. -/
noncomputable def subtreeAt (T : ResponseTree k n) (r : Fin n) (hr : r ∈ T.requests) :
    ResponseTree k n :=
  Classical.choose (T.exists_subtree_root_eq hr)

/-- `T.subtreeAt r hr` is a member of `T.subtrees`. -/
theorem subtreeAt_mem_subtrees (T : ResponseTree k n) {r : Fin n} (hr : r ∈ T.requests) :
    T.subtreeAt r hr ∈ T.subtrees :=
  (Classical.choose_spec (T.exists_subtree_root_eq hr)).1

/-- The root of `T.subtreeAt r hr` is `r`. -/
theorem subtreeAt_root (T : ResponseTree k n) {r : Fin n} (hr : r ∈ T.requests) :
    (T.subtreeAt r hr).root = r :=
  (Classical.choose_spec (T.exists_subtree_root_eq hr)).2

/-- In a `Nodup` response tree, any subtree `S ∈ T.subtrees` equals `T.subtreeAt S.root _`. -/
theorem subtreeAt_eq_of_mem {T S : ResponseTree k n} (hnd : T.requestList.Nodup)
    (hS : S ∈ T.subtrees) (hr : S.root ∈ T.requests) :
    T.subtreeAt S.root hr = S :=
  subtree_eq_of_root_eq hnd (T.subtreeAt_mem_subtrees hr) hS (T.subtreeAt_root hr)

/-- Every `T.subtreeAt r hr` of a valid tree `T` is valid. -/
theorem IsValid.subtreeAt {τ σ : Fin n → Fin m} {T : ResponseTree k n}
    (hv : T.IsValid τ σ) {r : Fin n} (hr : r ∈ T.requests) :
    (T.subtreeAt r hr).IsValid τ σ :=
  hv.of_mem_subtrees (T.subtreeAt_mem_subtrees hr)

/-- `levelRequests T 0 = ∅` for every response tree. -/
@[simp]
theorem levelRequests_zero (T : ResponseTree k n) : T.levelRequests 0 = ∅ := by
  cases T <;> rfl

/-- `levelRequests T 1 = {T.root}` for every response tree. -/
@[simp]
theorem levelRequests_one (T : ResponseTree k n) : T.levelRequests 1 = {T.root} := by
  cases T <;> rfl

/-- `levelRequests` of a leaf tree at level `ℓ + 2` is empty. -/
@[simp]
theorem levelRequests_leaf_add_two (r : Fin n) (ℓ : ℕ) :
    (leaf (k := k) r).levelRequests (ℓ + 2) = ∅ := by
  rfl

/-- `levelRequests` of a branch tree at level `ℓ + 2` is the union of children at level `ℓ + 1`. -/
theorem levelRequests_branch_add_two (r : Fin n) (ch : Fin k → ResponseTree k n) (ℓ : ℕ) :
    (branch r ch).levelRequests (ℓ + 2) =
      Finset.univ.biUnion (fun p : Fin k ↦ (ch p).levelRequests (ℓ + 1)) := by
  rfl

/-- Root of a leaf tree. -/
@[simp]
theorem root_leaf (r : Fin n) : (leaf (k := k) r).root = r := by rfl

/-- Root of a branch tree. -/
@[simp]
theorem root_branch (r : Fin n) (ch : Fin k → ResponseTree k n) : (branch r ch).root = r := by rfl

/-- Height of a leaf tree is `1`. -/
@[simp]
theorem height_leaf (r : Fin n) : (leaf (k := k) r).height = 1 := by rfl

/-- Height of a branch tree is `1 + sup_p (ch p).height`. -/
theorem height_branch (r : Fin n) (ch : Fin k → ResponseTree k n) :
    (branch r ch).height = 1 + Finset.univ.sup (fun p : Fin k ↦ (ch p).height) := by
  rfl

/-- Preorder request list of a leaf tree. -/
@[simp]
theorem requestList_leaf (r : Fin n) : (leaf (k := k) r).requestList = [r] := by rfl

/-- Preorder request list of a branch tree. -/
theorem requestList_branch (r : Fin n) (ch : Fin k → ResponseTree k n) :
    (branch r ch).requestList = r :: (List.finRange k).flatMap (fun p ↦ (ch p).requestList) := by
  rfl

/-- Subtrees list of a leaf tree. -/
@[simp]
theorem subtrees_leaf (r : Fin n) : (leaf (k := k) r).subtrees = [leaf r] := by rfl

/-- Subtrees list of a branch tree. -/
theorem subtrees_branch (r : Fin n) (ch : Fin k → ResponseTree k n) :
    (branch r ch).subtrees =
      branch r ch :: (List.finRange k).flatMap (fun p ↦ (ch p).subtrees) := by
  rfl

/-- Characterization of `IsValid` for a response tree. -/
theorem isValid_iff {τ σ : Fin n → Fin m} (T : ResponseTree k n) :
    T.IsValid τ σ ↔
      T.requestList.Nodup ∧ T.HasValidParentEdges τ σ ∧
        ∀ j ∈ T.requests, ∀ q ∈ T.leafRequests, loadBefore σ (τ q) j < k := by
  rfl

/-- Every leaf tree trivially satisfies `HasValidParentEdges`. -/
theorem hasValidParentEdges_leaf {τ σ : Fin n → Fin m} (r : Fin n) :
    (leaf (k := k) r).HasValidParentEdges τ σ := by
  trivial

/-- Characterization of `HasValidParentEdges` on a branch tree. -/
theorem hasValidParentEdges_branch {τ σ : Fin n → Fin m} (r : Fin n)
    (ch : Fin k → ResponseTree k n) :
    (branch r ch).HasValidParentEdges τ σ ↔
      ∀ p : Fin k, σ (ch p).root = τ r ∧ (ch p).HasValidParentEdges τ σ := by
  rfl

/-- Above the height of `T`, `levelRequests T ℓ` is empty. -/
theorem levelRequests_eq_empty_of_gt_height :
    ∀ (T : ResponseTree k n) {ℓ : ℕ}, T.height < ℓ → T.levelRequests ℓ = ∅
  | .leaf _, 0, h => by simp [height] at h
  | .leaf _, 1, h => by simp [height] at h
  | .leaf _, _ + 2, _ => rfl
  | .branch _ _, 0, h => by simp [height] at h
  | .branch _ _, 1, h => by simp [height] at h
  | .branch r ch, ℓ + 2, h => by
      ext x
      simp only [levelRequests, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists]
      intro p hxp
      have hlt := height_lt_branch r ch p
      have hempty := levelRequests_eq_empty_of_gt_height (ch p) (by omega : (ch p).height < ℓ + 1)
      rw [hempty] at hxp
      exact Finset.notMem_empty _ hxp

/-- Every element of `levelRequests T ℓ` belongs to `T.requests`. -/
theorem levelRequests_subset_requests :
    ∀ (T : ResponseTree k n) (ℓ : ℕ), T.levelRequests ℓ ⊆ T.requests
  | .leaf r, 0 => by simp
  | .leaf r, 1 => by simp
  | .leaf r, _ + 2 => by simp
  | .branch r ch, 0 => by simp
  | .branch r ch, 1 => by
      intro x hx
      simp only [levelRequests_one, root_branch, Finset.mem_singleton] at hx
      rw [hx]
      exact (branch r ch).root_mem_requests
  | .branch r ch, ℓ + 2 => by
      intro x hx
      simp only [levelRequests, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨p, hxp⟩
      rw [requests_branch]
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, levelRequests_subset_requests (ch p) _ hxp⟩)

/-- Distinct levels `ℓ₁ ≠ ℓ₂` in a `Nodup` response tree are disjoint. -/
theorem levelRequests_disjoint :
    ∀ {T : ResponseTree k n}, T.requestList.Nodup →
      ∀ {ℓ₁ ℓ₂ : ℕ}, ℓ₁ ≠ ℓ₂ → Disjoint (T.levelRequests ℓ₁) (T.levelRequests ℓ₂)
  | .leaf r, _, ℓ₁, ℓ₂, hne => by
      rcases ℓ₁ with _ | _ | ℓ₁ <;> rcases ℓ₂ with _ | _ | ℓ₂ <;> simp at hne ⊢
  | .branch r ch, hnd, ℓ₁, ℓ₂, hne => by
      have hdec := branch_nodup_decomp hnd
      rcases ℓ₁ with _ | _ | ℓ₁ <;> rcases ℓ₂ with _ | _ | ℓ₂
      · exact absurd rfl hne
      · simp
      · simp
      · simp
      · exact absurd rfl hne
      · rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [levelRequests, Finset.mem_singleton] at hx₁
        subst hx₁
        simp only [levelRequests, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx₂
        rcases hx₂ with ⟨p, hp⟩
        exact hdec.1 p (levelRequests_subset_requests (ch p) _ hp)
      · simp
      · rw [Finset.disjoint_right]
        intro x hx₂ hx₁
        simp only [levelRequests, Finset.mem_singleton] at hx₂
        subst hx₂
        simp only [levelRequests, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx₁
        rcases hx₁ with ⟨p, hp⟩
        exact hdec.1 p (levelRequests_subset_requests (ch p) _ hp)
      · rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [levelRequests, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx₁ hx₂
        rcases hx₁ with ⟨p₁, hp₁⟩
        rcases hx₂ with ⟨p₂, hp₂⟩
        by_cases hp : p₁ = p₂
        · subst hp
          have hne' : ℓ₁ + 1 ≠ ℓ₂ + 1 := by omega
          exact Finset.disjoint_left.mp
            (levelRequests_disjoint (hdec.2.1 p₁) hne') hp₁ hp₂
        · exact Finset.disjoint_left.mp (hdec.2.2 p₁ p₂ hp)
            (levelRequests_subset_requests (ch p₁) _ hp₁)
            (levelRequests_subset_requests (ch p₂) _ hp₂)

/-- The levels `1 ≤ ℓ ≤ T.height` cover `T.requests`. -/
theorem biUnion_levelRequests (T : ResponseTree k n) :
    (Finset.Icc 1 T.height).biUnion (fun ℓ ↦ T.levelRequests ℓ) = T.requests := by
  induction T with
  | leaf r =>
    ext x
    simp [height]
  | branch r ch ih =>
    ext x
    rw [requests_branch, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro ⟨ℓ, hℓ, hx⟩
      rcases ℓ with _ | _ | ℓ
      · simp at hℓ
      · change x ∈ (branch r ch).levelRequests 1 at hx
        simp only [levelRequests_one, root_branch, Finset.mem_singleton] at hx
        exact Or.inl hx
      · simp only [levelRequests, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨p, hp⟩
        exact Or.inr ⟨p, Finset.mem_univ _, levelRequests_subset_requests (ch p) _ hp⟩
    · rintro (rfl | ⟨p, _, hx⟩)
      · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_height _⟩, by simp⟩
      · rw [← ih p] at hx
        rcases Finset.mem_biUnion.mp hx with ⟨ℓ, hℓ, hxl⟩
        rcases Finset.mem_Icc.mp hℓ with ⟨h1, h2⟩
        obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le' h1
        have hlt := height_lt_branch r ch p
        refine ⟨ℓ' + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        simp only [levelRequests, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨p, hxl⟩

section Metric

variable {M : Type*} [PseudoMetricSpace M]

/-- Adversary cost `OPT(T)` of a response tree `T` (Definition 2.4):
sum of `d(r_j, s_{τ(j)})` over all adversary edges `(r_j, s_{τ(j)}) ∈ T`. -/
def optCost (I : TransportationInstance M) (τ : Fin I.numRequests → Fin I.numServers)
    (T : ResponseTree k I.numRequests) : ℝ :=
  ∑ j ∈ T.requests, dist (I.reqLoc j) (I.serverLoc (τ j))

/-- Explicit sum formula for `ResponseTree.optCost`. -/
theorem optCost_eq_sum (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) (T : ResponseTree k I.numRequests) :
    T.optCost I τ = ∑ j ∈ T.requests, dist (I.reqLoc j) (I.serverLoc (τ j)) := by
  rfl

/-- Online cost `ON(T)` of a response tree `T` (Definition 2.5):
sum of `d(s_{σ(j)}, r_j)` over all requests `r_j ∈ T` (accounting for all online edges inside
`T` together with the online edge incident to `T.root`). -/
def onCost (I : TransportationInstance M) (σ : Fin I.numRequests → Fin I.numServers)
    (T : ResponseTree k I.numRequests) : ℝ :=
  ∑ j ∈ T.requests, dist (I.serverLoc (σ j)) (I.reqLoc j)

/-- Explicit sum formula for `ResponseTree.onCost`. -/
theorem onCost_eq_sum (I : TransportationInstance M)
    (σ : Fin I.numRequests → Fin I.numServers) (T : ResponseTree k I.numRequests) :
    T.onCost I σ = ∑ j ∈ T.requests, dist (I.serverLoc (σ j)) (I.reqLoc j) := by
  rfl

/-- A downward path from the root request of a response tree `T` to a leaf server of `T`. -/
inductive LeafPath : ResponseTree k n → Type
  /-- Single adversary edge `(r, s_{τ(r)})` at a leaf tree. -/
  | here (r : Fin n) : LeafPath (.leaf r)
  /-- Descend from `r` through `s_{τ(r)}` to child `p` and continue along `tail`. -/
  | step {r : Fin n} {ch : Fin k → ResponseTree k n} (p : Fin k) (tail : LeafPath (ch p)) :
      LeafPath (.branch r ch)

/-- The leaf request whose adversary server is the endpoint of a root-to-leaf path. -/
def LeafPath.targetLeaf : ∀ {T : ResponseTree k n}, LeafPath T → Fin n
  | _, .here r => r
  | _, .step _ tail => tail.targetLeaf

/-- Every root-to-leaf path terminates at a member of `T.leafRequests`. -/
theorem LeafPath.targetLeaf_mem :
    ∀ {T : ResponseTree k n} (path : LeafPath T), path.targetLeaf ∈ T.leafRequests
  | _, .here r => by simp [targetLeaf]
  | _, .step p tail => by
      rw [leafRequests_branch]
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, tail.targetLeaf_mem⟩

/-- Length (sum of tree edge weights) of a root-to-leaf path in `T`. -/
def LeafPath.length (I : TransportationInstance M) (τ : Fin I.numRequests → Fin I.numServers) :
    ∀ {T : ResponseTree k I.numRequests}, LeafPath T → ℝ
  | _, .here r => dist (I.reqLoc r) (I.serverLoc (τ r))
  | _, .step (r := r) (ch := ch) p tail =>
      dist (I.reqLoc r) (I.serverLoc (τ r)) +
        dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) +
        tail.length I τ

/-- By the metric triangle inequality, the metric distance from `T.root` to the leaf server of
any root-to-leaf path is at most the path's length in `T`. -/
theorem LeafPath.metric_dist_le (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) :
    ∀ {T : ResponseTree k I.numRequests} (path : LeafPath T),
      dist (I.reqLoc T.root) (I.serverLoc (τ path.targetLeaf)) ≤ path.length I τ
  | _, .here r => le_rfl
  | _, .step (r := r) (ch := ch) p tail => by
      have ih := tail.metric_dist_le I τ
      have h1 : dist (I.reqLoc r) (I.serverLoc (τ tail.targetLeaf)) ≤
          dist (I.reqLoc r) (I.serverLoc (τ r)) +
            dist (I.serverLoc (τ r)) (I.serverLoc (τ tail.targetLeaf)) :=
        dist_triangle _ _ _
      have h2 : dist (I.serverLoc (τ r)) (I.serverLoc (τ tail.targetLeaf)) ≤
          dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) +
            dist (I.reqLoc (ch p).root) (I.serverLoc (τ tail.targetLeaf)) :=
        dist_triangle _ _ _
      simp only [root_branch, LeafPath.targetLeaf, LeafPath.length]
      linarith

/-- Leaf distance `ld(T.root)` of the root request of `T` (Definition 2.6): minimum tree-path
distance in `T` from `T.root` to a leaf server of `T`. -/
def leafDist (hk : 0 < k) (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) : ResponseTree k I.numRequests → ℝ
  | .leaf r => dist (I.reqLoc r) (I.serverLoc (τ r))
  | .branch r ch =>
      dist (I.reqLoc r) (I.serverLoc (τ r)) +
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          (fun p : Fin k ↦
            dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) + leafDist hk I τ (ch p))

/-- Leaf distance of a leaf tree equals `d(r, s_{τ(r)})`. -/
@[simp]
theorem leafDist_leaf (hk : 0 < k) (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) (r : Fin I.numRequests) :
    (leaf (k := k) r).leafDist hk I τ = dist (I.reqLoc r) (I.serverLoc (τ r)) := by
  rfl

/-- Recursive equation for `leafDist` at a branch tree. -/
theorem leafDist_branch (hk : 0 < k) (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) (r : Fin I.numRequests)
    (ch : Fin k → ResponseTree k I.numRequests) :
    (branch r ch).leafDist hk I τ =
      dist (I.reqLoc r) (I.serverLoc (τ r)) +
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          (fun p : Fin k ↦
            dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) + (ch p).leafDist hk I τ) := by
  rfl

/-- Leaf distance `ld(s_{τ(T.root)})` of the root request's adversary server in `T`
(Definition 2.6). -/
def serverLeafDist (hk : 0 < k) (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) : ResponseTree k I.numRequests → ℝ
  | .leaf _ => 0
  | .branch r ch =>
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        (fun p : Fin k ↦
          dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) + leafDist hk I τ (ch p))

/-- Leaf distance `ld(s_{σ(r_i)}) = d(s_{σ(r_i)}, r_i) + ld(r_i)` of the root's online server
(Definition 2.6). -/
def rootOnlineServerLeafDist (hk : 0 < k) (I : TransportationInstance M)
    (τ σ : Fin I.numRequests → Fin I.numServers) (T : ResponseTree k I.numRequests) : ℝ :=
  dist (I.serverLoc (σ T.root)) (I.reqLoc T.root) + T.leafDist hk I τ

/-- Leaf distance `ld(r_j)` of an arbitrary request `r_j ∈ T.requests` in `T`. -/
noncomputable def leafDistAt (hk : 0 < k) (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) (T : ResponseTree k I.numRequests)
    (r : Fin I.numRequests) (hr : r ∈ T.requests) : ℝ :=
  (T.subtreeAt r hr).leafDist hk I τ

/-- `leafDistAt` equals `leafDist` on `T.subtreeAt r hr`. -/
theorem leafDistAt_eq_subtreeAt (hk : 0 < k) (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) (T : ResponseTree k I.numRequests)
    {r : Fin I.numRequests} (hr : r ∈ T.requests) :
    T.leafDistAt hk I τ r hr = (T.subtreeAt r hr).leafDist hk I τ := by
  rfl

/-- `leafDist` is a lower bound on the tree distance of every root-to-leaf path in `T`. -/
theorem leafDist_le_leafPath_length (hk : 0 < k) (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) :
    ∀ {T : ResponseTree k I.numRequests} (path : LeafPath T),
      T.leafDist hk I τ ≤ path.length I τ
  | _, .here r => by simp [leafDist, LeafPath.length]
  | _, .step (r := r) (ch := ch) p tail => by
      have ih := leafDist_le_leafPath_length hk I τ tail
      have hinf :
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
            (fun q : Fin k ↦
              dist (I.serverLoc (τ r)) (I.reqLoc (ch q).root) + (ch q).leafDist hk I τ) ≤
          dist (I.serverLoc (τ r)) (I.reqLoc (ch p).root) + (ch p).leafDist hk I τ :=
        Finset.inf'_le _ (Finset.mem_univ p)
      simp only [leafDist, LeafPath.length]
      linarith

/-- There exists a root-to-leaf path in `T` attaining `T.leafDist`. -/
theorem exists_leafPath_length_eq (hk : 0 < k) (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) :
    ∀ (T : ResponseTree k I.numRequests),
      ∃ path : LeafPath T, path.length I τ = T.leafDist hk I τ
  | .leaf r => ⟨.here r, by simp [LeafPath.length, leafDist]⟩
  | .branch r ch => by
      have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
      obtain ⟨p, _, hp_eq⟩ := Finset.exists_mem_eq_inf' hne
        (fun q : Fin k ↦
          dist (I.serverLoc (τ r)) (I.reqLoc (ch q).root) + (ch q).leafDist hk I τ)
      obtain ⟨tail, htail⟩ := exists_leafPath_length_eq hk I τ (ch p)
      refine ⟨.step p tail, ?_⟩
      simp only [LeafPath.length, leafDist, htail, hp_eq, add_assoc]

/-- Weighted tree cost `W(T.root)` of a response tree `T` (Definition 2.7):
`W(r) = d(r, s_{τ(r)})` at a leaf, and
`W(r) = d(r, s_{τ(r)}) + (2 / k) * ∑_{h=1}^k W(r_{δ(h)})` at an internal node. -/
noncomputable def weightedTreeCost (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) : ResponseTree k I.numRequests → ℝ
  | .leaf r => dist (I.reqLoc r) (I.serverLoc (τ r))
  | .branch r ch =>
      dist (I.reqLoc r) (I.serverLoc (τ r)) +
        (2 / (k : ℝ)) * ∑ p : Fin k, weightedTreeCost I τ (ch p)

/-- Weighted tree cost of a leaf tree equals `d(r, s_{τ(r)})`. -/
@[simp]
theorem weightedTreeCost_leaf (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) (r : Fin I.numRequests) :
    (leaf (k := k) r).weightedTreeCost I τ = dist (I.reqLoc r) (I.serverLoc (τ r)) := by
  rfl

/-- Recursive equation for `weightedTreeCost` at a branch tree. -/
theorem weightedTreeCost_branch (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) (r : Fin I.numRequests)
    (ch : Fin k → ResponseTree k I.numRequests) :
    (branch r ch).weightedTreeCost I τ =
      dist (I.reqLoc r) (I.serverLoc (τ r)) +
        (2 / (k : ℝ)) * ∑ p : Fin k, (ch p).weightedTreeCost I τ := by
  rfl

/-- Weighted tree cost `W(r_j)` of an arbitrary request `r_j ∈ T.requests` in `T`. -/
noncomputable def weightedTreeCostAt (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) (T : ResponseTree k I.numRequests)
    (r : Fin I.numRequests) (hr : r ∈ T.requests) : ℝ :=
  (T.subtreeAt r hr).weightedTreeCost I τ

/-- `weightedTreeCostAt` equals `weightedTreeCost` on `T.subtreeAt r hr`. -/
theorem weightedTreeCostAt_eq_subtreeAt (I : TransportationInstance M)
    (τ : Fin I.numRequests → Fin I.numServers) (T : ResponseTree k I.numRequests)
    {r : Fin I.numRequests} (hr : r ∈ T.requests) :
    T.weightedTreeCostAt I τ r hr = (T.subtreeAt r hr).weightedTreeCost I τ := by
  rfl

end Metric

end ResponseTree

/-- A tree decomposition of the unit-capacity response graph `G` (Definition 2.3): a collection
of valid response trees whose request sets partition `Fin n`. -/
structure TreeDecomposition {m n : ℕ} (k : ℕ) (τ σ : Fin n → Fin m) where
  /-- The list of response trees in the decomposition. -/
  trees : List (ResponseTree k n)
  /-- Every tree in the decomposition is a valid response tree. -/
  valid : ∀ T ∈ trees, T.IsValid τ σ
  /-- Distinct trees in the decomposition have disjoint request sets. -/
  pairwise_disjoint : trees.Pairwise (fun T₁ T₂ ↦ Disjoint T₁.requests T₂.requests)
  /-- Every request belongs to some tree in the decomposition. -/
  cover : ∀ r : Fin n, ∃ T ∈ trees, r ∈ T.requests

namespace TreeDecomposition

variable {m n k : ℕ} {τ σ : Fin n → Fin m}

/-- Every request belongs to a unique tree in the decomposition (by list index). -/
theorem existsUnique_tree_mem (D : TreeDecomposition k τ σ) (r : Fin n) :
    ∃! idx : Fin D.trees.length, r ∈ D.trees[idx.1].requests := by
  rcases D.cover r with ⟨T, hT, hr⟩
  obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hT
  refine ⟨⟨idx, hidx_lt⟩, hr, ?_⟩
  rintro ⟨j, hj_lt⟩ hrj
  by_contra hne
  have hne_val : j ≠ idx := fun h ↦ hne (Fin.ext h)
  have hpw := List.pairwise_iff_getElem.mp D.pairwise_disjoint
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · exact Finset.disjoint_left.mp (hpw j idx hj_lt hidx_lt hlt) hrj hr
  · exact Finset.disjoint_left.mp (hpw idx j hidx_lt hj_lt hgt) hr hrj

/-- Edge partition property of Definition 2.3: every edge `e` of the response graph `G` is
either contained in a unique response tree `T` of the decomposition, or is the online edge
incident to the root of a unique response tree `T`, and never both. -/
theorem edge_partition (D : TreeDecomposition k τ σ) (e : RespEdge n) :
    ((∃! idx : Fin D.trees.length, e ∈ D.trees[idx.1].edges) ∧
      (∀ idx : Fin D.trees.length, e ≠ RespEdge.on D.trees[idx.1].root)) ∨
    ((∃! idx : Fin D.trees.length, e = RespEdge.on D.trees[idx.1].root) ∧
      (∀ idx : Fin D.trees.length, e ∉ D.trees[idx.1].edges)) := by
  cases e with
  | opt r =>
    left
    rcases D.existsUnique_tree_mem r with ⟨idx, hr, huniq⟩
    refine ⟨⟨idx, ?_, ?_⟩, fun j heq ↦ by cases heq⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
    · intro j hj
      simp only [ResponseTree.edges, ResponseTree.optEdgeSet, ResponseTree.onEdgeSet,
        Finset.mem_union, Finset.mem_image] at hj
      rcases hj with ⟨r', hr', heq⟩ | ⟨r', _, heq⟩
      · cases heq
        exact huniq j hr'
      · cases heq
  | on r =>
    rcases D.existsUnique_tree_mem r with ⟨idx, hr, huniq⟩
    by_cases hroot : r = D.trees[idx.1].root
    · right
      refine ⟨⟨idx, congrArg RespEdge.on hroot, ?_⟩, ?_⟩
      · intro j heq
        cases heq
        exact huniq j D.trees[j.1].root_mem_requests
      · intro j hj
        simp only [ResponseTree.edges, ResponseTree.optEdgeSet, ResponseTree.onEdgeSet,
          Finset.mem_union, Finset.mem_image] at hj
        rcases hj with ⟨r', _, heq⟩ | ⟨r', hr', heq⟩
        · cases heq
        · cases heq
          rcases Finset.mem_erase.mp hr' with ⟨hne, hmem⟩
          have hj_eq : j = idx := huniq j hmem
          subst hj_eq
          exact hne hroot
    · left
      refine ⟨⟨idx, ?_, ?_⟩, ?_⟩
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hroot, hr⟩, rfl⟩)
      · intro j hj
        simp only [ResponseTree.edges, ResponseTree.optEdgeSet, ResponseTree.onEdgeSet,
          Finset.mem_union, Finset.mem_image] at hj
        rcases hj with ⟨r', _, heq⟩ | ⟨r', hr', heq⟩
        · cases heq
        · cases heq
          exact huniq j (Finset.mem_of_mem_erase hr')
      · intro j heq
        cases heq
        have hj_eq : j = idx := huniq j D.trees[j.1].root_mem_requests
        subst hj_eq
        exact hroot rfl

/-- Summing any function over all requests across the trees of a decomposition equals the full
sum over `Fin n`. -/
theorem sum_trees_eq_univ (D : TreeDecomposition k τ σ) (f : Fin n → ℝ) :
    (D.trees.map fun T ↦ ∑ r ∈ T.requests, f r).sum = ∑ r : Fin n, f r := by
  have haux :
      ∀ (L : List (ResponseTree k n)),
        L.Pairwise (fun T₁ T₂ ↦ Disjoint T₁.requests T₂.requests) →
        (L.map fun T ↦ ∑ r ∈ T.requests, f r).sum =
          ∑ r ∈ L.foldr (fun T acc ↦ T.requests ∪ acc) ∅, f r := by
    intro L
    induction L with
    | nil =>
      intro _
      simp
    | cons T rest ih =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      have hdisj : Disjoint T.requests (rest.foldr (fun T' acc ↦ T'.requests ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro r hr hmem
        have : ∃ T' ∈ rest, r ∈ T'.requests := by
          clear hpw ih hr
          induction rest with
          | nil => simp at hmem
          | cons T' rest' ih' =>
            simp only [List.foldr_cons, Finset.mem_union] at hmem
            rcases hmem with hT' | hrest'
            · exact ⟨T', List.mem_cons_self, hT'⟩
            · rcases ih' hrest' with ⟨T'', hmem'', hr''⟩
              exact ⟨T'', List.mem_cons_of_mem _ hmem'', hr''⟩
        rcases this with ⟨T', hT', hr'⟩
        exact Finset.disjoint_left.mp (hpw.1 T' hT') hr hr'
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [ih hpw.2, Finset.sum_union hdisj]
  rw [haux D.trees D.pairwise_disjoint]
  congr 1
  ext r
  simp only [Finset.mem_univ, iff_true]
  rcases D.cover r with ⟨T, hT, hr⟩
  generalize D.trees = L at hT
  induction L with
  | nil => cases hT
  | cons T' rest ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hT with rfl | hrest
    · exact Or.inl hr
    · exact Or.inr (ih hrest)

/-- Total adversary cost across all response trees in a decomposition equals `I.cost τ`. -/
theorem sum_optCost {M : Type*} [PseudoMetricSpace M] (I : TransportationInstance M)
    {τ σ : Fin I.numRequests → Fin I.numServers} (D : TreeDecomposition k τ σ) :
    (D.trees.map fun T ↦ T.optCost I τ).sum = I.cost τ := by
  have h := D.sum_trees_eq_univ (fun r ↦ dist (I.reqLoc r) (I.serverLoc (τ r)))
  rw [I.cost_eq_sum]
  simpa [ResponseTree.optCost_eq_sum, dist_comm] using h

/-- Total online cost across all response trees in a decomposition equals `I.cost σ`. -/
theorem sum_onCost {M : Type*} [PseudoMetricSpace M] (I : TransportationInstance M)
    {τ σ : Fin I.numRequests → Fin I.numServers} (D : TreeDecomposition k τ σ) :
    (D.trees.map fun T ↦ T.onCost I σ).sum = I.cost σ := by
  rw [I.cost_eq_sum]
  simpa [ResponseTree.onCost_eq_sum] using
    D.sum_trees_eq_univ (fun r ↦ dist (I.serverLoc (σ r)) (I.reqLoc r))

end TreeDecomposition

/-! ### Constructive Existence of a Valid Tree Decomposition -/

section TreeConstruction

variable {m n : ℕ}

private def childrenOf (σ : Fin n → Fin m) (avail : Finset (Fin n)) (s : Fin m) :
    Finset (Fin n) :=
  avail.filter fun p ↦ σ p = s

private def IsReqPath (τ σ : Fin n → Fin m) (avail : Finset (Fin n)) :
    Fin n → Fin n → List (Fin n) → Prop
  | r, u, [] => r = u
  | r, u, c :: rest => c ∈ avail ∧ σ c = τ r ∧ IsReqPath τ σ avail c u rest

private theorem isReqPath_snoc {τ σ : Fin n → Fin m} {avail : Finset (Fin n)} :
    ∀ {r u v : Fin n} {P : List (Fin n)},
      IsReqPath τ σ avail r u P → v ∈ avail → σ v = τ u →
      IsReqPath τ σ avail r v (P ++ [v])
  | _, _, _, [], hP, hv, hσv => by
      subst hP
      exact ⟨hv, hσv, rfl⟩
  | _, _, _, c :: rest, ⟨hc, hσc, hrest⟩, hv, hσv =>
      ⟨hc, hσc, isReqPath_snoc hrest hv hσv⟩

private theorem isReqPath_append {τ σ : Fin n → Fin m} {avail : Finset (Fin n)} :
    ∀ {r u v : Fin n} {P Q : List (Fin n)},
      IsReqPath τ σ avail r u P → IsReqPath τ σ avail u v Q →
      IsReqPath τ σ avail r v (P ++ Q)
  | _, _, _, [], _, hP, hQ => by
      subst hP
      exact hQ
  | _, _, _, c :: rest, _, ⟨hc, hσc, hrest⟩, hQ =>
      ⟨hc, hσc, isReqPath_append hrest hQ⟩

private theorem isReqPath_split_last {τ σ : Fin n → Fin m} {avail : Finset (Fin n)} :
    ∀ {r v : Fin n} {P : List (Fin n)},
      IsReqPath τ σ avail r v P → P ≠ [] →
      ∃ (u : Fin n) (Q : List (Fin n)),
        P = Q ++ [v] ∧ v ∈ avail ∧ σ v = τ u ∧ IsReqPath τ σ avail r u Q
  | _, _, [], _, hne => absurd rfl hne
  | r, v, [c], ⟨hc, hσc, heq⟩, _ => by
      subst heq
      exact ⟨r, [], rfl, hc, hσc, rfl⟩
  | r, v, c :: c' :: rest, ⟨hc, hσc, hrest⟩, _ => by
      obtain ⟨u, Q, hPQ, hv, hσv, hQ⟩ := isReqPath_split_last hrest (by simp)
      refine ⟨u, c :: Q, by simp [hPQ], hv, hσv, hc, hσc, hQ⟩

/-- Unique directed path property: when `τ` is injective and `r ∉ avail`, any two directed
request paths from `r` to the same vertex `v` are identical. -/
private theorem isReqPath_unique {τ σ : Fin n → Fin m} (hτ : Function.Injective τ)
    {avail : Finset (Fin n)} {r : Fin n} (hr : r ∉ avail) :
    ∀ {v : Fin n} {P₁ P₂ : List (Fin n)},
      IsReqPath τ σ avail r v P₁ → IsReqPath τ σ avail r v P₂ → P₁ = P₂ := by
  suffices ∀ (d : ℕ) {v : Fin n} {P₁ P₂ : List (Fin n)},
      P₁.length ≤ d →
      IsReqPath τ σ avail r v P₁ → IsReqPath τ σ avail r v P₂ → P₁ = P₂ from
    fun {v} {P₁} {P₂} h₁ h₂ ↦ this P₁.length le_rfl h₁ h₂
  intro d
  induction d with
  | zero =>
    intro v P₁ P₂ hlen h₁ h₂
    cases P₁ with
    | nil =>
      subst h₁
      cases P₂ with
      | nil => rfl
      | cons c rest =>
        obtain ⟨_, _, _, hv, _, _⟩ := isReqPath_split_last h₂ (by simp)
        exact absurd hv hr
    | cons _ _ => simp at hlen
  | succ d ih =>
    intro v P₁ P₂ hlen h₁ h₂
    cases P₁ with
    | nil =>
      subst h₁
      cases P₂ with
      | nil => rfl
      | cons c rest =>
        obtain ⟨_, _, _, hv, _, _⟩ := isReqPath_split_last h₂ (by simp)
        exact absurd hv hr
    | cons c₁ rest₁ =>
      cases P₂ with
      | nil =>
        subst h₂
        obtain ⟨_, _, _, hv, _, _⟩ := isReqPath_split_last h₁ (by simp)
        exact absurd hv hr
      | cons c₂ rest₂ =>
        obtain ⟨u₁, Q₁, hPQ₁, _, hσ₁, hQ₁⟩ := isReqPath_split_last h₁ (by simp)
        obtain ⟨u₂, Q₂, hPQ₂, _, hσ₂, hQ₂⟩ := isReqPath_split_last h₂ (by simp)
        have hu : u₁ = u₂ := hτ (hσ₁.symm.trans hσ₂)
        subst hu
        have hQlen : Q₁.length ≤ d := by
          have : (c₁ :: rest₁).length = Q₁.length + 1 := by simp [hPQ₁]
          omega
        have hQeq : Q₁ = Q₂ := ih hQlen hQ₁ hQ₂
        rw [hPQ₁, hPQ₂, hQeq]

/-- Every directed request path starting from `r ∉ avail` visits distinct vertices (`Nodup`). -/
private theorem isReqPath_nodup {τ σ : Fin n → Fin m} (hτ : Function.Injective τ)
    {avail : Finset (Fin n)} {r : Fin n} (hr : r ∉ avail) :
    ∀ {v : Fin n} {P : List (Fin n)}, IsReqPath τ σ avail r v P → (r :: P).Nodup := by
  intro v P hP
  have haux : ∀ (len : ℕ) {v : Fin n} {P : List (Fin n)},
      P.length = len → IsReqPath τ σ avail r v P → (r :: P).Nodup := by
    intro len
    induction len with
    | zero =>
      intro v P hlen hP
      cases P with
      | nil => simp
      | cons _ _ => simp at hlen
    | succ len ih =>
      intro v P hlen hP
      obtain ⟨u, Q, rfl, hv, hσv, hQ⟩ := isReqPath_split_last hP (by intro h; subst h; simp at hlen)
      have hQlen : Q.length = len := by
        simp at hlen
        omega
      have hQnd : (r :: Q).Nodup := ih hQlen hQ
      have hnotmem : v ∉ r :: Q := by
        intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmemQ
        · exact hr hv
        · -- `v ∈ Q` gives a strictly shorter path from `r` to `v`, contradicting uniqueness.
          have hsub : ∃ Q' : List (Fin n), Q'.length < (Q ++ [v]).length ∧
              IsReqPath τ σ avail r v Q' := by
            clear hQnd hQlen hlen hv hσv
            induction Q generalizing u with
            | nil => simp at hmemQ
            | cons a rest ihq =>
              simp only [List.mem_cons] at hmemQ
              rcases hmemQ with rfl | hrest
              · refine ⟨[v], by simp, hQ.1, hQ.2.1, rfl⟩
              · -- Use prefix of `Q` ending at `v`.
                have hpref : ∀ {x y : Fin n} {L : List (Fin n)},
                    IsReqPath τ σ avail x y L → v ∈ L →
                    ∃ L' : List (Fin n), L'.length ≤ L.length ∧ IsReqPath τ σ avail x v L' := by
                  intro x y L hL hvL
                  induction L generalizing x with
                  | nil => simp at hvL
                  | cons b bs ihb =>
                    simp only [List.mem_cons] at hvL
                    rcases hvL with rfl | hbs
                    · exact ⟨[v], by simp, hL.1, hL.2.1, rfl⟩
                    · obtain ⟨bs', hlen', hbs'⟩ := ihb hL.2.2 hbs
                      exact ⟨b :: bs', by simp; omega, hL.1, hL.2.1, hbs'⟩
                obtain ⟨Q', hQ'len, hQ'⟩ := hpref hQ (List.mem_cons_of_mem a hrest)
                refine ⟨Q', ?_, hQ'⟩
                simp only [List.length_append, List.length_cons, List.length_nil] at hQ'len ⊢
                omega
          rcases hsub with ⟨Q', hlt, hQ'⟩
          have heq := isReqPath_unique hτ hr hP hQ'
          rw [heq] at hlt
          exact lt_irrefl _ hlt
      have hcons_eq : r :: (Q ++ [v]) = (r :: Q) ++ [v] := rfl
      rw [hcons_eq, List.nodup_append]
      exact ⟨hQnd, List.nodup_singleton v, fun a ha b hb heq ↦ by
        simp only [List.mem_singleton] at hb
        subst hb
        subst heq
        exact hnotmem ha⟩
  exact haux P.length rfl hP

/-- Every directed request path starting from `r ∉ avail` has length strictly less than `n`. -/
private theorem isReqPath_length_lt {τ σ : Fin n → Fin m} (hτ : Function.Injective τ)
    {avail : Finset (Fin n)} {r v : Fin n} (hr : r ∉ avail) {P : List (Fin n)}
    (hP : IsReqPath τ σ avail r v P) : P.length < n := by
  have hnd : (r :: P).Nodup := isReqPath_nodup hτ hr hP
  have hle : (r :: P).length ≤ Fintype.card (Fin n) := hnd.length_le_card
  simp only [List.length_cons, Fintype.card_fin] at hle
  omega

/-- Construct a single response tree from root `u` with fuel `fuel`, expanding a server whenever
it has `k` remaining online edges in `avail`. -/
private noncomputable def buildTreeAux (k : ℕ) (τ σ : Fin n → Fin m) (avail : Finset (Fin n)) :
    ℕ → Fin n → ResponseTree k n
  | 0, u => .leaf u
  | fuel + 1, u =>
      if h : (childrenOf σ avail (τ u)).card = k then
        let e : Fin k ≃ childrenOf σ avail (τ u) := (Finset.equivFinOfCardEq h).symm
        .branch u (fun p ↦ buildTreeAux k τ σ avail fuel (e p).1)
      else
        .leaf u

private theorem buildTreeAux_root (k : ℕ) (τ σ : Fin n → Fin m) (avail : Finset (Fin n))
    (fuel : ℕ) (u : Fin n) : (buildTreeAux k τ σ avail fuel u).root = u := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    dsimp only [buildTreeAux]
    split_ifs <;> rfl

/-- Every request in `buildTreeAux k τ σ avail fuel u` is reachable from `u` by a directed
request path in `avail`. -/
private theorem buildTreeAux_mem_path {k : ℕ} {τ σ : Fin n → Fin m} {avail : Finset (Fin n)} :
    ∀ (fuel : ℕ) (u x : Fin n),
      x ∈ (buildTreeAux k τ σ avail fuel u).requests →
      ∃ Q : List (Fin n), IsReqPath τ σ avail u x Q
  | 0, u, x, hx => by
      simp only [buildTreeAux, ResponseTree.requests_leaf, Finset.mem_singleton] at hx
      exact ⟨[], hx.symm⟩
  | fuel + 1, u, x, hx => by
      dsimp only [buildTreeAux] at hx
      split_ifs at hx with hcard
      · rw [ResponseTree.requests_branch, Finset.mem_insert, Finset.mem_biUnion] at hx
        rcases hx with rfl | ⟨p, _, hxp⟩
        · exact ⟨[], rfl⟩
        · let e : Fin k ≃ childrenOf σ avail (τ u) := (Finset.equivFinOfCardEq hcard).symm
          obtain ⟨Q, hQ⟩ := buildTreeAux_mem_path fuel (e p).1 x hxp
          have hmem : (e p).1 ∈ childrenOf σ avail (τ u) := (e p).2
          rcases Finset.mem_filter.mp hmem with ⟨hav, hσ⟩
          exact ⟨(e p).1 :: Q, hav, hσ, hQ⟩
      · simp only [ResponseTree.requests_leaf, Finset.mem_singleton] at hx
        exact ⟨[], hx.symm⟩

/-- Every request in `buildTreeAux k τ σ avail fuel u` is either `u` or in `avail`. -/
private theorem buildTreeAux_requests_subset {k : ℕ} {τ σ : Fin n → Fin m}
    {avail : Finset (Fin n)} (fuel : ℕ) (u : Fin n) :
    (buildTreeAux k τ σ avail fuel u).requests ⊆ insert u avail := by
  intro x hx
  obtain ⟨Q, hQ⟩ := buildTreeAux_mem_path fuel u x hx
  cases Q with
  | nil =>
    subst hQ
    exact Finset.mem_insert_self _ _
  | cons c rest =>
    obtain ⟨_, _, _, hxav, _, _⟩ := isReqPath_split_last hQ (by simp)
    exact Finset.mem_insert_of_mem hxav

/-- Every tree produced by `buildTreeAux` satisfies `HasValidParentEdges`. -/
private theorem buildTreeAux_hasValidParentEdges {k : ℕ} {τ σ : Fin n → Fin m}
    {avail : Finset (Fin n)} :
    ∀ (fuel : ℕ) (u : Fin n),
      (buildTreeAux k τ σ avail fuel u).HasValidParentEdges τ σ
  | 0, _ => trivial
  | fuel + 1, u => by
      dsimp only [buildTreeAux]
      split_ifs with hcard
      · intro p
        let e : Fin k ≃ childrenOf σ avail (τ u) := (Finset.equivFinOfCardEq hcard).symm
        refine ⟨?_, buildTreeAux_hasValidParentEdges fuel (e p).1⟩
        rw [buildTreeAux_root]
        exact (Finset.mem_filter.mp (e p).2).2
      · trivial

/-- With sufficient fuel (`P.length + fuel ≥ n`), `buildTreeAux` has `Nodup` request list and
every leaf satisfies `(childrenOf σ avail (τ q)).card ≠ k`. -/
private theorem buildTreeAux_nodup_and_leaves {k : ℕ} {τ σ : Fin n → Fin m}
    (hτ : Function.Injective τ) {avail : Finset (Fin n)} {r₀ : Fin n} (hr₀ : r₀ ∉ avail) :
    ∀ (fuel : ℕ) (u : Fin n) (P : List (Fin n)),
      IsReqPath τ σ avail r₀ u P → n ≤ P.length + fuel →
      (buildTreeAux k τ σ avail fuel u).requestList.Nodup ∧
        ∀ q ∈ (buildTreeAux k τ σ avail fuel u).leafRequests,
          (childrenOf σ avail (τ q)).card ≠ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro u P hP hfuel
    have hlt := isReqPath_length_lt hτ hr₀ hP
    omega
  | succ fuel ih =>
    intro u P hP hfuel
    dsimp only [buildTreeAux]
    split_ifs with hcard
    · let e : Fin k ≃ childrenOf σ avail (τ u) := (Finset.equivFinOfCardEq hcard).symm
      have hchild : ∀ p : Fin k,
          (buildTreeAux k τ σ avail fuel (e p).1).requestList.Nodup ∧
            ∀ q ∈ (buildTreeAux k τ σ avail fuel (e p).1).leafRequests,
              (childrenOf σ avail (τ q)).card ≠ k := by
        intro p
        have hmem := Finset.mem_filter.mp (e p).2
        have hP' : IsReqPath τ σ avail r₀ (e p).1 (P ++ [(e p).1]) :=
          isReqPath_snoc hP hmem.1 hmem.2
        exact ih (e p).1 (P ++ [(e p).1]) hP' (by simp; omega)
      refine ⟨?_, ?_⟩
      · rw [ResponseTree.requestList, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hu_mem
          rw [List.mem_flatMap] at hu_mem
          rcases hu_mem with ⟨p, _, hup⟩
          obtain ⟨Q, hQ⟩ := buildTreeAux_mem_path fuel (e p).1 u (List.mem_toFinset.mpr hup)
          have hmem := Finset.mem_filter.mp (e p).2
          have hP' : IsReqPath τ σ avail r₀ u (P ++ (e p).1 :: Q) := by
            have h1 := isReqPath_snoc hP hmem.1 hmem.2
            have h2 := isReqPath_append h1 hQ
            simpa [List.append_assoc] using h2
          have heq := isReqPath_unique hτ hr₀ hP hP'
          have hlen := congrArg List.length heq
          simp at hlen
        · rw [List.nodup_flatMap]
          refine ⟨fun p _ ↦ (hchild p).1, ?_⟩
          have hfr := List.nodup_finRange k
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          have hp_ne : (List.finRange k)[i] ≠ (List.finRange k)[j] := by
            simp only [List.getElem_finRange]
            intro h
            have := congrArg Fin.val h
            dsimp at this
            omega
          intro x hx₁ hx₂
          set p₁ := (List.finRange k)[i]
          set p₂ := (List.finRange k)[j]
          obtain ⟨Q₁, hQ₁⟩ := buildTreeAux_mem_path fuel (e p₁).1 x (List.mem_toFinset.mpr hx₁)
          obtain ⟨Q₂, hQ₂⟩ := buildTreeAux_mem_path fuel (e p₂).1 x (List.mem_toFinset.mpr hx₂)
          have hm₁ := Finset.mem_filter.mp (e p₁).2
          have hm₂ := Finset.mem_filter.mp (e p₂).2
          have hpath₁ : IsReqPath τ σ avail r₀ x (P ++ (e p₁).1 :: Q₁) := by
            simpa [List.append_assoc] using isReqPath_append (isReqPath_snoc hP hm₁.1 hm₁.2) hQ₁
          have hpath₂ : IsReqPath τ σ avail r₀ x (P ++ (e p₂).1 :: Q₂) := by
            simpa [List.append_assoc] using isReqPath_append (isReqPath_snoc hP hm₂.1 hm₂.2) hQ₂
          have heq := isReqPath_unique hτ hr₀ hpath₁ hpath₂
          have htail := List.append_cancel_left heq
          have hc_eq : (e p₁).1 = (e p₂).1 := (List.cons.inj htail).1
          exact hp_ne (e.injective (Subtype.ext hc_eq))
      · intro q hq
        rw [ResponseTree.leafRequests_branch] at hq
        rcases Finset.mem_biUnion.mp hq with ⟨p, _, hqp⟩
        exact (hchild p).2 q hqp
    · refine ⟨by simp [ResponseTree.requestList], ?_⟩
      intro q hq
      simp only [ResponseTree.leafRequests_leaf, Finset.mem_singleton] at hq
      subst hq
      exact hcard

/-- Loop invariant on the remaining request set `rem` during the iterative tree decomposition
construction: any request arriving earlier than some remaining request and assigned by `σ` to
the adversary server of a remaining request is still remaining. -/
private def RemInv (τ σ : Fin n → Fin m) (rem : Finset (Fin n)) : Prop :=
  ∀ r ∈ rem, ∀ j ∈ rem, ∀ p : Fin n, p < j → σ p = τ r → p ∈ rem

/-- Constructive existence of a valid tree decomposition (Section 2.1 of `arXiv:2307.08832`):
for any unit-capacity instance with injective adversary assignment `τ` and `k`-valid online
assignment `σ`, there exists a `TreeDecomposition k τ σ`. -/
theorem exists_treeDecomposition {k : ℕ} {τ σ : Fin n → Fin m}
    (hτ : Function.Injective τ) (hσ : ∀ s : Fin m, totalLoad σ s ≤ k) :
    Nonempty (TreeDecomposition k τ σ) := by
  classical
  suffices ∀ (c : ℕ) (rem : Finset (Fin n)), rem.card ≤ c → RemInv τ σ rem →
      ∃ L : List (ResponseTree k n),
        (∀ T ∈ L, T.IsValid τ σ) ∧
        L.Pairwise (fun T₁ T₂ ↦ Disjoint T₁.requests T₂.requests) ∧
        (∀ T ∈ L, T.requests ⊆ rem) ∧
        (∀ r ∈ rem, ∃ T ∈ L, r ∈ T.requests) by
    have hinv_univ : RemInv τ σ Finset.univ := fun _ _ _ _ _ _ _ ↦ Finset.mem_univ _
    rcases this n Finset.univ (by simp) hinv_univ with ⟨L, hval, hpw, _, hcov⟩
    exact ⟨⟨L, hval, hpw, fun r ↦ hcov r (Finset.mem_univ r)⟩⟩
  intro c
  induction c with
  | zero =>
    intro rem hcard _
    have hempty : rem = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨[], by simp, by simp, by simp, fun r hr ↦ by simp [hempty] at hr⟩
  | succ c ih =>
    intro rem hcard hinv
    by_cases hrem : rem.Nonempty
    · let rmax : Fin n := rem.max' hrem
      have hrmax_mem : rmax ∈ rem := rem.max'_mem hrem
      let avail : Finset (Fin n) := rem.erase rmax
      have hrmax_not : rmax ∉ avail := Finset.notMem_erase rmax rem
      let T : ResponseTree k n := buildTreeAux k τ σ avail n rmax
      have hT_root : T.root = rmax := buildTreeAux_root k τ σ avail n rmax
      have hT_sub : T.requests ⊆ rem := by
        intro x hx
        have h1 := buildTreeAux_requests_subset n rmax hx
        rcases Finset.mem_insert.mp h1 with rfl | hxav
        · exact hrmax_mem
        · exact Finset.mem_of_mem_erase hxav
      have hnd_leaves :=
        buildTreeAux_nodup_and_leaves (k := k) (σ := σ) hτ hrmax_not n rmax [] rfl (by simp)
      have hT_valid : T.IsValid τ σ := by
        refine ⟨hnd_leaves.1, buildTreeAux_hasValidParentEdges n rmax, ?_⟩
        intro j hj q hq
        have hj_rem : j ∈ rem := hT_sub hj
        have hq_rem : q ∈ rem := hT_sub (T.leafRequests_subset_requests hq)
        have hsub_ch :
            (Finset.univ.filter fun p : Fin n ↦ p < j ∧ σ p = τ q) ⊆
              childrenOf σ avail (τ q) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨_, hpj, hσp⟩
          have hp_rem : p ∈ rem := hinv q hq_rem j hj_rem p hpj hσp
          have hj_le : j ≤ rmax := rem.le_max' j hj_rem
          have hp_ne : p ≠ rmax := ne_of_lt (lt_of_lt_of_le hpj hj_le)
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp_ne, hp_rem⟩, hσp⟩
        have hch_le : (childrenOf σ avail (τ q)).card ≤ k := by
          have hsub_tot : childrenOf σ avail (τ q) ⊆
              Finset.univ.filter (fun p : Fin n ↦ σ p = τ q) := by
            intro p hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
          have htot := hσ (τ q)
          rw [totalLoad_eq_card] at htot
          exact le_trans (Finset.card_le_card hsub_tot) htot
        have hch_ne : (childrenOf σ avail (τ q)).card ≠ k := hnd_leaves.2 q hq
        have hlb_le : loadBefore σ (τ q) j ≤ (childrenOf σ avail (τ q)).card := by
          rw [loadBefore_eq_card]
          exact Finset.card_le_card hsub_ch
        omega
      let rem' : Finset (Fin n) := rem \ T.requests
      have hrmax_in_T : rmax ∈ T.requests := hT_root ▸ T.root_mem_requests
      have hrem'_card : rem'.card ≤ c := by
        have hssub : rem' ⊂ rem := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq ↦ by
            have : rmax ∈ rem' := heq.symm ▸ hrmax_mem
            exact (Finset.mem_sdiff.mp this).2 hrmax_in_T⟩
        have hlt : rem'.card < rem.card := Finset.card_lt_card hssub
        omega
      have hrem'_inv : RemInv τ σ rem' := by
        intro r hr j hj p hpj hσp
        rcases Finset.mem_sdiff.mp hr with ⟨hr_rem, hr_notT⟩
        rcases Finset.mem_sdiff.mp hj with ⟨hj_rem, _⟩
        refine Finset.mem_sdiff.mpr ⟨hinv r hr_rem j hj_rem p hpj hσp, ?_⟩
        intro hpT
        have hparent_in_T : ∀ (fuel : ℕ) (w : Fin n) (x : Fin n),
            x ∈ (buildTreeAux k τ σ avail fuel w).requests → x ≠ w →
            ∃ u' ∈ (buildTreeAux k τ σ avail fuel w).requests, σ x = τ u' := by
          intro fuel
          induction fuel with
          | zero =>
            intro w x hx hne
            simp only [buildTreeAux, ResponseTree.requests_leaf, Finset.mem_singleton] at hx
            exact absurd hx hne
          | succ fuel ihp =>
            intro w x hx hne
            dsimp only [buildTreeAux] at hx ⊢
            split_ifs at hx ⊢ with hc
            · rw [ResponseTree.requests_branch, Finset.mem_insert, Finset.mem_biUnion] at hx
              rcases hx with rfl | ⟨q, _, hxq⟩
              · exact absurd rfl hne
              · let eqv : Fin k ≃ childrenOf σ avail (τ w) :=
                  (Finset.equivFinOfCardEq hc).symm
                by_cases hxeq : x = (eqv q).1
                · refine ⟨w, ?_, ?_⟩
                  · rw [ResponseTree.requests_branch]
                    exact Finset.mem_insert_self _ _
                  · rw [hxeq]
                    exact (Finset.mem_filter.mp (eqv q).2).2
                · obtain ⟨u', hu'mem, hσx⟩ := ihp (eqv q).1 x hxq hxeq
                  refine ⟨u', ?_, hσx⟩
                  rw [ResponseTree.requests_branch]
                  exact Finset.mem_insert_of_mem
                    (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hu'mem⟩)
            · simp only [ResponseTree.requests_leaf, Finset.mem_singleton] at hx
              exact absurd hx hne
        have hp_ne_rmax : p ≠ rmax := by
          have hj_le : j ≤ rmax := rem.le_max' j hj_rem
          exact ne_of_lt (lt_of_lt_of_le hpj hj_le)
        obtain ⟨u', hu'T, hσp'⟩ := hparent_in_T n rmax p hpT hp_ne_rmax
        have hu'r : u' = r := hτ (hσp'.symm.trans hσp)
        exact hr_notT (hu'r ▸ hu'T)
      rcases ih rem' hrem'_card hrem'_inv with ⟨L, hLval, hLpw, hLsub, hLcov⟩
      refine ⟨T :: L, ?_, ?_, ?_, ?_⟩
      · intro T' hT'
        simp only [List.mem_cons] at hT'
        rcases hT' with rfl | hT'L
        · exact hT_valid
        · exact hLval T' hT'L
      · rw [List.pairwise_cons]
        refine ⟨fun T' hT' ↦ ?_, hLpw⟩
        rw [Finset.disjoint_right]
        intro x hxT'
        exact (Finset.mem_sdiff.mp (hLsub T' hT' hxT')).2
      · intro T' hT'
        simp only [List.mem_cons] at hT'
        rcases hT' with rfl | hT'L
        · exact hT_sub
        · exact (hLsub T' hT'L).trans Finset.sdiff_subset
      · intro r hr
        by_cases hrT : r ∈ T.requests
        · exact ⟨T, List.mem_cons_self, hrT⟩
        · rcases hLcov r (Finset.mem_sdiff.mpr ⟨hr, hrT⟩) with ⟨T', hT'L, hrT'⟩
          exact ⟨T', List.mem_cons_of_mem _ hT'L, hrT'⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hrem
      refine ⟨[], by simp, by simp, by simp, fun r hr ↦ by simp [hrem] at hr⟩

end TreeConstruction

end Papers.arxiv_2307_08832
