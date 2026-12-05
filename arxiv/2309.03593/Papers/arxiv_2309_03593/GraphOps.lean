module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiaan Brand, Tim Coopmans, Alfons
   Laarman, "Quantum Graph-State Synthesis with SAT", arXiv:2309.03593,
   https://arxiv.org/abs/2309.03593. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Graph Operations for Quantum Graph-State Synthesis

This module formalizes the graph-transformation primitives of Sebastiaan Brand, Tim Coopmans,
and Alfons Laarman, *Quantum Graph-State Synthesis with SAT* (`arXiv:2309.03593`, Section 2.2
and Section 3.2): local complementation (`localComp`), vertex deletion (`vertexDelete`), edge
flips (`edgeFlip`), and the graph-state synthesis reachability problem (`SynthReachable`,
`SynthReachableIn`; Definition 2.1).

## Main definitions

* `Papers.arxiv_2309_03593.localComp`: local complementation `LC_k(G)` toggling edges inside
  the open neighborhood of `k`.
* `Papers.arxiv_2309_03593.vertexDelete`: vertex deletion `VD_k(G)` isolating `k` while
  keeping the vertex set fixed.
* `Papers.arxiv_2309_03593.edgeFlip`: edge flip `EF_{(a,b)}(G)` toggling a single edge.
* `Papers.arxiv_2309_03593.GraphOp`, `applyOp`, `applyOps`: single and iterated graph
  transformations (including an identity step for bounded model checking).
* `Papers.arxiv_2309_03593.LCReachable`, `LCVDReachable`, `SynthReachable`,
  `SynthReachableIn`: graph-state reachability predicates (Definition 2.1).
* `Papers.arxiv_2309_03593.fig2G1`–`fig2G4`, `secretSharingSource`, `secretSharingTarget`:
  concrete graph examples from Figure 2 and Example 2.1.

## Main results

* `Papers.arxiv_2309_03593.localComp_involutive`: `LC_k(LC_k(G)) = G`.
* `Papers.arxiv_2309_03593.isIsolated_localComp_iff`: `LC_k` preserves the set of isolated
  vertices.
* `Papers.arxiv_2309_03593.localComp_vertexDelete_self`: Section 3.2 Observation 3,
  `LC_k(VD_k(G)) = VD_k(G)`.
* `Papers.arxiv_2309_03593.localComp_vertexDelete_comm`: Section 3.2 Observation 4,
  `LC_j(VD_k(G)) = VD_k(LC_j(G))` for `j ≠ k`.
* `Papers.arxiv_2309_03593.lcvd_postpone_vertexDelete`: any LC+VD sequence can be rewritten
  with all local complementations before a duplicate-free list of vertex deletions on vertices
  isolated in the target graph.
* `Papers.arxiv_2309_03593.synthReachable_all_edgeFlips`: Section 2.2 remark that allowing
  edge flips on all unordered pairs makes every target graph reachable from any source graph.
* `Papers.arxiv_2309_03593.secretSharing_synthesizable`: explicit LC+VD synthesis for
  Example 2.1.
* `Papers.arxiv_2309_03593.obs2_literal_counterexample`: counterexample showing that even
  when `G_s` has no isolated vertices, transforming `K_2` to the empty graph on `2` vertices
  requires only `1` vertex deletion rather than all `Δ = 2` isolated target vertices.
-/

public section

namespace Papers.arxiv_2309_03593

universe u

section BasicOps

variable {V : Type u}

/-- Local complementation `LC_k(G)` on vertex `k`: flips edges `{u, v}` whenever both `u` and
`v` are adjacent to `k` in `G`, leaving all other edges unchanged (`main.tex:477`). -/
def localComp (G : SimpleGraph V) (k : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ↔ ¬(G.Adj u k ∧ G.Adj v k))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rw [SimpleGraph.adj_comm, and_comm]
    exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for local complementation `localComp G k`. -/
theorem localComp_adj (G : SimpleGraph V) (k u v : V) :
    (localComp G k).Adj u v ↔ u ≠ v ∧ (G.Adj u v ↔ ¬(G.Adj u k ∧ G.Adj v k)) := by
  rfl

/-- Decidability of adjacency in `localComp G k`. -/
instance instDecidableRelLocalCompAdj (G : SimpleGraph V) (k : V)
    [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (localComp G k).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ (G.Adj u v ↔ ¬(G.Adj u k ∧ G.Adj v k)))
    (localComp_adj G k u v).symm

/-- Vertex deletion `VD_k(G)` isolating vertex `k` by removing all edges incident to `k` while
retaining the vertex set `V` (`main.tex:484`). -/
def vertexDelete (G : SimpleGraph V) (k : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ≠ k ∧ v ≠ k
  symm := ⟨fun _ _ h ↦ ⟨G.symm.symm _ _ h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

/-- Adjacency characterization for vertex deletion `vertexDelete G k`. -/
theorem vertexDelete_adj (G : SimpleGraph V) (k u v : V) :
    (vertexDelete G k).Adj u v ↔ G.Adj u v ∧ u ≠ k ∧ v ≠ k := by
  rfl

/-- Decidability of adjacency in `vertexDelete G k`. -/
instance instDecidableRelVertexDeleteAdj (G : SimpleGraph V) (k : V)
    [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (vertexDelete G k).Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u v ∧ u ≠ k ∧ v ≠ k) (vertexDelete_adj G k u v).symm

/-- Edge flip `EF_{(a, b)}(G)` toggling the edge between `a` and `b` when `a ≠ b` (and acting
as the identity when `a = b`) (`main.tex:494`). -/
def edgeFlip (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ↔ ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rw [SimpleGraph.adj_comm]
    refine h.2.trans (not_congr ?_)
    tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for edge flip `edgeFlip G a b`. -/
theorem edgeFlip_adj (G : SimpleGraph V) (a b u v : V) :
    (edgeFlip G a b).Adj u v ↔
      u ≠ v ∧ (G.Adj u v ↔ ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a))) := by
  rfl

/-- Decidability of adjacency in `edgeFlip G a b`. -/
instance instDecidableRelEdgeFlipAdj (G : SimpleGraph V) (a b : V)
    [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (edgeFlip G a b).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ (G.Adj u v ↔ ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a))))
    (edgeFlip_adj G a b u v).symm

/-- Predicate stating that vertex `v` is isolated in `G` (has no incident edges). -/
def IsIsolated (G : SimpleGraph V) (v : V) : Prop :=
  ∀ u : V, ¬G.Adj v u

/-- Characterization of `IsIsolated G v`. -/
theorem isIsolated_iff (G : SimpleGraph V) (v : V) :
    IsIsolated G v ↔ ∀ u : V, ¬G.Adj v u := by
  rfl

/-- Decidability of `IsIsolated G v` on a finite vertex type. -/
instance instDecidablePredIsIsolated [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidablePred (IsIsolated G) :=
  fun v ↦ decidable_of_iff (∀ u : V, ¬G.Adj v u) (isIsolated_iff G v).symm

/-- The finite set of isolated vertices of `G`. -/
def isolatedFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (IsIsolated G)

/-- Membership characterization for `isolatedFinset G`. -/
@[simp]
theorem mem_isolatedFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ isolatedFinset G ↔ IsIsolated G v := by
  simp [isolatedFinset]

/-! ### Algebraic laws of `localComp`, `vertexDelete`, and `edgeFlip` -/

/-- Local complementation at `k` leaves all edges incident to `k` unchanged. -/
@[simp]
theorem localComp_adj_self_left (G : SimpleGraph V) (k v : V) :
    (localComp G k).Adj k v ↔ G.Adj k v := by
  rw [localComp_adj]
  have hkk : ¬G.Adj k k := G.loopless.irrefl k
  constructor
  · rintro ⟨_, h⟩
    exact h.mpr (fun ⟨hc, _⟩ ↦ hkk hc)
  · intro hkv
    exact ⟨G.ne_of_adj hkv, ⟨fun _ ⟨hc, _⟩ ↦ hkk hc, fun _ ↦ hkv⟩⟩

/-- Symmetric version of `localComp_adj_self_left`. -/
@[simp]
theorem localComp_adj_self_right (G : SimpleGraph V) (k u : V) :
    (localComp G k).Adj u k ↔ G.Adj u k := by
  rw [SimpleGraph.adj_comm, localComp_adj_self_left, SimpleGraph.adj_comm]

/-- Local complementation is an involution: `LC_k(LC_k(G)) = G`. -/
@[simp]
theorem localComp_involutive (G : SimpleGraph V) (k : V) :
    localComp (localComp G k) k = G := by
  ext u v
  rw [localComp_adj, localComp_adj, localComp_adj_self_right, localComp_adj_self_right]
  by_cases huv : u = v
  · subst huv
    simp
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    tauto

/-- An isolated vertex stays isolated after any local complementation. -/
theorem isIsolated_localComp_of_isIsolated {G : SimpleGraph V} {k v : V}
    (hv : IsIsolated G v) : IsIsolated (localComp G k) v := by
  intro u hadj
  rw [localComp_adj] at hadj
  have hvu : ¬G.Adj v u := hv u
  have hvk : ¬G.Adj v k := hv k
  exact hvu (hadj.2.mpr (fun ⟨h, _⟩ ↦ hvk h))

/-- Local complementation preserves the exact set of isolated vertices. -/
@[simp]
theorem isIsolated_localComp_iff (G : SimpleGraph V) (k v : V) :
    IsIsolated (localComp G k) v ↔ IsIsolated G v := by
  constructor
  · intro h
    simpa only [localComp_involutive] using isIsolated_localComp_of_isIsolated (k := k) h
  · exact isIsolated_localComp_of_isIsolated

/-- Local complementation at an isolated vertex leaves the graph unchanged. -/
theorem localComp_of_isIsolated {G : SimpleGraph V} {k : V} (hk : IsIsolated G k) :
    localComp G k = G := by
  ext u v
  rw [localComp_adj]
  have huk : ¬G.Adj u k := fun h ↦ hk u (G.symm.symm _ _ h)
  constructor
  · rintro ⟨_, h⟩
    exact h.mpr (fun ⟨hc, _⟩ ↦ huk hc)
  · intro huv
    exact ⟨G.ne_of_adj huv, ⟨fun _ ⟨hc, _⟩ ↦ huk hc, fun _ ↦ huv⟩⟩

/-- Deleting a vertex makes it isolated. -/
theorem isIsolated_vertexDelete_self (G : SimpleGraph V) (k : V) :
    IsIsolated (vertexDelete G k) k := by
  intro u h
  exact (vertexDelete_adj G k k u).mp h |>.2.1 rfl

/-- Vertex deletion preserves existing isolated vertices. -/
theorem isIsolated_vertexDelete_of_isIsolated {G : SimpleGraph V} {k v : V}
    (hv : IsIsolated G v) : IsIsolated (vertexDelete G k) v := by
  intro u h
  exact hv u ((vertexDelete_adj G k v u).mp h).1

/-- Deleting an already-isolated vertex leaves the graph unchanged. -/
theorem vertexDelete_of_isIsolated {G : SimpleGraph V} {k : V} (hk : IsIsolated G k) :
    vertexDelete G k = G := by
  ext u v
  rw [vertexDelete_adj]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_, ?_⟩⟩
  · rintro rfl
    exact hk v h
  · rintro rfl
    exact hk u (G.symm.symm _ _ h)

/-- Vertex deletion is idempotent: `VD_k(VD_k(G)) = VD_k(G)`. -/
@[simp]
theorem vertexDelete_idempotent (G : SimpleGraph V) (k : V) :
    vertexDelete (vertexDelete G k) k = vertexDelete G k :=
  vertexDelete_of_isIsolated (isIsolated_vertexDelete_self G k)

/-- Vertex deletions commute: `VD_j(VD_k(G)) = VD_k(VD_j(G))`. -/
theorem vertexDelete_comm (G : SimpleGraph V) (j k : V) :
    vertexDelete (vertexDelete G j) k = vertexDelete (vertexDelete G k) j := by
  ext u v
  simp only [vertexDelete_adj]
  tauto

/-- **Section 3.2 Observation 3 (`main.tex:751`)**: local complementation at `k` after deleting
`k` leaves the graph unchanged, `LC_k(VD_k(G)) = VD_k(G)`. -/
theorem localComp_vertexDelete_self (G : SimpleGraph V) (k : V) :
    localComp (vertexDelete G k) k = vertexDelete G k :=
  localComp_of_isIsolated (isIsolated_vertexDelete_self G k)

/-- **Section 3.2 Observation 4 (`main.tex:752`)**: for `j ≠ k`, local complementation at `j`
and vertex deletion at `k` commute, `LC_j(VD_k(G)) = VD_k(LC_j(G))`. -/
theorem localComp_vertexDelete_comm (G : SimpleGraph V) {j k : V} (hjk : j ≠ k) :
    localComp (vertexDelete G k) j = vertexDelete (localComp G j) k := by
  ext u v
  simp only [localComp_adj, vertexDelete_adj]
  by_cases huk : u = k
  · subst huk
    simp
  · by_cases hvk : v = k
    · subst hvk
      simp
    · simp only [huk, hvk, hjk, ne_eq, not_false_eq_true, and_true]

/-- Edge flip is an involution: `EF_{(a, b)}(EF_{(a, b)}(G)) = G`. -/
@[simp]
theorem edgeFlip_involutive (G : SimpleGraph V) (a b : V) :
    edgeFlip (edgeFlip G a b) a b = G := by
  ext u v
  simp only [edgeFlip_adj]
  by_cases huv : u = v
  · subst huv
    simp
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    tauto

/-- Edge flips on arbitrary pairs commute. -/
theorem edgeFlip_comm (G : SimpleGraph V) (a b c d : V) :
    edgeFlip (edgeFlip G a b) c d = edgeFlip (edgeFlip G c d) a b := by
  ext u v
  simp only [edgeFlip_adj]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    tauto

/-- Flipping a pair of distinct vertices `(a, b)` flips the adjacency between `a` and `b`. -/
theorem edgeFlip_adj_self (G : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    (edgeFlip G a b).Adj a b ↔ ¬G.Adj a b := by
  rw [edgeFlip_adj]
  simp [hab]

/-- Flipping `(a, b)` does not affect any unordered pair `{u, v} ≠ {a, b}`. -/
theorem edgeFlip_adj_of_ne (G : SimpleGraph V) {a b u v : V}
    (hne : ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a))) :
    (edgeFlip G a b).Adj u v ↔ G.Adj u v := by
  rw [edgeFlip_adj]
  by_cases huv : u = v
  · subst huv
    simp
  · simp [huv, hne]

end BasicOps

/-! ### Sequences of graph operations and graph-state synthesis (Definition 2.1) -/

section Synthesis

variable {V : Type u}

/-- A single graph-state transformation step on vertex type `V`: local complementation, vertex
deletion, edge flip, or identity (used for bounded model checking padding). -/
inductive GraphOp (V : Type u) : Type u
  | /-- Local complementation `LC_k`. -/
    lc (k : V)
  | /-- Vertex deletion `VD_k`. -/
    vd (k : V)
  | /-- Edge flip `EF_{(u, v)}`. -/
    ef (u v : V)
  | /-- Identity (no-op) transition `Id`. -/
    id
  deriving DecidableEq

/-- Apply a single graph operation to `G`. -/
def applyOp (G : SimpleGraph V) : GraphOp V → SimpleGraph V
  | .lc k => localComp G k
  | .vd k => vertexDelete G k
  | .ef u v => edgeFlip G u v
  | .id => G

/-- Applying `.lc k` computes `localComp G k`. -/
@[simp] theorem applyOp_lc (G : SimpleGraph V) (k : V) :
    applyOp G (.lc k) = localComp G k := by rfl

/-- Applying `.vd k` computes `vertexDelete G k`. -/
@[simp] theorem applyOp_vd (G : SimpleGraph V) (k : V) :
    applyOp G (.vd k) = vertexDelete G k := by rfl

/-- Applying `.ef u v` computes `edgeFlip G u v`. -/
@[simp] theorem applyOp_ef (G : SimpleGraph V) (u v : V) :
    applyOp G (.ef u v) = edgeFlip G u v := by rfl

/-- Applying `.id` leaves `G` unchanged. -/
@[simp] theorem applyOp_id (G : SimpleGraph V) :
    applyOp G .id = G := by rfl

/-- Apply a list of graph operations from left to right. -/
def applyOps (G : SimpleGraph V) (ops : List (GraphOp V)) : SimpleGraph V :=
  ops.foldl applyOp G

/-- Applying the empty operation list leaves `G` unchanged. -/
@[simp] theorem applyOps_nil (G : SimpleGraph V) : applyOps G [] = G := by rfl

/-- Applying `op :: ops` applies `op` first and then `ops`. -/
@[simp] theorem applyOps_cons (G : SimpleGraph V) (op : GraphOp V) (ops : List (GraphOp V)) :
    applyOps G (op :: ops) = applyOps (applyOp G op) ops := by rfl

/-- Applying concatenated operation lists composes sequentially. -/
@[simp] theorem applyOps_append (G : SimpleGraph V) (ops₁ ops₂ : List (GraphOp V)) :
    applyOps G (ops₁ ++ ops₂) = applyOps (applyOps G ops₁) ops₂ := by
  exact List.foldl_append

/-- Apply a list of local complementations from left to right. -/
def applyLCs (G : SimpleGraph V) (ks : List V) : SimpleGraph V :=
  ks.foldl localComp G

/-- Applying no local complementations leaves `G` unchanged. -/
@[simp] theorem applyLCs_nil (G : SimpleGraph V) : applyLCs G [] = G := by rfl

/-- Applying `k :: ks` performs `localComp G k` first and then `ks`. -/
@[simp] theorem applyLCs_cons (G : SimpleGraph V) (k : V) (ks : List V) :
    applyLCs G (k :: ks) = applyLCs (localComp G k) ks := by rfl

/-- Applying concatenated LC lists composes sequentially. -/
@[simp] theorem applyLCs_append (G : SimpleGraph V) (ks₁ ks₂ : List V) :
    applyLCs G (ks₁ ++ ks₂) = applyLCs (applyLCs G ks₁) ks₂ := by
  exact List.foldl_append

/-- Apply a list of vertex deletions from left to right. -/
def applyVDs (G : SimpleGraph V) (ks : List V) : SimpleGraph V :=
  ks.foldl vertexDelete G

/-- Applying no vertex deletions leaves `G` unchanged. -/
@[simp] theorem applyVDs_nil (G : SimpleGraph V) : applyVDs G [] = G := by rfl

/-- Applying `k :: ks` performs `vertexDelete G k` first and then `ks`. -/
@[simp] theorem applyVDs_cons (G : SimpleGraph V) (k : V) (ks : List V) :
    applyVDs G (k :: ks) = applyVDs (vertexDelete G k) ks := by rfl

/-- Applying concatenated VD lists composes sequentially. -/
@[simp] theorem applyVDs_append (G : SimpleGraph V) (ks₁ ks₂ : List V) :
    applyVDs G (ks₁ ++ ks₂) = applyVDs (applyVDs G ks₁) ks₂ := by
  exact List.foldl_append

/-- Expressing `applyLCs` via `applyOps`. -/
theorem applyOps_map_lc (G : SimpleGraph V) (ks : List V) :
    applyOps G (ks.map GraphOp.lc) = applyLCs G ks := by
  induction ks generalizing G with
  | nil => rfl
  | cons k ks ih => simp [ih]

/-- Expressing `applyVDs` via `applyOps`. -/
theorem applyOps_map_vd (G : SimpleGraph V) (ks : List V) :
    applyOps G (ks.map GraphOp.vd) = applyVDs G ks := by
  induction ks generalizing G with
  | nil => rfl
  | cons k ks ih => simp [ih]

/-- Whether an operation is allowed under edge-flip set `D ⊆ V × V`: any local complementation,
any vertex deletion, or an edge flip on `(u, v) ∈ D` (Definition 2.1, `main.tex:590-593`). -/
def IsAllowedOp (D : Set (V × V)) : GraphOp V → Prop
  | .lc _ => True
  | .vd _ => True
  | .ef u v => (u, v) ∈ D
  | .id => False

/-- Characterization of `IsAllowedOp` on `.lc`. -/
@[simp] theorem isAllowedOp_lc (D : Set (V × V)) (k : V) : IsAllowedOp D (.lc k) := by
  trivial

/-- Characterization of `IsAllowedOp` on `.vd`. -/
@[simp] theorem isAllowedOp_vd (D : Set (V × V)) (k : V) : IsAllowedOp D (.vd k) := by
  trivial

/-- Characterization of `IsAllowedOp` on `.ef`. -/
@[simp] theorem isAllowedOp_ef (D : Set (V × V)) (u v : V) :
    IsAllowedOp D (.ef u v) ↔ (u, v) ∈ D := by
  rfl

/-- Characterization of `IsAllowedOp` on `.id`. -/
@[simp] theorem isAllowedOp_id (D : Set (V × V)) : ¬IsAllowedOp D .id := by
  intro h; exact h

/-- Whether an operation is an LC+VD operation (`D = ∅`). -/
def IsLCVDOp : GraphOp V → Prop
  | .lc _ => True
  | .vd _ => True
  | .ef _ _ => False
  | .id => False

/-- `IsAllowedOp ∅` coincides with `IsLCVDOp`. -/
theorem isAllowedOp_empty_iff (op : GraphOp V) :
    IsAllowedOp (∅ : Set (V × V)) op ↔ IsLCVDOp op := by
  cases op <;> simp [IsAllowedOp, IsLCVDOp]

/-- Reachability under local complementation alone (`LC`). -/
def LCReachable (Gs Gt : SimpleGraph V) : Prop :=
  ∃ ks : List V, applyLCs Gs ks = Gt

/-- Characterization of `LCReachable`. -/
theorem lcReachable_iff (Gs Gt : SimpleGraph V) :
    LCReachable Gs Gt ↔ ∃ ks : List V, applyLCs Gs ks = Gt := by
  rfl

/-- Reachability under local complementation and vertex deletion (`LC + VD`). -/
def LCVDReachable (Gs Gt : SimpleGraph V) : Prop :=
  ∃ ops : List (GraphOp V), (∀ op ∈ ops, IsLCVDOp op) ∧ applyOps Gs ops = Gt

/-- Characterization of `LCVDReachable`. -/
theorem lcvdReachable_iff (Gs Gt : SimpleGraph V) :
    LCVDReachable Gs Gt ↔
      ∃ ops : List (GraphOp V), (∀ op ∈ ops, IsLCVDOp op) ∧ applyOps Gs ops = Gt := by
  rfl

/-- **Definition 2.1 (`\label{def:gs-reach}`, `main.tex:590-593`)**: graph-state synthesis
reachability from `Gs` to `Gt` using local complementations, vertex deletions, and edge flips
in `D`. -/
def SynthReachable (D : Set (V × V)) (Gs Gt : SimpleGraph V) : Prop :=
  ∃ ops : List (GraphOp V), (∀ op ∈ ops, IsAllowedOp D op) ∧ applyOps Gs ops = Gt

/-- Characterization of `SynthReachable`. -/
theorem synthReachable_iff (D : Set (V × V)) (Gs Gt : SimpleGraph V) :
    SynthReachable D Gs Gt ↔
      ∃ ops : List (GraphOp V), (∀ op ∈ ops, IsAllowedOp D op) ∧ applyOps Gs ops = Gt := by
  rfl

/-- Bounded graph-state synthesis reachability in at most `d` allowed steps. -/
def SynthReachableIn (D : Set (V × V)) (d : ℕ) (Gs Gt : SimpleGraph V) : Prop :=
  ∃ ops : List (GraphOp V), ops.length ≤ d ∧ (∀ op ∈ ops, IsAllowedOp D op) ∧ applyOps Gs ops = Gt

/-- Characterization of `SynthReachableIn`. -/
theorem synthReachableIn_iff (D : Set (V × V)) (d : ℕ) (Gs Gt : SimpleGraph V) :
    SynthReachableIn D d Gs Gt ↔
      ∃ ops : List (GraphOp V), ops.length ≤ d ∧ (∀ op ∈ ops, IsAllowedOp D op) ∧
        applyOps Gs ops = Gt := by
  rfl

/-- `SynthReachable ∅` coincides with `LCVDReachable`. -/
theorem synthReachable_empty_iff (Gs Gt : SimpleGraph V) :
    SynthReachable (∅ : Set (V × V)) Gs Gt ↔ LCVDReachable Gs Gt := by
  constructor <;> rintro ⟨ops, hall, heq⟩ <;> exact ⟨ops, fun op h ↦ by
    simpa [isAllowedOp_empty_iff] using hall op h, heq⟩

/-- `LCReachable` is reflexive. -/
theorem lcReachable_refl (G : SimpleGraph V) : LCReachable G G :=
  ⟨[], rfl⟩

/-- `LCReachable` is symmetric (since each `LC_k` is an involution). -/
theorem lcReachable_symm {G₁ G₂ : SimpleGraph V} (h : LCReachable G₁ G₂) :
    LCReachable G₂ G₁ := by
  rcases h with ⟨ks, rfl⟩
  refine ⟨ks.reverse, ?_⟩
  induction ks generalizing G₁ with
  | nil => rfl
  | cons k ks ih =>
    simp only [applyLCs_cons, List.reverse_cons, applyLCs_append, applyLCs_nil]
    rw [ih (G₁ := localComp G₁ k), localComp_involutive]

/-- `LCReachable` is transitive. -/
theorem lcReachable_trans {G₁ G₂ G₃ : SimpleGraph V}
    (h₁ : LCReachable G₁ G₂) (h₂ : LCReachable G₂ G₃) : LCReachable G₁ G₃ := by
  rcases h₁ with ⟨ks₁, rfl⟩
  rcases h₂ with ⟨ks₂, rfl⟩
  exact ⟨ks₁ ++ ks₂, by rw [applyLCs_append]⟩

/-- Every LC-reachable target is LC+VD-reachable. -/
theorem lcvdReachable_of_lcReachable {Gs Gt : SimpleGraph V} (h : LCReachable Gs Gt) :
    LCVDReachable Gs Gt := by
  rcases h with ⟨ks, rfl⟩
  refine ⟨ks.map GraphOp.lc, ?_, applyOps_map_lc Gs ks⟩
  intro op hop
  rcases List.mem_map.mp hop with ⟨k, _, rfl⟩
  trivial

/-- Monotonicity of `SynthReachableIn` in the step bound `d`. -/
theorem synthReachableIn_mono {D : Set (V × V)} {d₁ d₂ : ℕ} {Gs Gt : SimpleGraph V}
    (hd : d₁ ≤ d₂) (h : SynthReachableIn D d₁ Gs Gt) : SynthReachableIn D d₂ Gs Gt := by
  rcases h with ⟨ops, hlen, hall, heq⟩
  exact ⟨ops, le_trans hlen hd, hall, heq⟩

/-- Unbounded synthesis reachability holds iff bounded reachability holds for some depth `d`. -/
theorem synthReachable_iff_exists_in (D : Set (V × V)) (Gs Gt : SimpleGraph V) :
    SynthReachable D Gs Gt ↔ ∃ d : ℕ, SynthReachableIn D d Gs Gt := by
  constructor
  · rintro ⟨ops, hall, heq⟩
    exact ⟨ops.length, ops, le_rfl, hall, heq⟩
  · rintro ⟨_, ops, _, hall, heq⟩
    exact ⟨ops, hall, heq⟩

/-! ### Postponing vertex deletions and isolated-vertex invariants (§3.2) -/

/-- Applying `applyVDs` followed by `vertexDelete` commutes with a single `vertexDelete`. -/
theorem vertexDelete_applyVDs_comm (G : SimpleGraph V) (k : V) (vds : List V) :
    vertexDelete (applyVDs G vds) k = applyVDs (vertexDelete G k) vds := by
  induction vds generalizing G with
  | nil => rfl
  | cons j vds ih =>
    simp only [applyVDs_cons]
    rw [ih, vertexDelete_comm]

/-- Any vertex appearing in `vds` is isolated in `applyVDs G vds`. -/
theorem isIsolated_applyVDs_of_mem (G : SimpleGraph V) {vds : List V} {k : V} (hk : k ∈ vds) :
    IsIsolated (applyVDs G vds) k := by
  induction vds generalizing G with
  | nil => cases hk
  | cons j vds ih =>
    simp only [List.mem_cons] at hk
    simp only [applyVDs_cons]
    rcases hk with rfl | hk'
    · rw [← vertexDelete_applyVDs_comm]
      exact isIsolated_vertexDelete_self _ _
    · exact ih _ hk'

/-- Local complementation at an already-deleted vertex in `vds` leaves `applyVDs G vds`
unchanged. -/
theorem localComp_applyVDs_of_mem (G : SimpleGraph V) {vds : List V} {j : V} (hj : j ∈ vds) :
    localComp (applyVDs G vds) j = applyVDs G vds :=
  localComp_of_isIsolated (isIsolated_applyVDs_of_mem G hj)

/-- Local complementation at a vertex `j ∉ vds` commutes past all vertex deletions in `vds`. -/
theorem localComp_applyVDs_of_notMem (G : SimpleGraph V) {vds : List V} {j : V} (hj : j ∉ vds) :
    localComp (applyVDs G vds) j = applyVDs (localComp G j) vds := by
  induction vds generalizing G with
  | nil => rfl
  | cons k vds ih =>
    have hjk : j ≠ k := fun h ↦ hj (h ▸ List.mem_cons_self)
    have hj' : j ∉ vds := fun h ↦ hj (List.mem_cons_of_mem _ h)
    simp only [applyVDs_cons]
    rw [ih _ hj', localComp_vertexDelete_comm G hjk]

/-- Isolated vertices remain isolated under `applyVDs`. -/
theorem isIsolated_applyVDs_of_isIsolated {G : SimpleGraph V} {vds : List V} {v : V}
    (hv : IsIsolated G v) : IsIsolated (applyVDs G vds) v := by
  induction vds generalizing G with
  | nil => exact hv
  | cons k vds ih =>
    exact ih (isIsolated_vertexDelete_of_isIsolated hv)

/-- Deduplicating a list of vertex deletions leaves the resulting graph unchanged. -/
theorem applyVDs_dedup [DecidableEq V] (G : SimpleGraph V) (vds : List V) :
    applyVDs G vds.dedup = applyVDs G vds := by
  induction vds generalizing G with
  | nil => rfl
  | cons k vds ih =>
    by_cases hk : k ∈ vds
    · rw [List.dedup_cons_of_mem hk, ih, applyVDs_cons, ← vertexDelete_applyVDs_comm]
      exact (vertexDelete_of_isIsolated (isIsolated_applyVDs_of_mem G hk)).symm
    · rw [List.dedup_cons_of_notMem hk, applyVDs_cons, applyVDs_cons, ih]

/-- Adding a deletion of a vertex that is already isolated in `applyVDs G vds` is a no-op. -/
theorem applyVDs_eq_of_subset_isolated {G : SimpleGraph V} {vds₁ vds₂ : List V}
    (hsub : ∀ k ∈ vds₁, k ∈ vds₂)
    (hiso : ∀ k ∈ vds₂, IsIsolated (applyVDs G vds₁) k) :
    applyVDs G vds₂ = applyVDs G vds₁ := by
  have hgen : ∀ (extra : List V) (H : SimpleGraph V),
      (∀ k ∈ extra, IsIsolated H k) → applyVDs H extra = H := by
    intro extra
    induction extra with
    | nil => intro H _; rfl
    | cons k extra ih =>
      intro H hH
      simp only [applyVDs_cons]
      rw [vertexDelete_of_isIsolated (hH k List.mem_cons_self)]
      exact ih H (fun j hj ↦ hH j (List.mem_cons_of_mem _ hj))
  have hcomm : ∀ (l₁ l₂ : List V) (H : SimpleGraph V),
      applyVDs (applyVDs H l₁) l₂ = applyVDs (applyVDs H l₂) l₁ := by
    intro l₁ l₂
    induction l₁ with
    | nil => intro _; rfl
    | cons k l₁ ih =>
      intro H
      simp only [applyVDs_cons]
      rw [ih (vertexDelete H k), ← vertexDelete_applyVDs_comm]
  have h1 : applyVDs (applyVDs G vds₁) vds₂ = applyVDs G vds₁ := hgen vds₂ _ hiso
  have h2 : applyVDs (applyVDs G vds₂) vds₁ = applyVDs G vds₂ :=
    hgen vds₁ _ (fun k hk ↦ isIsolated_applyVDs_of_mem G (hsub k hk))
  rw [← h2, ← hcomm vds₁ vds₂ G, h1]

/-- **Postponement of vertex deletions (`main.tex:775`)**: any LC+VD sequence transforming `Gs`
into `Gt` can be rewritten as a sequence of local complementations `lcs` followed by a
duplicate-free list of vertex deletions `vds`, every element of which is isolated in `Gt`. -/
theorem lcvd_postpone_vertexDelete {Gs Gt : SimpleGraph V}
    (h : LCVDReachable Gs Gt) :
    ∃ (lcs vds : List V), vds.Nodup ∧ (∀ k ∈ vds, IsIsolated Gt k) ∧
      applyVDs (applyLCs Gs lcs) vds = Gt := by
  classical
  rcases h with ⟨ops, hall, rfl⟩
  suffices hraw : ∃ (lcs vds : List V), applyVDs (applyLCs Gs lcs) vds = applyOps Gs ops by
    rcases hraw with ⟨lcs, vds, heq⟩
    refine ⟨lcs, vds.dedup, List.nodup_dedup vds, ?_, ?_⟩
    · intro k hk
      rw [← heq]
      exact isIsolated_applyVDs_of_mem _ ((List.mem_dedup).mp hk)
    · rw [applyVDs_dedup, heq]
  induction ops using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl⟩
  | append_singleton ops op ih =>
    have hall_ops : ∀ x ∈ ops, IsLCVDOp x := fun x hx ↦ hall x (List.mem_append_left _ hx)
    have hop : IsLCVDOp op := hall op (List.mem_append_right _ List.mem_cons_self)
    rcases ih hall_ops with ⟨lcs, vds, heq⟩
    rw [applyOps_append, applyOps_cons, applyOps_nil, ← heq]
    cases op with
    | lc j =>
      rw [applyOp_lc]
      by_cases hj : j ∈ vds
      · rw [localComp_applyVDs_of_mem _ hj]
        exact ⟨lcs, vds, rfl⟩
      · rw [localComp_applyVDs_of_notMem _ hj]
        refine ⟨lcs ++ [j], vds, ?_⟩
        rw [applyLCs_append, applyLCs_cons, applyLCs_nil]
    | vd k =>
      refine ⟨lcs, vds ++ [k], ?_⟩
      rw [applyOp_vd, applyVDs_append, applyVDs_cons, applyVDs_nil]
    | ef _ _ => exact hop.elim
    | id => exact hop.elim

/-- Isolated vertices of `Gs` remain isolated in any LC+VD-reachable graph `Gt`. -/
theorem isIsolated_of_lcvdReachable {Gs Gt : SimpleGraph V}
    (h : LCVDReachable Gs Gt) {v : V} (hv : IsIsolated Gs v) : IsIsolated Gt v := by
  rcases lcvd_postpone_vertexDelete h with ⟨lcs, vds, _, _, rfl⟩
  apply isIsolated_applyVDs_of_isIsolated
  have hlc : ∀ (ks : List V) (H : SimpleGraph V),
      IsIsolated H v → IsIsolated (applyLCs H ks) v := by
    intro ks
    induction ks with
    | nil => intro _ hH; exact hH
    | cons k ks ih => intro H hH; exact ih _ (isIsolated_localComp_of_isIsolated hH)
  exact hlc lcs Gs hv

/-- **Section 3.2 Footnote (`main.tex:750`)**: if `Gs` has an isolated vertex that is not
isolated in `Gt`, then `Gt` is unreachable from `Gs` under LC+VD. -/
theorem not_lcvdReachable_of_isolated_to_nonisolated {Gs Gt : SimpleGraph V}
    {v : V} (hvs : IsIsolated Gs v) (hvt : ¬IsIsolated Gt v) : ¬LCVDReachable Gs Gt :=
  fun h ↦ hvt (isIsolated_of_lcvdReachable h hvs)

/-- **Section 2.2 Remark (`main.tex:595`)**: if edge flips are allowed on all unordered pairs
(i.e. `D = Set.univ`), then any target graph `Gt` on a finite vertex type `V` is synthesizable
from any source graph `Gs`. -/
theorem synthReachable_all_edgeFlips [Finite V] (Gs Gt : SimpleGraph V) :
    SynthReachable (Set.univ : Set (V × V)) Gs Gt := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let allPairs : Finset (Sym2 V) := Finset.univ.image fun p : V × V ↦ s(p.1, p.2)
  let diffEdges : Finset (Sym2 V) :=
    allPairs.filter fun e ↦ ¬e.IsDiag ∧ (e ∈ Gs.edgeSet ↔ e ∉ Gt.edgeSet)
  suffices hgen : ∀ (S : Finset (Sym2 V)) (G : SimpleGraph V),
      (∀ e ∈ S, ¬e.IsDiag) →
      (∀ u v, u ≠ v → (G.Adj u v ↔ if s(u, v) ∈ S then ¬Gt.Adj u v else Gt.Adj u v)) →
      SynthReachable (Set.univ : Set (V × V)) G Gt by
    refine hgen diffEdges Gs (fun e he ↦ (Finset.mem_filter.mp he).2.1) ?_
    intro u v huv
    have hmem : s(u, v) ∈ allPairs :=
      Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
    simp only [diffEdges, Finset.mem_filter, hmem, true_and, Sym2.mk_isDiag_iff,
      SimpleGraph.mem_edgeSet]
    by_cases hgt : Gt.Adj u v <;> by_cases hgs : Gs.Adj u v <;> simp [huv, hgt, hgs]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro G _ hG
    refine ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, ?_⟩
    ext u v
    by_cases huv : u = v
    · subst huv
      simp
    · simpa using hG u v huv
  | @insert e S heS ih =>
    intro G hnd hG
    obtain ⟨a, b⟩ := e
    have hstep : ∀ u v, u ≠ v →
        ((edgeFlip G a b).Adj u v ↔ if s(u, v) ∈ S then ¬Gt.Adj u v else Gt.Adj u v) := by
      intro u v huv
      by_cases hp : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · have hseq : s(u, v) = s(a, b) := by
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        have hnotS : s(u, v) ∉ S := hseq ▸ heS
        have hin : s(u, v) ∈ insert s(a, b) S := hseq ▸ Finset.mem_insert_self _ _
        have hflip : (edgeFlip G a b).Adj u v ↔ ¬G.Adj u v := by
          rw [edgeFlip_adj]
          simp [huv, hp]
        simp only [hflip, hG u v huv, hin, hnotS, ↓reduceIte, not_not]
      · have hsne : s(u, v) ≠ s(a, b) := by
          intro hseq
          rw [Sym2.eq_iff] at hseq
          exact hp hseq
        simp only [edgeFlip_adj_of_ne G hp, hG u v huv, Finset.mem_insert, hsne, false_or]
    rcases ih (edgeFlip G a b) (fun x hx ↦ hnd x (Finset.mem_insert_of_mem hx)) hstep with
      ⟨ops, hall, heq⟩
    refine ⟨GraphOp.ef a b :: ops, ?_, ?_⟩
    · intro op hop
      rcases List.mem_cons.mp hop with rfl | hop'
      · simp
      · exact hall op hop'
    · simpa [applyOps_cons, applyOp_ef] using heq

end Synthesis

/-! ### Concrete paper examples (Figure 2, Example 2.1, and Observation 2 counterexample) -/

section PaperExamples

/-- Helper constructing a `SimpleGraph (Fin n)` from a list of undirected edges. -/
def graphOfEdges (n : ℕ) (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `graphOfEdges`. -/
theorem graphOfEdges_adj (n : ℕ) (edges : List (Fin n × Fin n)) (u v : Fin n) :
    (graphOfEdges n edges).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges) := by
  rfl

/-- Decidability of adjacency for `graphOfEdges`. -/
instance instDecidableRelGraphOfEdges (n : ℕ) (edges : List (Fin n × Fin n)) :
    DecidableRel (graphOfEdges n edges).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges))
    (graphOfEdges_adj n edges u v).symm

/-- Figure 2b (`\label{fig:example-graph1}`, `main.tex:400-411`): empty graph `G₁` on `4`
vertices. -/
def fig2G1 : SimpleGraph (Fin 4) := graphOfEdges 4 []

/-- Figure 2c (`\label{fig:example-graph2}`, `main.tex:412-426`): star graph `G₂` centered at
vertex `0` with edges `(0,1), (0,2), (0,3)`. -/
def fig2G2 : SimpleGraph (Fin 4) := graphOfEdges 4 [(0, 1), (0, 2), (0, 3)]

/-- Figure 2d (`\label{fig:lc-example}`, `main.tex:427-444`): complete graph `G₃ = LC₀(G₂)` on
`4` vertices. -/
def fig2G3 : SimpleGraph (Fin 4) :=
  graphOfEdges 4 [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (1, 3)]

/-- Figure 2e (`\label{fig:vd-example}`, `main.tex:445-459`): triangle `G₄ = VD₂(G₃)` on
vertices `{0, 1, 3}` with vertex `2` isolated. -/
def fig2G4 : SimpleGraph (Fin 4) := graphOfEdges 4 [(0, 1), (0, 3), (1, 3)]

/-- Adjacency characterization for `fig2G1`. -/
theorem fig2G1_adj (u v : Fin 4) : fig2G1.Adj u v ↔ False := by
  simp [fig2G1, graphOfEdges_adj]

/-- Decidable adjacency for `fig2G1`. -/
instance instDecidableRelFig2G1 : DecidableRel fig2G1.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig2G1_adj u v)

/-- Adjacency characterization for `fig2G2`. -/
theorem fig2G2_adj (u v : Fin 4) :
    fig2G2.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ ([(0, 1), (0, 2), (0, 3)] : List (Fin 4 × Fin 4)) ∨
      (v, u) ∈ ([(0, 1), (0, 2), (0, 3)] : List (Fin 4 × Fin 4))) := by
  rfl

/-- Decidable adjacency for `fig2G2`. -/
instance instDecidableRelFig2G2 : DecidableRel fig2G2.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig2G2_adj u v)

/-- Adjacency characterization for `fig2G3`. -/
theorem fig2G3_adj (u v : Fin 4) :
    fig2G3.Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> simp [fig2G3, graphOfEdges_adj]

/-- Decidable adjacency for `fig2G3`. -/
instance instDecidableRelFig2G3 : DecidableRel fig2G3.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig2G3_adj u v)

/-- Adjacency characterization for `fig2G4`. -/
theorem fig2G4_adj (u v : Fin 4) :
    fig2G4.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ ([(0, 1), (0, 3), (1, 3)] : List (Fin 4 × Fin 4)) ∨
      (v, u) ∈ ([(0, 1), (0, 3), (1, 3)] : List (Fin 4 × Fin 4))) := by
  rfl

/-- Decidable adjacency for `fig2G4`. -/
instance instDecidableRelFig2G4 : DecidableRel fig2G4.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig2G4_adj u v)

/-- Verification of Figure 2d: `LC₀(G₂) = G₃`. -/
theorem fig2_lc_example : localComp fig2G2 0 = fig2G3 := by
  ext u v
  simp only [localComp_adj, fig2G2_adj, fig2G3_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- Verification of Figure 2e: `VD₂(G₃) = G₄`. -/
theorem fig2_vd_example : vertexDelete fig2G3 2 = fig2G4 := by
  ext u v
  simp only [vertexDelete_adj, fig2G3_adj, fig2G4_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- Example 2.1 (`\label{ex:secret-sharing}`, `main.tex:543-584`): 6-node source graph `G_s`
with vertices `0, 1(C), 2(B), 3(A), 4, 5(D)` and edges `(3,0), (0,2), (3,1), (3,4), (4,5)`. -/
def secretSharingSource : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(3, 0), (0, 2), (3, 1), (3, 4), (4, 5)]

/-- Example 2.1 (`\label{ex:secret-sharing}`, `main.tex:543-584`): 6-node target GHZ star graph
`G_GHZ` centered at `3(A)` with leaves `2(B), 1(C), 5(D)` and isolated nodes `0, 4`. -/
def secretSharingTarget : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(3, 2), (3, 1), (3, 5)]

/-- Adjacency characterization for `secretSharingSource`. -/
theorem secretSharingSource_adj (u v : Fin 6) :
    secretSharingSource.Adj u v ↔
      u ≠ v ∧ ((u, v) ∈ ([(3, 0), (0, 2), (3, 1), (3, 4), (4, 5)] : List (Fin 6 × Fin 6)) ∨
        (v, u) ∈ ([(3, 0), (0, 2), (3, 1), (3, 4), (4, 5)] : List (Fin 6 × Fin 6))) := by
  rfl

/-- Decidable adjacency for `secretSharingSource`. -/
instance instDecidableRelSecretSharingSource : DecidableRel secretSharingSource.Adj :=
  fun u v ↦ decidable_of_iff' _ (secretSharingSource_adj u v)

/-- Adjacency characterization for `secretSharingTarget`. -/
theorem secretSharingTarget_adj (u v : Fin 6) :
    secretSharingTarget.Adj u v ↔
      u ≠ v ∧ ((u, v) ∈ ([(3, 2), (3, 1), (3, 5)] : List (Fin 6 × Fin 6)) ∨
        (v, u) ∈ ([(3, 2), (3, 1), (3, 5)] : List (Fin 6 × Fin 6))) := by
  rfl

/-- Decidable adjacency for `secretSharingTarget`. -/
instance instDecidableRelSecretSharingTarget : DecidableRel secretSharingTarget.Adj :=
  fun u v ↦ decidable_of_iff' _ (secretSharingTarget_adj u v)

/-- Explicit 4-step LC+VD synthesis for Example 2.1:
`applyOps G_s [LC₀, LC₄, VD₀, VD₄] = G_GHZ`. -/
theorem secretSharing_ops_eq :
    applyOps secretSharingSource [.lc 0, .lc 4, .vd 0, .vd 4] = secretSharingTarget := by
  ext u v
  simp only [applyOps_cons, applyOps_nil, applyOp_lc, applyOp_vd, vertexDelete_adj, localComp_adj,
    secretSharingSource_adj, secretSharingTarget_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- Example 2.1: `G_GHZ` is synthesizable from `G_s` under
LC+VD in at most `4` steps. -/
theorem secretSharing_synthesizable :
    SynthReachableIn (∅ : Set (Fin 6 × Fin 6)) 4 secretSharingSource secretSharingTarget := by
  refine ⟨[.lc 0, .lc 4, .vd 0, .vd 4], by decide, ?_, secretSharing_ops_eq⟩
  intro op hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl <;> simp

/-- **Formalization Note counterexample for Section 3.2 Observation 2 (`main.tex:750`)**:
Even when the source graph `G_s = K_2` (`⊤ : SimpleGraph (Fin 2)`) has no isolated vertices
and the target graph `G_t = ⊥` has `Δ = 2` isolated vertices, a single vertex deletion `[VD₀]`
(length `1 < 2 = Δ`, omitting vertex `1`) already transforms `G_s` into `G_t`. Thus fewer than
`Δ` vertex deletions can suffice, though deleting all `Δ` isolated vertices of `G_t` always
works as an upper bound. -/
theorem obs2_literal_counterexample :
    (∀ v : Fin 2, ¬IsIsolated (⊤ : SimpleGraph (Fin 2)) v) ∧
    (isolatedFinset (⊥ : SimpleGraph (Fin 2))).card = 2 ∧
    applyVDs (⊤ : SimpleGraph (Fin 2)) [0] = (⊥ : SimpleGraph (Fin 2)) ∧
    ([0] : List (Fin 2)).length < (isolatedFinset (⊥ : SimpleGraph (Fin 2))).card := by
  have hiso : isolatedFinset (⊥ : SimpleGraph (Fin 2)) = Finset.univ := by
    ext v
    simp [isIsolated_iff]
  have hcard : (isolatedFinset (⊥ : SimpleGraph (Fin 2))).card = 2 := by
    rw [hiso]
    simp
  refine ⟨?_, hcard, ?_, by rw [hcard]; decide⟩
  · intro v hv
    fin_cases v
    · exact hv 1 (by simp)
    · exact hv 0 (by simp)
  · ext u v
    simp only [applyVDs_cons, applyVDs_nil, vertexDelete_adj, SimpleGraph.top_adj,
      SimpleGraph.bot_adj]
    fin_cases u <;> fin_cases v <;> decide

end PaperExamples

end Papers.arxiv_2309_03593
