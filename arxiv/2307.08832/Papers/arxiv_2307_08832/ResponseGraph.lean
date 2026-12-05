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

public import Papers.arxiv_2307_08832.Defs

import Mathlib.Data.List.Nodup

/-!
# Response Graph and Cycle-Breaking Tree Property

This module formalizes Definition 2.1 (Response Graph) and Lemma 2.2 of
Arndt, Ascher, and Pruhs (`arXiv:2307.08832`).

For a unit-capacity instance (`a_j = 1`, `c_j = k`) with injective adversary assignment `τ` and
online assignment `σ`, the response graph `G = (S ∪ R, E_OPT ∪ E_ON)` is a bipartite multigraph
whose edges are adversary edges `(r_i, s_{τ(i)})` and online edges `(s_{σ(i)}, r_i)`, each
weighted by the metric distance between its endpoints. Because every vertex has in-degree at
most `1` under the orientation `r_i → s_{τ(i)}` and `s_{σ(i)} → r_i`, deleting the online edge
`(s_{σ(i)}, r_i)` leaves `r_i` with in-degree `0`, so its connected component is acyclic (a tree).

## Main definitions

* `Papers.arxiv_2307_08832.RespVertex`: vertices `S ∪ R = Fin m ⊕ Fin n` of the response graph.
* `Papers.arxiv_2307_08832.RespEdge`: tagged adversary edges `opt i` and online edges `on i`.
* `Papers.arxiv_2307_08832.RespEdge.weight`: metric distance weight of an edge in `G`.
* `Papers.arxiv_2307_08832.RespWalk`: undirected walks in any edge subset `E` of `G`.
* `Papers.arxiv_2307_08832.InCycle`: predicate that a vertex lies on a cycle in `E`.
* `Papers.arxiv_2307_08832.ComponentIsTree`: predicate that the connected component of a vertex
  in `E` is acyclic (contains no cycle).

## Main results

* `Papers.arxiv_2307_08832.componentIsTree_after_delete_onlineEdge`: for any request `r_i`
  (generalizing Lemma `lemma:2.4`), the connected component of `r_i` in `G - (s_{σ(i)}, r_i)` is
  a tree.
* `Papers.arxiv_2307_08832.component_eq_and_isTree_of_inCycle`: if request `r_i` lies in a cycle
  in `G` (`lemma:2.4`), then `G - (s_{σ(i)}, r_i)` preserves the connected component of `r_i` and
  makes it a tree.
-/

public section

namespace Papers.arxiv_2307_08832

/-- Vertices of the response graph `G = (S ∪ R, E)`: `Sum.inl s` represents server site `s` and
`Sum.inr r` represents request `r`. -/
abbrev RespVertex (m n : ℕ) : Type := Fin m ⊕ Fin n

/-- Edges of the response graph `G`: adversary edges `opt i = (r_i, s_{τ(i)})` and online edges
`on i = (s_{σ(i)}, r_i)`. Keeping adversary and online edges distinct preserves parallel edges
when `σ i = τ i`. -/
inductive RespEdge (n : ℕ) : Type
  /-- Adversary edge `(r_i, s_{τ(i)})`. -/
  | opt (req : Fin n) : RespEdge n
  /-- Online edge `(s_{σ(i)}, r_i)`. -/
  | on (req : Fin n) : RespEdge n
  deriving DecidableEq

/-- Metric-space location of a vertex in the response graph. -/
def RespVertex.loc {M : Type*} (I : TransportationInstance M) :
    RespVertex I.numServers I.numRequests → M
  | Sum.inl s => I.serverLoc s
  | Sum.inr r => I.reqLoc r

/-- Directed source endpoint of a response-graph edge: request `r_i` for `opt i`, server `s_{σ(i)}`
for `on i`. -/
def RespEdge.src {m n : ℕ} (σ : Fin n → Fin m) : RespEdge n → RespVertex m n
  | .opt i => Sum.inr i
  | .on i => Sum.inl (σ i)

/-- Directed target endpoint of a response-graph edge: server `s_{τ(i)}` for `opt i`, request `r_i`
for `on i`. -/
def RespEdge.tgt {m n : ℕ} (τ : Fin n → Fin m) : RespEdge n → RespVertex m n
  | .opt i => Sum.inl (τ i)
  | .on i => Sum.inr i

/-- Source endpoint of an adversary edge `opt i`. -/
@[simp]
theorem RespEdge.src_opt {m n : ℕ} (σ : Fin n → Fin m) (i : Fin n) :
    (RespEdge.opt i).src σ = Sum.inr i := by rfl

/-- Source endpoint of an online edge `on i`. -/
@[simp]
theorem RespEdge.src_on {m n : ℕ} (σ : Fin n → Fin m) (i : Fin n) :
    (RespEdge.on i).src σ = Sum.inl (σ i) := by rfl

/-- Target endpoint of an adversary edge `opt i`. -/
@[simp]
theorem RespEdge.tgt_opt {m n : ℕ} (τ : Fin n → Fin m) (i : Fin n) :
    (RespEdge.opt i).tgt τ = Sum.inl (τ i) := by rfl

/-- Target endpoint of an online edge `on i`. -/
@[simp]
theorem RespEdge.tgt_on {m n : ℕ} (τ : Fin n → Fin m) (i : Fin n) :
    (RespEdge.on i).tgt τ = Sum.inr i := by rfl

/-- Metric distance weight of an edge in the response graph (Definition 2.1). -/
def RespEdge.weight {M : Type*} [PseudoMetricSpace M] (I : TransportationInstance M)
    (τ σ : Fin I.numRequests → Fin I.numServers) (e : RespEdge I.numRequests) : ℝ :=
  dist (RespVertex.loc I (e.src σ)) (RespVertex.loc I (e.tgt τ))

/-- Every edge of the response graph connects a request vertex to a server vertex, so its
endpoints are distinct. -/
theorem RespEdge.src_ne_tgt {m n : ℕ} (τ σ : Fin n → Fin m) (e : RespEdge n) :
    e.src σ ≠ e.tgt τ := by
  cases e <;> simp [RespEdge.src, RespEdge.tgt]

/-- When `τ` is injective (unit offline capacities), every vertex of the response graph has at
most one incoming directed edge. -/
theorem RespEdge.incoming_unique {m n : ℕ} {τ : Fin n → Fin m} (hτ : Function.Injective τ)
    {e₁ e₂ : RespEdge n} (h : e₁.tgt τ = e₂.tgt τ) : e₁ = e₂ := by
  cases e₁ <;> cases e₂
  · simp only [RespEdge.tgt, Sum.inl.injEq] at h
    exact congrArg RespEdge.opt (hτ h)
  · simp [RespEdge.tgt] at h
  · simp [RespEdge.tgt] at h
  · simp only [RespEdge.tgt, Sum.inr.injEq] at h
    exact congrArg RespEdge.on h

/-- Edge weight of an adversary edge `opt i` is `d(r_i, s_{τ(i)})`. -/
theorem RespEdge.weight_opt {M : Type*} [PseudoMetricSpace M] (I : TransportationInstance M)
    (τ σ : Fin I.numRequests → Fin I.numServers) (i : Fin I.numRequests) :
    (RespEdge.opt i).weight I τ σ = dist (I.reqLoc i) (I.serverLoc (τ i)) := by
  rfl

/-- Edge weight of an online edge `on i` is `d(s_{σ(i)}, r_i)`. -/
theorem RespEdge.weight_on {M : Type*} [PseudoMetricSpace M] (I : TransportationInstance M)
    (τ σ : Fin I.numRequests → Fin I.numServers) (i : Fin I.numRequests) :
    (RespEdge.on i).weight I τ σ = dist (I.serverLoc (σ i)) (I.reqLoc i) := by
  rfl

/-- An undirected walk in the subgraph of the response graph with edge set `E`. Each step
traverses an edge `e ∈ E` either forward (`src → tgt`) or backward (`tgt → src`). -/
inductive RespWalk {m n : ℕ} (τ σ : Fin n → Fin m) (E : Set (RespEdge n)) :
    RespVertex m n → RespVertex m n → Type
  /-- Empty walk at vertex `v`. -/
  | nil (v : RespVertex m n) : RespWalk τ σ E v v
  /-- Prepend a single undirected step along edge `e ∈ E`. -/
  | cons {u v w : RespVertex m n} (e : RespEdge n) (he : e ∈ E)
      (hstep : (e.src σ = u ∧ e.tgt τ = v) ∨ (e.tgt τ = u ∧ e.src σ = v))
      (tail : RespWalk τ σ E v w) : RespWalk τ σ E u w

namespace RespWalk

variable {m n : ℕ} {τ σ : Fin n → Fin m} {E : Set (RespEdge n)}

/-- The list of edges traversed by a walk. -/
def edges : ∀ {u v : RespVertex m n}, RespWalk τ σ E u v → List (RespEdge n)
  | _, _, .nil _ => []
  | _, _, .cons e _ _ tail => e :: tail.edges

/-- Empty walk has empty edge list. -/
@[simp]
theorem edges_nil (v : RespVertex m n) :
    (RespWalk.nil (τ := τ) (σ := σ) (E := E) v).edges = [] := by
  rfl

/-- Cons walk prepends its edge to the tail edge list. -/
@[simp]
theorem edges_cons {u v w : RespVertex m n} (e : RespEdge n) (he : e ∈ E)
    (hstep : (e.src σ = u ∧ e.tgt τ = v) ∨ (e.tgt τ = u ∧ e.src σ = v))
    (tail : RespWalk τ σ E v w) :
    (RespWalk.cons e he hstep tail).edges = e :: tail.edges := by
  rfl

/-- Concatenation of two walks. -/
def append : ∀ {u v w : RespVertex m n},
    RespWalk τ σ E u v → RespWalk τ σ E v w → RespWalk τ σ E u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e he hs tail, q => .cons e he hs (tail.append q)

/-- Reversal of an undirected walk. -/
def reverse : ∀ {u v : RespVertex m n}, RespWalk τ σ E u v → RespWalk τ σ E v u
  | _, _, .nil v => .nil v
  | _, _, .cons e he hs tail =>
      tail.reverse.append (.cons e he (hs.imp And.symm And.symm).symm (.nil _))

/-- Predicate that a walk has no immediate edge backtracking (`e` followed immediately by `e`). -/
def IsNonBacktracking : ∀ {u v : RespVertex m n}, RespWalk τ σ E u v → Prop
  | _, _, .nil _ => True
  | _, _, .cons _ _ _ (.nil _) => True
  | _, _, .cons e₁ _ _ (.cons e₂ he₂ hs₂ tail) =>
      e₁ ≠ e₂ ∧ (RespWalk.cons e₂ he₂ hs₂ tail).IsNonBacktracking

/-- Explicit step-level forwardness predicate: every step goes from `src` to `tgt`. -/
def AllForward : ∀ {u v : RespVertex m n}, RespWalk τ σ E u v → Prop
  | _, _, .nil _ => True
  | u, _, .cons (v := v) e _ _ tail => (e.src σ = u ∧ e.tgt τ = v) ∧ tail.AllForward

/-- Every walk in `E` lifts to any larger edge set `E' ⊇ E`. -/
def mapMono {E' : Set (RespEdge n)} (hsub : E ⊆ E') :
    ∀ {u v : RespVertex m n}, RespWalk τ σ E u v → RespWalk τ σ E' u v
  | _, _, .nil v => .nil v
  | _, _, .cons e he hs tail => .cons e (hsub he) hs (tail.mapMono hsub)

/-- Edge list of concatenated walks is the concatenation of edge lists. -/
theorem edges_append {u v w : RespVertex m n} (p : RespWalk τ σ E u v)
    (q : RespWalk τ σ E v w) : (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil _ => rfl
  | cons e he hs tail ih =>
    simp [append, edges, ih]

/-- Edge list of a reversed walk is the reverse of its edge list. -/
theorem edges_reverse {u v : RespVertex m n} (p : RespWalk τ σ E u v) :
    p.reverse.edges = p.edges.reverse := by
  induction p with
  | nil _ => rfl
  | cons e he hs tail ih =>
    simp [reverse, edges, edges_append, ih]

/-- Every edge-simple (`Nodup`) walk is non-backtracking. -/
theorem isNonBacktracking_of_nodup {u v : RespVertex m n} {p : RespWalk τ σ E u v}
    (h : p.edges.Nodup) : p.IsNonBacktracking := by
  induction p with
  | nil _ => trivial
  | cons e₁ he₁ hs₁ tail ih =>
    cases tail with
    | nil _ => trivial
    | cons e₂ he₂ hs₂ tail' =>
      rw [edges, List.nodup_cons] at h
      refine ⟨fun heq ↦ h.1 (by simp [edges, heq]), ih h.2⟩

/-- Concatenation of two all-forward walks is all-forward. -/
theorem allForward_append {u v w : RespVertex m n} {p : RespWalk τ σ E u v}
    {q : RespWalk τ σ E v w} (hp : p.AllForward) (hq : q.AllForward) :
    (p.append q).AllForward := by
  induction p with
  | nil _ => exact hq
  | cons e he hs tail ih =>
    exact ⟨hp.1, ih hp.2 hq⟩

private theorem step_eq_of_same_edge {u v w : RespVertex m n} {e : RespEdge n}
    (h₁ : (e.src σ = u ∧ e.tgt τ = v) ∨ (e.tgt τ = u ∧ e.src σ = v))
    (h₂ : (e.src σ = v ∧ e.tgt τ = w) ∨ (e.tgt τ = v ∧ e.src σ = w)) :
    u = w := by
  have hne := RespEdge.src_ne_tgt τ σ e
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · exact absurd h2a hne
  · exact h2b
  · exact h2b
  · exact absurd h2a.symm hne

/-- Every undirected walk between `u` and `v` can be simplified to a non-backtracking walk
between `u` and `v`. -/
theorem exists_nonBacktracking {u v : RespVertex m n} (p : RespWalk τ σ E u v) :
    ∃ q : RespWalk τ σ E u v, q.IsNonBacktracking := by
  suffices ∀ (k : ℕ) {u v : RespVertex m n} (p : RespWalk τ σ E u v),
      p.edges.length ≤ k → ∃ q : RespWalk τ σ E u v, q.IsNonBacktracking from
    this p.edges.length p le_rfl
  intro k
  induction k with
  | zero =>
    intro u v p hlen
    cases p with
    | nil _ => exact ⟨.nil _, trivial⟩
    | cons _ _ _ _ => simp [edges] at hlen
  | succ k ih =>
    intro u v p hlen
    cases p with
    | nil _ => exact ⟨.nil _, trivial⟩
    | cons e₁ he₁ hs₁ tail =>
      have htail_len : tail.edges.length ≤ k := by
        simp [edges] at hlen
        omega
      rcases ih tail htail_len with ⟨q, hq⟩
      cases q with
      | nil _ => exact ⟨.cons e₁ he₁ hs₁ (.nil _), trivial⟩
      | cons e₂ he₂ hs₂ q' =>
        by_cases heq : e₁ = e₂
        · subst heq
          have huw : u = _ := step_eq_of_same_edge hs₁ hs₂
          subst huw
          cases q' with
          | nil _ => exact ⟨.nil _, trivial⟩
          | cons e₃ he₃ hs₃ q'' =>
            exact ⟨.cons e₃ he₃ hs₃ q'', hq.2⟩
        · exact ⟨.cons e₁ he₁ hs₁ (.cons e₂ he₂ hs₂ q'), heq, hq⟩

/-- If `e₀` enters `u` and `p` is a non-backtracking walk starting at `u` whose first edge is
not `e₀`, then every step of `p` is forward. -/
theorem allForward_of_prev_incoming (hτ : Function.Injective τ) :
    ∀ {u v : RespVertex m n} (p : RespWalk τ σ E u v) (e₀ : RespEdge n),
      e₀.tgt τ = u →
      (∀ e₁, p.edges.head? = some e₁ → e₁ ≠ e₀) →
      p.IsNonBacktracking →
      p.AllForward
  | _, _, .nil _, _, _, _, _ => trivial
  | u, _, .cons (v := v') e he hs tail, e₀, he₀, hhead, hnb => by
    have hne : e ≠ e₀ := hhead e rfl
    have hfwd : e.src σ = u ∧ e.tgt τ = v' := by
      rcases hs with h | ⟨htgt, _⟩
      · exact h
      · exact absurd (RespEdge.incoming_unique hτ (htgt.trans he₀.symm)) hne
    refine ⟨hfwd, allForward_of_prev_incoming hτ tail e hfwd.2 ?_ ?_⟩
    · intro e₂ he₂
      cases tail with
      | nil _ => simp [edges] at he₂
      | cons e' _ _ _ =>
        simp only [edges, List.head?_cons, Option.some.injEq] at he₂
        subst he₂
        exact hnb.1.symm
    · cases tail with
      | nil _ => trivial
      | cons _ _ _ _ => exact hnb.2

/-- Any non-backtracking walk starting at a vertex `r` with no incoming edges in `E` is
all-forward. -/
theorem allForward_of_no_incoming (hτ : Function.Injective τ)
    {r v : RespVertex m n} (hno : ∀ e ∈ E, e.tgt τ ≠ r)
    (p : RespWalk τ σ E r v) (hnb : p.IsNonBacktracking) :
    p.AllForward := by
  cases p with
  | nil _ => trivial
  | @cons _ v' _ e he hs tail =>
    have hfwd : e.src σ = r ∧ e.tgt τ = v' := by
      rcases hs with h | ⟨htgt, _⟩
      · exact h
      · exact absurd htgt (hno e he)
    refine ⟨hfwd, allForward_of_prev_incoming hτ tail e hfwd.2 ?_ ?_⟩
    · intro e₂ he₂
      cases tail with
      | nil _ => simp [edges] at he₂
      | cons e' _ _ _ =>
        simp only [edges, List.head?_cons, Option.some.injEq] at he₂
        subst he₂
        exact hnb.1.symm
    · cases tail with
      | nil _ => trivial
      | cons _ _ _ _ => exact hnb.2

/-- A nonempty all-forward walk decomposes as a prefix walk followed by a single final forward
edge entering its endpoint. -/
theorem exists_snoc_of_allForward :
    ∀ {u v : RespVertex m n} (p : RespWalk τ σ E u v),
      p.edges ≠ [] → p.AllForward →
      ∃ (w : RespVertex m n) (e : RespEdge n), e ∈ E ∧
        ∃ (q : RespWalk τ σ E u w),
          e.src σ = w ∧ e.tgt τ = v ∧ q.AllForward ∧ p.edges = q.edges ++ [e]
  | _, _, .nil _, hne, _ => absurd rfl hne
  | u, _, .cons e he _ (.nil _), _, hfwd =>
      ⟨u, e, he, .nil u, hfwd.1.1, hfwd.1.2, trivial, rfl⟩
  | _, _, .cons e he hs (.cons e' he' hs' tail), _, hfwd => by
      obtain ⟨w, elast, helast, q, hsrc, htgt, hqfwd, hedges⟩ :=
        exists_snoc_of_allForward (.cons e' he' hs' tail) (by simp [edges]) hfwd.2
      refine ⟨w, elast, helast, .cons e he hs q, hsrc, htgt, ⟨hfwd.1, hqfwd⟩, ?_⟩
      change e :: (RespWalk.cons e' he' hs' tail).edges = e :: (q.edges ++ [elast])
      rw [hedges]

/-- Every edge of a walk belongs to `E`. -/
theorem mem_of_mem_edges :
    ∀ {u v : RespVertex m n} (p : RespWalk τ σ E u v) {e : RespEdge n},
      e ∈ p.edges → e ∈ E
  | _, _, .nil _, _, h => by simp [edges] at h
  | _, _, .cons e' he' _ tail, e, h => by
      simp only [edges, List.mem_cons] at h
      rcases h with rfl | htail
      · exact he'
      · exact mem_of_mem_edges tail htail

/-- If a walk `p` avoids edge `e₀`, it restricts to a walk in `E \ {e₀}`. -/
def restrictDiff {e₀ : RespEdge n} :
    ∀ {u v : RespVertex m n} (p : RespWalk τ σ E u v),
      e₀ ∉ p.edges → RespWalk τ σ (E \ {e₀}) u v
  | _, _, .nil v, _ => .nil v
  | _, _, .cons e he hs tail, hnot =>
      .cons e ⟨he, fun hmem ↦ hnot (by simp [edges, Set.mem_singleton_iff.mp hmem])⟩ hs
        (tail.restrictDiff fun hmem ↦ hnot (by simp [edges, hmem]))

end RespWalk

/-- Two vertices lie in the same connected component of edge set `E` if there is a walk between
them in `E`. -/
def RespReachable {m n : ℕ} (τ σ : Fin n → Fin m) (E : Set (RespEdge n))
    (u v : RespVertex m n) : Prop :=
  Nonempty (RespWalk τ σ E u v)

/-- Vertex `v` lies in a cycle in edge set `E` if there is a nonempty edge-simple closed walk
from `v` to `v` in `E`. -/
def InCycle {m n : ℕ} (τ σ : Fin n → Fin m) (E : Set (RespEdge n))
    (v : RespVertex m n) : Prop :=
  ∃ c : RespWalk τ σ E v v, c.edges ≠ [] ∧ c.edges.Nodup

/-- Construct an `InCycle` witness from a nonempty edge-simple closed walk. -/
theorem inCycle_of_walk {m n : ℕ} {τ σ : Fin n → Fin m} {E : Set (RespEdge n)}
    {v : RespVertex m n} (c : RespWalk τ σ E v v) (hne : c.edges ≠ []) (hnd : c.edges.Nodup) :
    InCycle τ σ E v :=
  ⟨c, hne, hnd⟩

/-- The connected component of `r` in edge set `E` is a tree if no vertex reachable from `r` in
`E` lies in a cycle in `E`. -/
def ComponentIsTree {m n : ℕ} (τ σ : Fin n → Fin m) (E : Set (RespEdge n))
    (r : RespVertex m n) : Prop :=
  ∀ v : RespVertex m n, RespReachable τ σ E r v → ¬ InCycle τ σ E v

private def HasFwdCycle {m n : ℕ} (τ σ : Fin n → Fin m) (E : Set (RespEdge n))
    (v : RespVertex m n) : Prop :=
  ∃ c : RespWalk τ σ E v v, c.edges ≠ [] ∧ c.AllForward

private theorem exists_nodup_fwd_cycle_of_inCycle {m n : ℕ} {τ σ : Fin n → Fin m}
    (hτ : Function.Injective τ) {E : Set (RespEdge n)} {v : RespVertex m n}
    (hc : InCycle τ σ E v) :
    ∃ c : RespWalk τ σ E v v, c.edges ≠ [] ∧ c.edges.Nodup ∧ c.AllForward := by
  rcases hc with ⟨c, hne, hnodup⟩
  cases c with
  | nil _ => exact absurd rfl hne
  | cons e₁ he₁ hs₁ tail =>
    have hnb : (RespWalk.cons e₁ he₁ hs₁ tail).IsNonBacktracking :=
      RespWalk.isNonBacktracking_of_nodup hnodup
    rcases hs₁ with hfwd₁ | hbwd₁
    · refine ⟨.cons e₁ he₁ (Or.inl hfwd₁) tail, hne, hnodup, hfwd₁, ?_⟩
      refine RespWalk.allForward_of_prev_incoming hτ tail e₁ hfwd₁.2 ?_ ?_
      · intro e₂ he₂
        cases tail with
        | nil _ => simp [RespWalk.edges] at he₂
        | cons e' _ _ _ =>
          simp only [RespWalk.edges, List.head?_cons, Option.some.injEq] at he₂
          subst he₂
          exact hnb.1.symm
      · cases tail with
        | nil _ => trivial
        | cons _ _ _ _ => exact hnb.2
    · set c₀ : RespWalk τ σ E v v := .cons e₁ he₁ (Or.inr hbwd₁) tail
      set cr : RespWalk τ σ E v v := c₀.reverse
      have hcr_nodup : cr.edges.Nodup := by
        rw [show cr.edges = c₀.edges.reverse from RespWalk.edges_reverse c₀]
        exact List.nodup_reverse.mpr hnodup
      have hcr_nb : cr.IsNonBacktracking := RespWalk.isNonBacktracking_of_nodup hcr_nodup
      have hcr_ne : cr.edges ≠ [] := by
        rw [show cr.edges = c₀.edges.reverse from RespWalk.edges_reverse c₀]
        exact List.reverse_ne_nil_iff.mpr hne
      have hcr_last : cr.edges.getLast? = some e₁ := by
        simp [cr, c₀, RespWalk.edges_reverse, RespWalk.edges]
      cases hcr_eq : cr with
      | nil _ =>
        rw [hcr_eq] at hcr_ne
        exact absurd rfl hcr_ne
      | @cons _ v' _ er her hsr tailr =>
        have hrfwd : er.src σ = v ∧ er.tgt τ = v' := by
          rcases hsr with h | ⟨htgt, hsrc⟩
          · exact h
          · have heq : er = e₁ := RespEdge.incoming_unique hτ (htgt.trans hbwd₁.1.symm)
            rw [hcr_eq] at hcr_nodup hcr_last
            cases tailr with
            | nil _ =>
              exact absurd (hsrc.trans htgt.symm) (RespEdge.src_ne_tgt τ σ er)
            | cons e' he' hs' tailr' =>
              have hgl : (RespWalk.cons e' he' hs' tailr').edges.getLast? = some e₁ := by
                simpa [RespWalk.edges] using hcr_last
              have hmem : e₁ ∈ (RespWalk.cons e' he' hs' tailr').edges :=
                List.mem_of_getLast? hgl
              rw [RespWalk.edges, List.nodup_cons] at hcr_nodup
              exact absurd (heq ▸ hmem) hcr_nodup.1
        rw [hcr_eq] at hcr_nodup hcr_nb
        refine ⟨.cons er her (Or.inl hrfwd) tailr, by simp [RespWalk.edges], hcr_nodup, hrfwd, ?_⟩
        refine RespWalk.allForward_of_prev_incoming hτ tailr er hrfwd.2 ?_ ?_
        · intro e₂ he₂
          cases tailr with
          | nil _ => simp [RespWalk.edges] at he₂
          | cons e' _ _ _ =>
            simp only [RespWalk.edges, List.head?_cons, Option.some.injEq] at he₂
            subst he₂
            exact hcr_nb.1.symm
        · cases tailr with
          | nil _ => trivial
          | cons _ _ _ _ => exact hcr_nb.2

private theorem hasFwdCycle_of_inCycle {m n : ℕ} {τ σ : Fin n → Fin m}
    (hτ : Function.Injective τ) {E : Set (RespEdge n)} {v : RespVertex m n}
    (hc : InCycle τ σ E v) : HasFwdCycle τ σ E v := by
  rcases exists_nodup_fwd_cycle_of_inCycle hτ hc with ⟨c, hne, _, hfwd⟩
  exact ⟨c, hne, hfwd⟩

private theorem hasFwdCycle_step_back {m n : ℕ} {τ σ : Fin n → Fin m}
    (hτ : Function.Injective τ) {E : Set (RespEdge n)} {u v : RespVertex m n}
    {e : RespEdge n} (hsrc : e.src σ = u) (htgt : e.tgt τ = v)
    (hc : HasFwdCycle τ σ E v) : HasFwdCycle τ σ E u := by
  rcases hc with ⟨c, hne, hfwd⟩
  obtain ⟨w, elast, helast, q, hsrc', htgt', hqfwd, _⟩ :=
    RespWalk.exists_snoc_of_allForward c hne hfwd
  have heq : elast = e := RespEdge.incoming_unique hτ (htgt'.trans htgt.symm)
  subst heq
  have huw : u = w := hsrc.symm.trans hsrc'
  subst huw
  refine ⟨.cons elast helast (Or.inl ⟨hsrc, htgt⟩) q, by simp [RespWalk.edges], ?_⟩
  exact ⟨⟨hsrc, htgt⟩, hqfwd⟩

private theorem hasFwdCycle_pullback {m n : ℕ} {τ σ : Fin n → Fin m}
    (hτ : Function.Injective τ) {E : Set (RespEdge n)} :
    ∀ {r v : RespVertex m n} (p : RespWalk τ σ E r v),
      p.AllForward → HasFwdCycle τ σ E v → HasFwdCycle τ σ E r
  | _, _, .nil _, _, hc => hc
  | _, _, .cons _ _ _ tail, hfwd, hc =>
      hasFwdCycle_step_back hτ hfwd.1.1 hfwd.1.2 (hasFwdCycle_pullback hτ tail hfwd.2 hc)

/-- Generalization of Lemma 2.2 (`lemma:2.4`): if `τ` is injective (unit offline capacities),
then for any request `r_i`, deleting its online edge `(s_{σ(i)}, r_i)` leaves a connected
component containing `r_i` that is a tree (acyclic). -/
theorem componentIsTree_after_delete_onlineEdge {m n : ℕ} {τ σ : Fin n → Fin m}
    (hτ : Function.Injective τ) (i : Fin n) :
    ComponentIsTree τ σ (Set.univ \ {RespEdge.on i}) (Sum.inr i) := by
  intro v ⟨p⟩ hcyc
  have hno : ∀ e ∈ (Set.univ \ {RespEdge.on i} : Set (RespEdge n)), e.tgt τ ≠ Sum.inr i := by
    intro e he htgt
    have heq : e = RespEdge.on i := RespEdge.incoming_unique hτ htgt
    exact he.2 (Set.mem_singleton_iff.mpr heq)
  obtain ⟨p', hp'nb⟩ := RespWalk.exists_nonBacktracking p
  have hp'fwd : p'.AllForward := RespWalk.allForward_of_no_incoming hτ hno p' hp'nb
  have hfc_v : HasFwdCycle τ σ (Set.univ \ {RespEdge.on i}) v :=
    hasFwdCycle_of_inCycle hτ hcyc
  have hfc_r : HasFwdCycle τ σ (Set.univ \ {RespEdge.on i}) (Sum.inr i) :=
    hasFwdCycle_pullback hτ p' hp'fwd hfc_v
  rcases hfc_r with ⟨c, hne, hfwd⟩
  obtain ⟨_, elast, helast, _, _, htgt, _, _⟩ := RespWalk.exists_snoc_of_allForward c hne hfwd
  exact hno elast helast htgt

/-- Replacing any traversal of an edge `e₀` by a detour walk `d` between its endpoints in
`E \ {e₀}` yields a walk in `E \ {e₀}`. -/
private def replaceEdge {m n : ℕ} {τ σ : Fin n → Fin m} {e₀ : RespEdge n}
    (d : RespWalk τ σ (Set.univ \ {e₀}) (e₀.src σ) (e₀.tgt τ)) :
    ∀ {u v : RespVertex m n},
      RespWalk τ σ Set.univ u v → RespWalk τ σ (Set.univ \ {e₀}) u v
  | _, _, .nil v => .nil v
  | u, _, .cons (v := v') e _ hs tail =>
      if h : e = e₀ then
        let stepWalk : RespWalk τ σ (Set.univ \ {e₀}) u v' :=
          if hfwd : e₀.src σ = u ∧ e₀.tgt τ = v' then
            hfwd.1 ▸ hfwd.2 ▸ d
          else
            have hbwd : e₀.tgt τ = u ∧ e₀.src σ = v' := by
              subst h
              exact hs.resolve_left hfwd
            hbwd.1 ▸ hbwd.2 ▸ d.reverse
        stepWalk.append (replaceEdge d tail)
      else
        .cons e ⟨trivial, fun hmem ↦ h (Set.mem_singleton_iff.mp hmem)⟩ hs (replaceEdge d tail)

/-- Lemma 2.2 (`lemma:2.4`): assume that request `r_i` lies in a cycle in the response graph `G`.
Then deleting the online edge `(s_{σ(i)}, r_i)` preserves the connected component of `r_i`, and
that connected component in `G - (s_{σ(i)}, r_i)` is a tree. -/
theorem component_eq_and_isTree_of_inCycle {m n : ℕ} {τ σ : Fin n → Fin m}
    (hτ : Function.Injective τ) (i : Fin n)
    (hcyc : InCycle τ σ Set.univ (Sum.inr i)) :
    (∀ v : RespVertex m n,
      RespReachable τ σ (Set.univ \ {RespEdge.on i}) (Sum.inr i) v ↔
        RespReachable τ σ Set.univ (Sum.inr i) v) ∧
    ComponentIsTree τ σ (Set.univ \ {RespEdge.on i}) (Sum.inr i) := by
  refine ⟨?_, componentIsTree_after_delete_onlineEdge hτ i⟩
  have hex_detour : Nonempty (RespWalk τ σ (Set.univ \ {RespEdge.on i})
      ((RespEdge.on i).src σ) ((RespEdge.on i).tgt τ)) := by
    rcases exists_nodup_fwd_cycle_of_inCycle hτ hcyc with ⟨cf, hcf_ne, hcf_nodup, hcf_fwd⟩
    obtain ⟨w, elast, _, q, hsrc, htgt, _, hedges⟩ :=
      RespWalk.exists_snoc_of_allForward cf hcf_ne hcf_fwd
    have heq : elast = RespEdge.on i := RespEdge.incoming_unique hτ htgt
    subst heq
    have hnotmem : RespEdge.on i ∉ q.edges := by
      rw [hedges, List.nodup_append] at hcf_nodup
      intro hmem
      exact hcf_nodup.2.2 (RespEdge.on i) hmem (RespEdge.on i) (by simp) rfl
    have hq_restricted : RespWalk τ σ (Set.univ \ {RespEdge.on i}) (Sum.inr i) w :=
      q.restrictDiff hnotmem
    rw [← hsrc] at hq_restricted
    exact ⟨hq_restricted.reverse⟩
  rcases hex_detour with ⟨d⟩
  intro v
  constructor
  · rintro ⟨p⟩
    exact ⟨p.mapMono Set.sdiff_subset⟩
  · rintro ⟨p⟩
    exact ⟨replaceEdge d p⟩

end Papers.arxiv_2307_08832
