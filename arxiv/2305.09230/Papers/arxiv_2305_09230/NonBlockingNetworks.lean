module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Lower Bounds for
   Non-Adaptive Shortest Path Relaxation", arXiv:2305.09230, https://arxiv.org/abs/2305.09230.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09230.Defs

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Bipartition
import TauCeti.Combinatorics.Graph.Incidence.Basic
import TauCeti.Combinatorics.Graph.Matching.Basic
import TauCeti.Combinatorics.Graph.Matching.EdgeColoring

/-!
# Rearrangeable Non-Blocking Networks and Clos's Lemma (Section 4)

This module formalizes the network definitions and the 3-stage Clos construction from Section 4 of
David Eppstein's *Lower Bounds for Non-Adaptive Shortest Path Relaxation* (`arXiv:2305.09230`):

* **Definition 2**: `DirectedNetwork`, `IsPartialMatching`,
  `DirectedNetwork.IsRearrangeableNonBlocking`, and `isRearrangeableNonBlocking_iff_perm`.
* **Observation**: `completeBipartiteNetwork` (`K_{c,c}` directed from inputs to outputs: capacity
  `c`, `2c` vertices via `card_completeBipartiteNetwork`, `c²` edges via
  `edgeCount_completeBipartiteNetwork`, rearrangeable non-blocking).
* **General 3-stage Clos network**: `closNetwork` combining `2b` copies of an `a`-capacity network
  and `a` copies of a `b`-capacity network into a `(b * a)`-capacity rearrangeable non-blocking
  network via König's bipartite multigraph edge-coloring theorem
  (`Graph.IsBipartition.exists_matching_partition_iff_forall_incidenceCount_le` from `TauCeti`).
* **Lemma 4 (`lem:clos`)**: `clos_lemma`, specializing `closNetwork N N` to capacity `c²` with
  `3cn - 2c²` vertices and `3cm` edges.
-/

public section

namespace Papers.arxiv_2305_09230

/-! ### Walk Homomorphism, Endpoint Transport, and Support Helpers -/

/-- Transport the endpoints of a directed walk along endpoint equalities. -/
def DirWalk.copy {V : Type*} {G : Digraph V} {u v u' v' : V}
    (p : DirWalk G u v) (hu : u = u') (hv : v = v') : DirWalk G u' v' :=
  hu ▸ hv ▸ p

/-- Transporting endpoints does not change a walk's support. -/
@[simp]
theorem DirWalk.support_copy {V : Type*} {G : Digraph V} {u v u' v' : V}
    (p : DirWalk G u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).support = p.support := by
  subst hu; subst hv; rfl

/-- Transporting endpoints does not change a walk's edge list. -/
@[simp]
theorem DirWalk.edges_copy {V : Type*} {G : Digraph V} {u v u' v' : V}
    (p : DirWalk G u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).edges = p.edges := by
  subst hu; subst hv; rfl

/-- Push a directed walk forward along a digraph homomorphism. -/
def DirWalk.map {V W : Type*} {G : Digraph V} {H : Digraph W} (f : V → W)
    (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) :
    ∀ {u v : V}, DirWalk G u v → DirWalk H (f u) (f v)
  | _, _, .nil => .nil
  | u, _, .cons (v := v) h p => .cons (hf u v h) (p.map f hf)

/-- The support of a mapped walk is the mapped support. -/
@[simp]
theorem DirWalk.support_map {V W : Type*} {G : Digraph V} {H : Digraph W} (f : V → W)
    (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) {u v : V} (p : DirWalk G u v) :
    (p.map f hf).support = p.support.map f := by
  induction p with
  | nil => simp [DirWalk.map]
  | cons _ _ ih => simp [DirWalk.map, ih]

/-- The edge list of a mapped walk is the mapped edge list. -/
@[simp]
theorem DirWalk.edges_map {V W : Type*} {G : Digraph V} {H : Digraph W} (f : V → W)
    (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) {u v : V} (p : DirWalk G u v) :
    (p.map f hf).edges = p.edges.map (fun e ↦ ⟨f e.src, f e.dst, hf e.src e.dst e.adj⟩) := by
  induction p with
  | nil => simp [DirWalk.map]
  | cons _ _ ih => simp [DirWalk.map, ih]

/-- The support of a walk is never empty. -/
theorem DirWalk.support_ne_nil {V : Type*} {G : Digraph V} {u v : V} (p : DirWalk G u v) :
    p.support ≠ [] := by
  cases p <;> simp

/-- The support of a walk decomposes as `p.support.dropLast ++ [v]`. -/
theorem DirWalk.support_eq_dropLast_append_end {V : Type*} {G : Digraph V} {u v : V}
    (p : DirWalk G u v) :
    p.support = p.support.dropLast ++ [v] := by
  induction p with
  | nil => simp
  | cons _ q ih =>
    simp only [DirWalk.support_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil,
      List.cons_append]
    exact congrArg _ ih

/-- The support of a walk starts with its source vertex. -/
theorem DirWalk.support_eq_start_cons_tail {V : Type*} {G : Digraph V} {u v : V}
    (p : DirWalk G u v) :
    p.support = u :: p.support.tail := by
  cases p <;> simp

/-- The support of an appended walk equals `p.support.dropLast ++ q.support`. -/
theorem DirWalk.support_append_dropLast {V : Type*} {G : Digraph V} {u v w : V}
    (p : DirWalk G u v) (q : DirWalk G v w) :
    (p.append q).support = p.support.dropLast ++ q.support := by
  induction p with
  | nil => simp
  | cons _ p ih =>
    simp [List.dropLast_cons_of_ne_nil p.support_ne_nil, ih]

/-- The support of an appended walk equals `p.support ++ q.support.tail`. -/
theorem DirWalk.support_append_tail {V : Type*} {G : Digraph V} {u v w : V}
    (p : DirWalk G u v) (q : DirWalk G v w) :
    (p.append q).support = p.support ++ q.support.tail := by
  induction p with
  | nil =>
    simpa using q.support_eq_start_cons_tail
  | cons _ p ih =>
    simp [ih]

/-- Membership in the support of an appended walk. -/
theorem DirWalk.mem_support_append {V : Type*} {G : Digraph V} {u v w x : V}
    (p : DirWalk G u v) (q : DirWalk G v w) :
    x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  constructor
  · intro hx
    rw [p.support_append_dropLast q, List.mem_append] at hx
    rcases hx with hx | hx
    · left
      rw [p.support_eq_dropLast_append_end]
      exact List.mem_append_left _ hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · rw [p.support_append_tail q]
      exact List.mem_append_left _ hx
    · rw [p.support_append_dropLast q]
      exact List.mem_append_right _ hx

/-- In a simple walk, the final vertex does not appear in `support.dropLast`. -/
theorem DirWalk.end_not_mem_dropLast {V : Type*} {G : Digraph V} {u v : V}
    (p : DirWalk G u v) (hnodup : p.support.Nodup) :
    v ∉ p.support.dropLast := by
  rw [p.support_eq_dropLast_append_end] at hnodup
  rw [List.nodup_append] at hnodup
  intro hv
  exact hnodup.2.2 v hv v (List.mem_singleton_self v) rfl

/-- In a simple walk, the initial vertex does not appear in `support.tail`. -/
theorem DirWalk.start_not_mem_tail {V : Type*} {G : Digraph V} {u v : V}
    (p : DirWalk G u v) (hnodup : p.support.Nodup) :
    u ∉ p.support.tail := by
  rw [p.support_eq_start_cons_tail, List.nodup_cons] at hnodup
  exact hnodup.1

/-! ### Definition 2: Directed Networks and Rearrangeable Non-Blocking Property -/

/-- A directed network of capacity `c` is a loopless directed graph equipped with `c` designated
input vertices and `c` designated output vertices, all `2c` vertices distinct. -/
@[ext]
structure DirectedNetwork (V : Type*) (c : ℕ) where
  /-- Underlying directed graph. -/
  graph : Digraph V
  /-- The underlying directed graph is loopless. -/
  loopless : ∀ v, ¬ graph.Adj v v
  /-- Designated input vertices. -/
  inputs : Fin c ↪ V
  /-- Designated output vertices. -/
  outputs : Fin c ↪ V
  /-- Input vertices and output vertices are disjoint. -/
  disjoint_io : ∀ i j, inputs i ≠ outputs j

/-- A set of input–output index pairs is a partial matching if each input index and each output
index appears at most once. -/
def IsPartialMatching {c : ℕ} (P : Finset (Fin c × Fin c)) : Prop :=
  (∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q) ∧
  (∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q)

/-- Characterization of `IsPartialMatching`. -/
theorem isPartialMatching_iff {c : ℕ} {P : Finset (Fin c × Fin c)} :
    IsPartialMatching P ↔
      (∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q) ∧
      (∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q) := Iff.rfl

/-- Every partial matching on `Fin c` extends to a full permutation `Equiv.Perm (Fin c)`. -/
theorem IsPartialMatching.exists_perm {c : ℕ} {P : Finset (Fin c × Fin c)}
    (hP : IsPartialMatching P) :
    ∃ π : Equiv.Perm (Fin c), ∀ p ∈ P, π p.1 = p.2 := by
  classical
  let A : Finset (Fin c) := P.image Prod.fst
  let B : Finset (Fin c) := P.image Prod.snd
  have hAcard : A.card = P.card :=
    Finset.card_image_of_injOn (fun p hp q hq h ↦ hP.1 p hp q hq h)
  have hBcard : B.card = P.card :=
    Finset.card_image_of_injOn (fun p hp q hq h ↦ hP.2 p hp q hq h)
  have hAc : Fintype.card { x : Fin c // x ∉ A } = Fintype.card { y : Fin c // y ∉ B } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, hAcard, hBcard]
  let eCompl : { x : Fin c // x ∉ A } ≃ { y : Fin c // y ∉ B } :=
    Fintype.equivOfCardEq hAc
  have hexB : ∀ x : { x : Fin c // x ∈ A }, ∃ y : Fin c, (x.1, y) ∈ P := by
    intro ⟨x, hx⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨p.2, hp⟩
  let toB : { x : Fin c // x ∈ A } → { y : Fin c // y ∈ B } := fun x ↦
    ⟨Classical.choose (hexB x), Finset.mem_image.2 ⟨(x.1, Classical.choose (hexB x)),
      Classical.choose_spec (hexB x), rfl⟩⟩
  have htoB_mem : ∀ x : { x : Fin c // x ∈ A }, (x.1, (toB x).1) ∈ P :=
    fun x ↦ Classical.choose_spec (hexB x)
  have htoB_inj : Function.Injective toB := by
    intro x₁ x₂ h
    have hval : (toB x₁).1 = (toB x₂).1 := congrArg Subtype.val h
    have heq := hP.2 _ (htoB_mem x₁) _ (htoB_mem x₂) hval
    exact Subtype.ext (congrArg Prod.fst heq)
  have htoB_surj : Function.Surjective toB := by
    intro ⟨y, hy⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    have hxA : p.1 ∈ A := Finset.mem_image.2 ⟨p, hp, rfl⟩
    refine ⟨⟨p.1, hxA⟩, ?_⟩
    apply Subtype.ext
    have heq := hP.1 _ (htoB_mem ⟨p.1, hxA⟩) p hp rfl
    exact congrArg Prod.snd heq
  let eAB : { x : Fin c // x ∈ A } ≃ { y : Fin c // y ∈ B } :=
    Equiv.ofBijective toB ⟨htoB_inj, htoB_surj⟩
  let π : Equiv.Perm (Fin c) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr eAB eCompl).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨π, ?_⟩
  intro p hp
  have hxA : p.1 ∈ A := Finset.mem_image.2 ⟨p, hp, rfl⟩
  have hπval : π p.1 = (toB ⟨p.1, hxA⟩).1 := by
    simp only [π, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hxA,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, eAB]
    rfl
  rw [hπval]
  have heq := hP.1 _ (htoB_mem ⟨p.1, hxA⟩) p hp rfl
  exact congrArg Prod.snd heq

/-- A directed network `N` of capacity `c` is *rearrangeable non-blocking* (Definition 2 of
`arXiv:2305.09230`) if for every partial matching `P` of input–output pairs, there exists a
family of pairwise vertex-disjoint simple directed paths connecting each input to its paired
output. -/
def DirectedNetwork.IsRearrangeableNonBlocking {V : Type*} {c : ℕ}
    (N : DirectedNetwork V c) : Prop :=
  ∀ P : Finset (Fin c × Fin c), IsPartialMatching P →
    ∃ path : ∀ p : P, DirWalk N.graph (N.inputs p.1.1) (N.outputs p.1.2),
      (∀ p : P, (path p).support.Nodup) ∧
      (∀ p q : P, p ≠ q → List.Disjoint (path p).support (path q).support)

/-- A directed network of capacity `c` is rearrangeable non-blocking if and only if every
permutation of `Fin c` admits pairwise vertex-disjoint simple directed paths from inputs to
outputs. -/
theorem DirectedNetwork.isRearrangeableNonBlocking_iff_perm {V : Type*} {c : ℕ}
    (N : DirectedNetwork V c) :
    N.IsRearrangeableNonBlocking ↔
      ∀ π : Equiv.Perm (Fin c),
        ∃ path : ∀ i : Fin c, DirWalk N.graph (N.inputs i) (N.outputs (π i)),
          (∀ i, (path i).support.Nodup) ∧
          (∀ i j, i ≠ j → List.Disjoint (path i).support (path j).support) := by
  classical
  constructor
  · intro hN π
    let P : Finset (Fin c × Fin c) := Finset.univ.image (fun i : Fin c ↦ (i, π i))
    have hP : IsPartialMatching P := by
      constructor
      · intro p hp q hq h1
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hq
        simp only at h1
        subst h1
        rfl
      · intro p hp q hq h2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hq
        simp only at h2
        have hij := π.injective h2
        subst hij
        rfl
    obtain ⟨path, hnodup, hdisj⟩ := hN P hP
    have hmem : ∀ i : Fin c, (i, π i) ∈ P :=
      fun i ↦ Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
    refine ⟨fun i ↦ path ⟨(i, π i), hmem i⟩, fun i ↦ hnodup ⟨(i, π i), hmem i⟩, ?_⟩
    intro i j hij
    apply hdisj
    intro heq
    exact hij (congrArg (fun x : P ↦ x.1.1) heq)
  · intro hperm P hP
    obtain ⟨π, hπ⟩ := hP.exists_perm
    obtain ⟨path, hnodup, hdisj⟩ := hperm π
    refine ⟨fun p ↦ (path p.1.1).copy rfl (congrArg N.outputs (hπ p.1 p.2)),
      fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · dsimp only
      rw [DirWalk.support_copy]
      exact hnodup p.1.1
    · dsimp only
      rw [DirWalk.support_copy, DirWalk.support_copy]
      apply hdisj
      intro h1
      exact hpq (Subtype.ext (hP.1 p.1 p.2 q.1 q.2 h1))

/-- Auxiliary structural property: `N` has no directed edge from any output vertex to any input
vertex. This holds automatically for `completeBipartiteNetwork` and every 3-stage `closNetwork`,
ensuring edge-disjointness when adding a bipartite digraph from outputs back to inputs. -/
def DirectedNetwork.NoEdgeOutToIn {V : Type*} {c : ℕ} (N : DirectedNetwork V c) : Prop :=
  ∀ i j : Fin c, ¬ N.graph.Adj (N.outputs j) (N.inputs i)

/-- Apply `NoEdgeOutToIn` to conclude there is no edge from `N.outputs j` to `N.inputs i`. -/
theorem DirectedNetwork.NoEdgeOutToIn.not_adj {V : Type*} {c : ℕ} {N : DirectedNetwork V c}
    (h : N.NoEdgeOutToIn) (i j : Fin c) : ¬ N.graph.Adj (N.outputs j) (N.inputs i) :=
  h i j

/-- Every finite directed network of capacity `c` has at least `2c` vertices. -/
theorem DirectedNetwork.two_mul_capacity_le_card {V : Type*} [Fintype V] {c : ℕ}
    (N : DirectedNetwork V c) :
    2 * c ≤ Fintype.card V := by
  classical
  let f : Fin c ⊕ Fin c → V := Sum.elim N.inputs N.outputs
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl i' => exact congrArg Sum.inl (N.inputs.injective h)
      | inr j' => exact (N.disjoint_io i j' h).elim
    | inr j =>
      cases y with
      | inl i' => exact (N.disjoint_io i' j h.symm).elim
      | inr j' => exact congrArg Sum.inr (N.outputs.injective h)
  have hle := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum, Fintype.card_fin] at hle
  omega

/-- Reindexing a directed network along an equivalence of vertex types. -/
def DirectedNetwork.reindex {V W : Type*} {c : ℕ} (N : DirectedNetwork V c) (e : V ≃ W) :
    DirectedNetwork W c where
  graph := ⟨fun u v ↦ N.graph.Adj (e.symm u) (e.symm v)⟩
  loopless v := N.loopless (e.symm v)
  inputs := N.inputs.trans e.toEmbedding
  outputs := N.outputs.trans e.toEmbedding
  disjoint_io i j h := N.disjoint_io i j (e.injective h)

/-- Reindexing a finite directed network preserves its edge count. -/
theorem DirectedNetwork.edgeCount_reindex {V W : Type*} [Finite V] {c : ℕ}
    (N : DirectedNetwork V c) (e : V ≃ W) :
    edgeCount (N.reindex e).graph = edgeCount N.graph := by
  classical
  have : Finite W := Finite.of_equiv V e
  have : Fintype (DirEdge (N.reindex e).graph) := Fintype.ofFinite _
  have : Fintype (DirEdge N.graph) := Fintype.ofFinite _
  rw [edgeCount_eq_card, edgeCount_eq_card]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ed ↦ ⟨e.symm ed.src, e.symm ed.dst, ed.adj⟩
      invFun := fun ed ↦ ⟨e ed.src, e ed.dst, by
        change N.graph.Adj (e.symm (e ed.src)) (e.symm (e ed.dst))
        simpa using ed.adj⟩
      left_inv := fun ed ↦ by ext <;> simp
      right_inv := fun ed ↦ by ext <;> simp }

/-- Reindexing preserves the rearrangeable non-blocking property. -/
theorem DirectedNetwork.isRearrangeableNonBlocking_reindex {V W : Type*} {c : ℕ}
    (N : DirectedNetwork V c) (e : V ≃ W) (hN : N.IsRearrangeableNonBlocking) :
    (N.reindex e).IsRearrangeableNonBlocking := by
  rw [DirectedNetwork.isRearrangeableNonBlocking_iff_perm] at hN ⊢
  intro π
  obtain ⟨path, hnodup, hdisj⟩ := hN π
  have hmap : ∀ u v, N.graph.Adj u v → (N.reindex e).graph.Adj (e u) (e v) := by
    intro u v h
    change N.graph.Adj (e.symm (e u)) (e.symm (e v))
    simpa using h
  have hIn : ∀ i : Fin c, e (N.inputs i) = (N.reindex e).inputs i := fun _ ↦ rfl
  have hOut : ∀ i : Fin c, e (N.outputs (π i)) = (N.reindex e).outputs (π i) := fun _ ↦ rfl
  refine ⟨fun i ↦ ((path i).map e hmap).copy (hIn i) (hOut i), ?_, ?_⟩
  · intro i
    dsimp only
    rw [DirWalk.support_copy, DirWalk.support_map]
    exact (hnodup i).map e.injective
  · intro i j hij x hx₁ hx₂
    dsimp only at hx₁ hx₂
    rw [DirWalk.support_copy, DirWalk.support_map, List.mem_map] at hx₁ hx₂
    obtain ⟨v₁, hv₁, rfl⟩ := hx₁
    obtain ⟨v₂, hv₂, hEq⟩ := hx₂
    have hv := e.injective hEq
    subst hv
    exact hdisj i j hij hv₁ hv₂

/-- Reindexing preserves `NoEdgeOutToIn`. -/
theorem DirectedNetwork.noEdgeOutToIn_reindex {V W : Type*} {c : ℕ}
    (N : DirectedNetwork V c) (e : V ≃ W) (hN : N.NoEdgeOutToIn) :
    (N.reindex e).NoEdgeOutToIn := by
  intro i j h
  have h' : N.graph.Adj (N.outputs j) (N.inputs i) := by
    simpa [DirectedNetwork.reindex] using h
  exact hN i j h'

/-- Restricting a directed network of capacity `C` to a smaller capacity `c ≤ C` keeps the same
vertex set and underlying digraph while taking the first `c` inputs and outputs. -/
def DirectedNetwork.restrictCapacity {V : Type*} {C c : ℕ} (N : DirectedNetwork V C) (hc : c ≤ C) :
    DirectedNetwork V c where
  graph := N.graph
  loopless := N.loopless
  inputs := (Fin.castLEEmb hc).trans N.inputs
  outputs := (Fin.castLEEmb hc).trans N.outputs
  disjoint_io i j := N.disjoint_io (Fin.castLE hc i) (Fin.castLE hc j)

/-- Restricting capacity preserves the underlying digraph (and hence edge count). -/
@[simp]
theorem DirectedNetwork.graph_restrictCapacity {V : Type*} {C c : ℕ}
    (N : DirectedNetwork V C) (hc : c ≤ C) :
    (N.restrictCapacity hc).graph = N.graph := by
  rfl

/-- Restricting capacity preserves the rearrangeable non-blocking property. -/
theorem DirectedNetwork.isRearrangeableNonBlocking_restrictCapacity {V : Type*} {C c : ℕ}
    (N : DirectedNetwork V C) (hc : c ≤ C) (hN : N.IsRearrangeableNonBlocking) :
    (N.restrictCapacity hc).IsRearrangeableNonBlocking := by
  classical
  intro P hP
  let emb : Fin c × Fin c ↪ Fin C × Fin C :=
    ⟨fun p ↦ (Fin.castLE hc p.1, Fin.castLE hc p.2), by
      intro p q h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.castLE_injective hc h.1) (Fin.castLE_injective hc h.2)⟩
  let P' : Finset (Fin C × Fin C) := P.map emb
  have hP' : IsPartialMatching P' := by
    constructor
    · intro p hp q hq h1
      obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_map.1 hq
      have h1' : p₀.1 = q₀.1 := Fin.castLE_injective hc h1
      exact congrArg emb (hP.1 p₀ hp₀ q₀ hq₀ h1')
    · intro p hp q hq h2
      obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_map.1 hq
      have h2' : p₀.2 = q₀.2 := Fin.castLE_injective hc h2
      exact congrArg emb (hP.2 p₀ hp₀ q₀ hq₀ h2')
  obtain ⟨path, hnodup, hdisj⟩ := hN P' hP'
  refine ⟨fun p ↦ path ⟨emb p.1, Finset.mem_map.2 ⟨p.1, p.2, rfl⟩⟩,
    fun p ↦ hnodup _, fun p q hpq ↦ ?_⟩
  apply hdisj
  intro h
  exact hpq (Subtype.ext (emb.injective (congrArg Subtype.val h)))

/-- Restricting capacity preserves `NoEdgeOutToIn`. -/
theorem DirectedNetwork.noEdgeOutToIn_restrictCapacity {V : Type*} {C c : ℕ}
    (N : DirectedNetwork V C) (hc : c ≤ C) (hN : N.NoEdgeOutToIn) :
    (N.restrictCapacity hc).NoEdgeOutToIn :=
  fun i j ↦ hN (Fin.castLE hc i) (Fin.castLE hc j)

/-! ### Observation: Complete Bipartite Network `K_{c,c}` -/

/-- The complete bipartite digraph `K_{c,c}` directed from `c` input vertices (`Sum.inl`) to `c`
output vertices (`Sum.inr`), formalizing the Observation of Section 4. -/
def completeBipartiteNetwork (c : ℕ) : DirectedNetwork (Fin c ⊕ Fin c) c where
  graph :=
    { Adj := fun u v ↦ match u, v with
        | Sum.inl _, Sum.inr _ => True
        | _, _ => False }
  loopless v := by cases v <;> simp
  inputs := ⟨Sum.inl, Sum.inl_injective⟩
  outputs := ⟨Sum.inr, Sum.inr_injective⟩
  disjoint_io _ _ h := by cases h

/-- `completeBipartiteNetwork c` has `2 * c` vertices. -/
theorem card_completeBipartiteNetwork (c : ℕ) :
    Fintype.card (Fin c ⊕ Fin c) = 2 * c := by
  simp [two_mul]

/-- `completeBipartiteNetwork c` has `c ^ 2` directed edges. -/
theorem edgeCount_completeBipartiteNetwork (c : ℕ) :
    edgeCount (completeBipartiteNetwork c).graph = c ^ 2 := by
  classical
  have : Fintype (DirEdge (completeBipartiteNetwork c).graph) := Fintype.ofFinite _
  rw [edgeCount_eq_card]
  have heq : DirEdge (completeBipartiteNetwork c).graph ≃ Fin c × Fin c :=
    { toFun := fun e ↦
        match e with
        | ⟨Sum.inl i, Sum.inr j, _⟩ => (i, j)
        | ⟨Sum.inl _, Sum.inl _, h⟩ => False.elim h
        | ⟨Sum.inr _, Sum.inl _, h⟩ => False.elim h
        | ⟨Sum.inr _, Sum.inr _, h⟩ => False.elim h
      invFun := fun p ↦ ⟨Sum.inl p.1, Sum.inr p.2, trivial⟩
      left_inv := fun e ↦ by
        rcases e with ⟨u, v, h⟩
        cases u <;> cases v
        · exact False.elim h
        · rfl
        · exact False.elim h
        · exact False.elim h
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fin, sq]

/-- `completeBipartiteNetwork c` has no edges from outputs to inputs. -/
theorem completeBipartiteNetwork_noEdgeOutToIn (c : ℕ) :
    (completeBipartiteNetwork c).NoEdgeOutToIn :=
  fun _ _ h ↦ h

/-- Observation (Section 4): `K_{c,c}` directed from inputs to outputs is a rearrangeable
non-blocking network of capacity `c`, with `2c` vertices and `c²` edges. -/
theorem completeBipartiteNetwork_isRearrangeableNonBlocking (c : ℕ) :
    (completeBipartiteNetwork c).IsRearrangeableNonBlocking := by
  rw [DirectedNetwork.isRearrangeableNonBlocking_iff_perm]
  intro π
  refine ⟨fun i ↦ .cons (v := Sum.inr (π i)) trivial .nil, ?_, ?_⟩
  · intro i
    dsimp only [completeBipartiteNetwork]
    simp
  · intro i j hij x hx₁ hx₂
    dsimp only [completeBipartiteNetwork] at hx₁ hx₂
    simp only [DirWalk.support_cons, DirWalk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hij (Sum.inl.inj h)
    · cases h
    · cases h
    · exact hij (π.injective (Sum.inr.inj h))

/-! ### General Three-Stage Clos Network via König's Edge-Coloring Theorem -/

/-- The vertex type of the 3-stage Clos network built from `2b` copies of an `a`-capacity network
`N_a` (`b` input subunits and `b` output subunits) and `a` copies of a `b`-capacity network `N_b`
(`a` middle subunits), identifying interface vertices between adjacent stages. -/
inductive ClosVertex {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) where
  /-- Non-output vertex of input subunit `i : Fin b`. -/
  | inNonOut (i : Fin b) (v : { x : V_a // x ∉ Set.range N_a.outputs })
  /-- Identified vertex: output `k` of input subunit `i` = input `i` of middle subunit `k`. -/
  | iface1 (i : Fin b) (k : Fin a)
  /-- Strictly internal (neither input nor output) vertex of middle subunit `k : Fin a`. -/
  | midInt (k : Fin a) (v : { x : V_b // x ∉ Set.range N_b.inputs ∧ x ∉ Set.range N_b.outputs })
  /-- Identified vertex: output `j` of middle subunit `k` = input `k` of output subunit `j`. -/
  | iface2 (k : Fin a) (j : Fin b)
  /-- Non-input vertex of output subunit `j : Fin b`. -/
  | outNonIn (j : Fin b) (v : { x : V_a // x ∉ Set.range N_a.inputs })

/-- Equivalence decomposing `ClosVertex N_a N_b` into a sum of its five disjoint vertex layers. -/
private def closVertexEquivSum {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) :
    ClosVertex N_a N_b ≃
      ((Fin b × { x : V_a // x ∉ Set.range N_a.outputs }) ⊕ (Fin b × Fin a)) ⊕
      ((Fin a × { x : V_b // x ∉ Set.range N_b.inputs ∧ x ∉ Set.range N_b.outputs }) ⊕
       ((Fin a × Fin b) ⊕ (Fin b × { x : V_a // x ∉ Set.range N_a.inputs }))) where
  toFun
    | .inNonOut i v => Sum.inl (Sum.inl (i, v))
    | .iface1 i k => Sum.inl (Sum.inr (i, k))
    | .midInt k v => Sum.inr (Sum.inl (k, v))
    | .iface2 k j => Sum.inr (Sum.inr (Sum.inl (k, j)))
    | .outNonIn j v => Sum.inr (Sum.inr (Sum.inr (j, v)))
  invFun
    | Sum.inl (Sum.inl (i, v)) => .inNonOut i v
    | Sum.inl (Sum.inr (i, k)) => .iface1 i k
    | Sum.inr (Sum.inl (k, v)) => .midInt k v
    | Sum.inr (Sum.inr (Sum.inl (k, j))) => .iface2 k j
    | Sum.inr (Sum.inr (Sum.inr (j, v))) => .outNonIn j v
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (x | x) | (x | (x | x)) <;> rfl

instance instFiniteClosVertex {V_a V_b : Type*} [Finite V_a] [Finite V_b] {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) :
    Finite (ClosVertex N_a N_b) :=
  Finite.of_equiv _ (closVertexEquivSum N_a N_b).symm

/-- Exact vertex count of the 3-stage Clos network `ClosVertex N_a N_b`:
`2 * b * |V_a| + a * |V_b| - 2 * a * b`. -/
theorem card_closVertex {V_a V_b : Type*} [Fintype V_a] [Fintype V_b] {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) :
    Nat.card (ClosVertex N_a N_b) =
      2 * b * Fintype.card V_a + a * Fintype.card V_b - 2 * a * b := by
  classical
  have : Fintype (ClosVertex N_a N_b) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (closVertexEquivSum N_a N_b)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hOutA : Fintype.card { x : V_a // x ∉ Set.range N_a.outputs } = Fintype.card V_a - a := by
    rw [Fintype.card_subtype_compl]
    have hr : Fintype.card { x : V_a // x ∈ Set.range N_a.outputs } = a := by
      rw [Fintype.card_congr (Equiv.ofInjective N_a.outputs N_a.outputs.injective).symm,
        Fintype.card_fin]
    rw [hr]
  have hInA : Fintype.card { x : V_a // x ∉ Set.range N_a.inputs } = Fintype.card V_a - a := by
    rw [Fintype.card_subtype_compl]
    have hr : Fintype.card { x : V_a // x ∈ Set.range N_a.inputs } = a := by
      rw [Fintype.card_congr (Equiv.ofInjective N_a.inputs N_a.inputs.injective).symm,
        Fintype.card_fin]
    rw [hr]
  have hMidB :
      Fintype.card { x : V_b // x ∉ Set.range N_b.inputs ∧ x ∉ Set.range N_b.outputs } =
        Fintype.card V_b - 2 * b := by
    let S : Finset V_b := Finset.univ.image N_b.inputs ∪ Finset.univ.image N_b.outputs
    have hdisj : Disjoint (Finset.univ.image N_b.inputs) (Finset.univ.image N_b.outputs) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx₁
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.1 hx₂
      exact N_b.disjoint_io i j hEq.symm
    have hScard : S.card = 2 * b := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ N_b.inputs.injective,
        Finset.card_image_of_injective _ N_b.outputs.injective,
        Finset.card_fin]
      omega
    have hiff : ∀ x : V_b,
        (x ∉ Set.range N_b.inputs ∧ x ∉ Set.range N_b.outputs) ↔ x ∉ S := by
      intro x
      simp [S, Set.mem_range, not_or]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), Fintype.card_subtype_compl,
      Fintype.card_coe, hScard]
  rw [hOutA, hInA, hMidB]
  have ha : 2 * a ≤ Fintype.card V_a := N_a.two_mul_capacity_le_card
  have hb : 2 * b ≤ Fintype.card V_b := N_b.two_mul_capacity_le_card
  have h1 : b * (Fintype.card V_a - a) + b * a = b * Fintype.card V_a := by
    rw [← mul_add, Nat.sub_add_cancel (by omega)]
  have h2 : a * (Fintype.card V_b - 2 * b) + a * (2 * b) = a * Fintype.card V_b := by
    rw [← mul_add, Nat.sub_add_cancel hb]
  have hab : b * a = a * b := Nat.mul_comm b a
  have ha2b : a * (2 * b) = 2 * a * b := by ring
  have h2bVa : 2 * b * Fintype.card V_a = b * Fintype.card V_a + b * Fintype.card V_a := by ring
  omega

/-- Embedding of input subunit `i : Fin b` into `ClosVertex N_a N_b`. -/
private noncomputable def closEmbIn {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) (i : Fin b) (v : V_a) :
    ClosVertex N_a N_b := by
  classical
  exact if h : v ∈ Set.range N_a.outputs then
    ClosVertex.iface1 i (Classical.choose h)
  else
    ClosVertex.inNonOut i ⟨v, h⟩

/-- Embedding of middle subunit `k : Fin a` into `ClosVertex N_a N_b`. -/
private noncomputable def closEmbMid {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) (k : Fin a) (v : V_b) :
    ClosVertex N_a N_b := by
  classical
  exact if h₁ : v ∈ Set.range N_b.inputs then
    ClosVertex.iface1 (Classical.choose h₁) k
  else if h₂ : v ∈ Set.range N_b.outputs then
    ClosVertex.iface2 k (Classical.choose h₂)
  else
    ClosVertex.midInt k ⟨v, h₁, h₂⟩

/-- Embedding of output subunit `j : Fin b` into `ClosVertex N_a N_b`. -/
private noncomputable def closEmbOut {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) (j : Fin b) (v : V_a) :
    ClosVertex N_a N_b := by
  classical
  exact if h : v ∈ Set.range N_a.inputs then
    ClosVertex.iface2 (Classical.choose h) j
  else
    ClosVertex.outNonIn j ⟨v, h⟩

private theorem closEmbIn_output {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) (i : Fin b) (k : Fin a) :
    closEmbIn N_a N_b i (N_a.outputs k) = ClosVertex.iface1 i k := by
  classical
  have hmem : N_a.outputs k ∈ Set.range N_a.outputs := ⟨k, rfl⟩
  simp only [closEmbIn, dite_eq_left hmem]
  have hk : Classical.choose hmem = k := N_a.outputs.injective (Classical.choose_spec hmem)
  rw [hk]

private theorem closEmbIn_nonOut {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) (i : Fin b) {v : V_a}
    (hv : v ∉ Set.range N_a.outputs) :
    closEmbIn N_a N_b i v = ClosVertex.inNonOut i ⟨v, hv⟩ := by
  classical
  simp [closEmbIn, hv]

private theorem closEmbMid_input {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) (k : Fin a) (i : Fin b) :
    closEmbMid N_a N_b k (N_b.inputs i) = ClosVertex.iface1 i k := by
  classical
  have hmem : N_b.inputs i ∈ Set.range N_b.inputs := ⟨i, rfl⟩
  simp only [closEmbMid, dite_eq_left hmem]
  have hi : Classical.choose hmem = i := N_b.inputs.injective (Classical.choose_spec hmem)
  rw [hi]

private theorem closEmbMid_output {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) (k : Fin a) (j : Fin b) :
    closEmbMid N_a N_b k (N_b.outputs j) = ClosVertex.iface2 k j := by
  classical
  have hnotIn : N_b.outputs j ∉ Set.range N_b.inputs := fun ⟨i, hi⟩ ↦ N_b.disjoint_io i j hi
  have hmem : N_b.outputs j ∈ Set.range N_b.outputs := ⟨j, rfl⟩
  simp only [closEmbMid, dite_eq_right hnotIn, dite_eq_left hmem]
  have hj : Classical.choose hmem = j := N_b.outputs.injective (Classical.choose_spec hmem)
  rw [hj]

private theorem closEmbMid_int {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) (k : Fin a) {v : V_b}
    (hv₁ : v ∉ Set.range N_b.inputs) (hv₂ : v ∉ Set.range N_b.outputs) :
    closEmbMid N_a N_b k v = ClosVertex.midInt k ⟨v, hv₁, hv₂⟩ := by
  classical
  simp [closEmbMid, hv₁, hv₂]

private theorem closEmbOut_input {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) (j : Fin b) (k : Fin a) :
    closEmbOut N_a N_b j (N_a.inputs k) = ClosVertex.iface2 k j := by
  classical
  have hmem : N_a.inputs k ∈ Set.range N_a.inputs := ⟨k, rfl⟩
  simp only [closEmbOut, dite_eq_left hmem]
  have hk : Classical.choose hmem = k := N_a.inputs.injective (Classical.choose_spec hmem)
  rw [hk]

private theorem closEmbOut_nonIn {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) (j : Fin b) {v : V_a}
    (hv : v ∉ Set.range N_a.inputs) :
    closEmbOut N_a N_b j v = ClosVertex.outNonIn j ⟨v, hv⟩ := by
  classical
  simp [closEmbOut, hv]

private theorem closEmbOut_output {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) (j : Fin b) (s : Fin a) :
    closEmbOut N_a N_b j (N_a.outputs s) =
      ClosVertex.outNonIn j ⟨N_a.outputs s, fun ⟨k, hk⟩ ↦ N_a.disjoint_io k s hk⟩ :=
  closEmbOut_nonIn N_a N_b j (fun ⟨k, hk⟩ ↦ N_a.disjoint_io k s hk)

private theorem closEmbIn_injective {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b)
    {i₁ i₂ : Fin b} {v₁ v₂ : V_a}
    (h : closEmbIn N_a N_b i₁ v₁ = closEmbIn N_a N_b i₂ v₂) :
    i₁ = i₂ ∧ v₁ = v₂ := by
  classical
  by_cases hv₁ : v₁ ∈ Set.range N_a.outputs <;> by_cases hv₂ : v₂ ∈ Set.range N_a.outputs
  · obtain ⟨k₁, rfl⟩ := hv₁
    obtain ⟨k₂, rfl⟩ := hv₂
    rw [closEmbIn_output, closEmbIn_output] at h
    injection h with hi hk
    exact ⟨hi, congrArg N_a.outputs hk⟩
  · obtain ⟨k₁, rfl⟩ := hv₁
    rw [closEmbIn_output, closEmbIn_nonOut _ _ _ hv₂] at h
    cases h
  · obtain ⟨k₂, rfl⟩ := hv₂
    rw [closEmbIn_nonOut _ _ _ hv₁, closEmbIn_output] at h
    cases h
  · rw [closEmbIn_nonOut _ _ _ hv₁, closEmbIn_nonOut _ _ _ hv₂] at h
    injection h with hi hv
    exact ⟨hi, congrArg Subtype.val hv⟩

private theorem closEmbMid_injective {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b)
    {k₁ k₂ : Fin a} {v₁ v₂ : V_b}
    (h : closEmbMid N_a N_b k₁ v₁ = closEmbMid N_a N_b k₂ v₂) :
    k₁ = k₂ ∧ v₁ = v₂ := by
  classical
  by_cases hi₁ : v₁ ∈ Set.range N_b.inputs
  · obtain ⟨i₁, rfl⟩ := hi₁
    rw [closEmbMid_input] at h
    by_cases hi₂ : v₂ ∈ Set.range N_b.inputs
    · obtain ⟨i₂, rfl⟩ := hi₂
      rw [closEmbMid_input] at h
      injection h with hi hk
      exact ⟨hk, congrArg N_b.inputs hi⟩
    · by_cases ho₂ : v₂ ∈ Set.range N_b.outputs
      · obtain ⟨j₂, rfl⟩ := ho₂; rw [closEmbMid_output] at h; cases h
      · rw [closEmbMid_int _ _ _ hi₂ ho₂] at h; cases h
  · by_cases ho₁ : v₁ ∈ Set.range N_b.outputs
    · obtain ⟨j₁, rfl⟩ := ho₁
      rw [closEmbMid_output] at h
      by_cases hi₂ : v₂ ∈ Set.range N_b.inputs
      · obtain ⟨i₂, rfl⟩ := hi₂; rw [closEmbMid_input] at h; cases h
      · by_cases ho₂ : v₂ ∈ Set.range N_b.outputs
        · obtain ⟨j₂, rfl⟩ := ho₂
          rw [closEmbMid_output] at h
          injection h with hk hj
          exact ⟨hk, congrArg N_b.outputs hj⟩
        · rw [closEmbMid_int _ _ _ hi₂ ho₂] at h; cases h
    · rw [closEmbMid_int _ _ _ hi₁ ho₁] at h
      by_cases hi₂ : v₂ ∈ Set.range N_b.inputs
      · obtain ⟨i₂, rfl⟩ := hi₂; rw [closEmbMid_input] at h; cases h
      · by_cases ho₂ : v₂ ∈ Set.range N_b.outputs
        · obtain ⟨j₂, rfl⟩ := ho₂; rw [closEmbMid_output] at h; cases h
        · rw [closEmbMid_int _ _ _ hi₂ ho₂] at h
          injection h with hk hv
          exact ⟨hk, congrArg Subtype.val hv⟩

private theorem closEmbOut_injective {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b)
    {j₁ j₂ : Fin b} {v₁ v₂ : V_a}
    (h : closEmbOut N_a N_b j₁ v₁ = closEmbOut N_a N_b j₂ v₂) :
    j₁ = j₂ ∧ v₁ = v₂ := by
  classical
  by_cases hv₁ : v₁ ∈ Set.range N_a.inputs <;> by_cases hv₂ : v₂ ∈ Set.range N_a.inputs
  · obtain ⟨k₁, rfl⟩ := hv₁
    obtain ⟨k₂, rfl⟩ := hv₂
    rw [closEmbOut_input, closEmbOut_input] at h
    injection h with hk hj
    exact ⟨hj, congrArg N_a.inputs hk⟩
  · obtain ⟨k₁, rfl⟩ := hv₁
    rw [closEmbOut_input, closEmbOut_nonIn _ _ _ hv₂] at h; cases h
  · obtain ⟨k₂, rfl⟩ := hv₂
    rw [closEmbOut_nonIn _ _ _ hv₁, closEmbOut_input] at h; cases h
  · rw [closEmbOut_nonIn _ _ _ hv₁, closEmbOut_nonIn _ _ _ hv₂] at h
    injection h with hj hv
    exact ⟨hj, congrArg Subtype.val hv⟩

private theorem closEmbIn_eq_closEmbMid {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b)
    {i : Fin b} {k : Fin a} {x : V_a} {y : V_b}
    (h : closEmbIn N_a N_b i x = closEmbMid N_a N_b k y) :
    closEmbIn N_a N_b i x = ClosVertex.iface1 i k := by
  classical
  by_cases hx : x ∈ Set.range N_a.outputs
  · obtain ⟨k', rfl⟩ := hx
    rw [closEmbIn_output] at h ⊢
    by_cases hy₁ : y ∈ Set.range N_b.inputs
    · obtain ⟨i', rfl⟩ := hy₁
      rw [closEmbMid_input] at h
      injection h with hi hk; subst hk; rfl
    · by_cases hy₂ : y ∈ Set.range N_b.outputs
      · obtain ⟨j', rfl⟩ := hy₂; rw [closEmbMid_output] at h; cases h
      · rw [closEmbMid_int _ _ _ hy₁ hy₂] at h; cases h
  · rw [closEmbIn_nonOut _ _ _ hx] at h
    by_cases hy₁ : y ∈ Set.range N_b.inputs
    · obtain ⟨i', rfl⟩ := hy₁; rw [closEmbMid_input] at h; cases h
    · by_cases hy₂ : y ∈ Set.range N_b.outputs
      · obtain ⟨j', rfl⟩ := hy₂; rw [closEmbMid_output] at h; cases h
      · rw [closEmbMid_int _ _ _ hy₁ hy₂] at h; cases h

private theorem closEmbMid_eq_closEmbOut {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b)
    {k : Fin a} {j : Fin b} {x : V_b} {y : V_a}
    (h : closEmbMid N_a N_b k x = closEmbOut N_a N_b j y) :
    closEmbMid N_a N_b k x = ClosVertex.iface2 k j := by
  classical
  by_cases hy : y ∈ Set.range N_a.inputs
  · obtain ⟨k', rfl⟩ := hy
    rw [closEmbOut_input] at h
    by_cases hx₁ : x ∈ Set.range N_b.inputs
    · obtain ⟨i', rfl⟩ := hx₁; rw [closEmbMid_input] at h; cases h
    · by_cases hx₂ : x ∈ Set.range N_b.outputs
      · obtain ⟨j', rfl⟩ := hx₂
        rw [closEmbMid_output] at h ⊢
        injection h with hk hj; subst hj; rfl
      · rw [closEmbMid_int _ _ _ hx₁ hx₂] at h; cases h
  · rw [closEmbOut_nonIn _ _ _ hy] at h
    by_cases hx₁ : x ∈ Set.range N_b.inputs
    · obtain ⟨i', rfl⟩ := hx₁; rw [closEmbMid_input] at h; cases h
    · by_cases hx₂ : x ∈ Set.range N_b.outputs
      · obtain ⟨j', rfl⟩ := hx₂; rw [closEmbMid_output] at h; cases h
      · rw [closEmbMid_int _ _ _ hx₁ hx₂] at h; cases h

private theorem closEmbIn_ne_closEmbOut {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b)
    (i j : Fin b) (x y : V_a) :
    closEmbIn N_a N_b i x ≠ closEmbOut N_a N_b j y := by
  classical
  intro h
  by_cases hx : x ∈ Set.range N_a.outputs
  · obtain ⟨k₁, rfl⟩ := hx
    rw [closEmbIn_output] at h
    by_cases hy : y ∈ Set.range N_a.inputs
    · obtain ⟨k₂, rfl⟩ := hy; rw [closEmbOut_input] at h; cases h
    · rw [closEmbOut_nonIn _ _ _ hy] at h; cases h
  · rw [closEmbIn_nonOut _ _ _ hx] at h
    by_cases hy : y ∈ Set.range N_a.inputs
    · obtain ⟨k₂, rfl⟩ := hy; rw [closEmbOut_input] at h; cases h
    · rw [closEmbOut_nonIn _ _ _ hy] at h; cases h

/-- The 3-stage Clos directed network of capacity `b * a` formed from `b` input subunits `N_a`,
`a` middle subunits `N_b`, and `b` output subunits `N_a`. -/
noncomputable def closNetwork {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) :
    DirectedNetwork (ClosVertex N_a N_b) (b * a) where
  graph :=
    { Adj := fun u v ↦
        (∃ (i : Fin b) (x y : V_a),
          N_a.graph.Adj x y ∧ u = closEmbIn N_a N_b i x ∧ v = closEmbIn N_a N_b i y) ∨
        (∃ (k : Fin a) (x y : V_b),
          N_b.graph.Adj x y ∧ u = closEmbMid N_a N_b k x ∧ v = closEmbMid N_a N_b k y) ∨
        (∃ (j : Fin b) (x y : V_a),
          N_a.graph.Adj x y ∧ u = closEmbOut N_a N_b j x ∧ v = closEmbOut N_a N_b j y) }
  loopless v h := by
    rcases h with ⟨i, x, y, hadj, hu, hv⟩ | ⟨k, x, y, hadj, hu, hv⟩ | ⟨j, x, y, hadj, hu, hv⟩
    · have hxy := (closEmbIn_injective N_a N_b (hu.symm.trans hv)).2
      subst hxy; exact N_a.loopless x hadj
    · have hxy := (closEmbMid_injective N_a N_b (hu.symm.trans hv)).2
      subst hxy; exact N_b.loopless x hadj
    · have hxy := (closEmbOut_injective N_a N_b (hu.symm.trans hv)).2
      subst hxy; exact N_a.loopless x hadj
  inputs :=
    { toFun := fun idx ↦
        let p := finProdFinEquiv.symm idx
        closEmbIn N_a N_b p.1 (N_a.inputs p.2)
      inj' := fun idx₁ idx₂ h ↦ by
        dsimp only at h
        have hp := closEmbIn_injective N_a N_b h
        exact finProdFinEquiv.symm.injective (Prod.ext hp.1 (N_a.inputs.injective hp.2)) }
  outputs :=
    { toFun := fun idx ↦
        let p := finProdFinEquiv.symm idx
        closEmbOut N_a N_b p.1 (N_a.outputs p.2)
      inj' := fun idx₁ idx₂ h ↦ by
        dsimp only at h
        have hp := closEmbOut_injective N_a N_b h
        exact finProdFinEquiv.symm.injective (Prod.ext hp.1 (N_a.outputs.injective hp.2)) }
  disjoint_io i j h :=
    closEmbIn_ne_closEmbOut N_a N_b _ _ _ _ h

/-- Exact edge count of the 3-stage Clos network: `2 * b * m_a + a * m_b`. -/
theorem edgeCount_closNetwork {V_a V_b : Type*} [Finite V_a] [Finite V_b] {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) :
    edgeCount (closNetwork N_a N_b).graph =
      2 * b * edgeCount N_a.graph + a * edgeCount N_b.graph := by
  classical
  have : Fintype (DirEdge (closNetwork N_a N_b).graph) := Fintype.ofFinite _
  have : Fintype (DirEdge N_a.graph) := Fintype.ofFinite _
  have : Fintype (DirEdge N_b.graph) := Fintype.ofFinite _
  rw [edgeCount_eq_card, edgeCount_eq_card, edgeCount_eq_card]
  let f : ((Fin b × DirEdge N_a.graph) ⊕ (Fin a × DirEdge N_b.graph)) ⊕
      (Fin b × DirEdge N_a.graph) → DirEdge (closNetwork N_a N_b).graph
    | Sum.inl (Sum.inl (i, e)) =>
      ⟨closEmbIn N_a N_b i e.src, closEmbIn N_a N_b i e.dst,
        Or.inl ⟨i, e.src, e.dst, e.adj, rfl, rfl⟩⟩
    | Sum.inl (Sum.inr (k, e)) =>
      ⟨closEmbMid N_a N_b k e.src, closEmbMid N_a N_b k e.dst,
        Or.inr (Or.inl ⟨k, e.src, e.dst, e.adj, rfl, rfl⟩)⟩
    | Sum.inr (j, e) =>
      ⟨closEmbOut N_a N_b j e.src, closEmbOut N_a N_b j e.dst,
        Or.inr (Or.inr ⟨j, e.src, e.dst, e.adj, rfl, rfl⟩)⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨u, v, hadj⟩
    rcases hadj with ⟨i, x, y, h, rfl, rfl⟩ | ⟨k, x, y, h, rfl, rfl⟩ | ⟨j, x, y, h, rfl, rfl⟩
    · exact ⟨Sum.inl (Sum.inl (i, ⟨x, y, h⟩)), rfl⟩
    · exact ⟨Sum.inl (Sum.inr (k, ⟨x, y, h⟩)), rfl⟩
    · exact ⟨Sum.inr (j, ⟨x, y, h⟩), rfl⟩
  have hf_inj : Function.Injective f := by
    intro x y h
    have hsrc := congrArg DirEdge.src h
    have hdst := congrArg DirEdge.dst h
    rcases x with (⟨i₁, e₁⟩ | ⟨k₁, e₁⟩) | ⟨j₁, e₁⟩ <;>
    rcases y with (⟨i₂, e₂⟩ | ⟨k₂, e₂⟩) | ⟨j₂, e₂⟩
    · dsimp [f] at hsrc hdst
      obtain ⟨hi, hsrc'⟩ := closEmbIn_injective N_a N_b hsrc
      have hd := (closEmbIn_injective N_a N_b hdst).2
      subst hi
      rw [DirEdge.ext hsrc' hd]
    · dsimp [f] at hsrc hdst
      have h1 := closEmbIn_eq_closEmbMid N_a N_b hsrc
      have h2 := closEmbIn_eq_closEmbMid N_a N_b hdst
      have heq := (closEmbIn_injective N_a N_b (h1.trans h2.symm)).2
      exact (N_a.loopless e₁.src (heq ▸ e₁.adj)).elim
    · dsimp [f] at hsrc
      exact (closEmbIn_ne_closEmbOut N_a N_b i₁ j₂ e₁.src e₂.src hsrc).elim
    · dsimp [f] at hsrc hdst
      have h1 := closEmbIn_eq_closEmbMid N_a N_b hsrc.symm
      have h2 := closEmbIn_eq_closEmbMid N_a N_b hdst.symm
      have heq := (closEmbIn_injective N_a N_b (h1.trans h2.symm)).2
      exact (N_a.loopless e₂.src (heq ▸ e₂.adj)).elim
    · dsimp [f] at hsrc hdst
      obtain ⟨hk, hsrc'⟩ := closEmbMid_injective N_a N_b hsrc
      have hd := (closEmbMid_injective N_a N_b hdst).2
      subst hk
      rw [DirEdge.ext hsrc' hd]
    · dsimp [f] at hsrc hdst
      have h1 := closEmbMid_eq_closEmbOut N_a N_b hsrc
      have h2 := closEmbMid_eq_closEmbOut N_a N_b hdst
      have heq := (closEmbMid_injective N_a N_b (h1.trans h2.symm)).2
      exact (N_b.loopless e₁.src (heq ▸ e₁.adj)).elim
    · dsimp [f] at hsrc
      exact (closEmbIn_ne_closEmbOut N_a N_b i₂ j₁ e₂.src e₁.src hsrc.symm).elim
    · dsimp [f] at hsrc hdst
      have h1 := closEmbMid_eq_closEmbOut N_a N_b hsrc.symm
      have h2 := closEmbMid_eq_closEmbOut N_a N_b hdst.symm
      have heq := (closEmbMid_injective N_a N_b (h1.trans h2.symm)).2
      exact (N_b.loopless e₂.src (heq ▸ e₂.adj)).elim
    · dsimp [f] at hsrc hdst
      obtain ⟨hj, hsrc'⟩ := closEmbOut_injective N_a N_b hsrc
      have hd := (closEmbOut_injective N_a N_b hdst).2
      subst hj
      rw [DirEdge.ext hsrc' hd]
  have heq := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  rw [← Fintype.card_congr heq]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Every 3-stage Clos network has no edges from any overall output to any overall input. -/
theorem closNetwork_noEdgeOutToIn {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b) :
    (closNetwork N_a N_b).NoEdgeOutToIn := by
  intro i j hadj
  rcases hadj with ⟨i', x, y, _, hu, _⟩ | ⟨k', x, y, _, hu, _⟩ | ⟨j', x, y, _, _, hv⟩
  · exact closEmbIn_ne_closEmbOut N_a N_b i' _ x _ hu.symm
  · have hu' : closEmbOut N_a N_b (finProdFinEquiv.symm j).1
        (N_a.outputs (finProdFinEquiv.symm j).2) = closEmbMid N_a N_b k' x := hu
    have h1 := closEmbMid_eq_closEmbOut N_a N_b hu'.symm
    rw [closEmbOut_output] at hu'
    rw [← hu'] at h1
    cases h1
  · exact closEmbIn_ne_closEmbOut N_a N_b _ j' _ y hv

/-- König's bipartite edge-coloring lemma specialized to routing permutations through the
3-stage Clos network: for any permutation `π` of `Fin b × Fin a`, there is a coloring
`color : Fin b × Fin a → Fin a` that is injective on each input subunit `i : Fin b` and on each
output subunit `j : Fin b`. -/
private theorem exists_clos_coloring {a b : ℕ} (π : Equiv.Perm (Fin b × Fin a)) :
    ∃ color : Fin b × Fin a → Fin a,
      (∀ i : Fin b, Function.Injective (fun r : Fin a ↦ color (i, r))) ∧
      (∀ j : Fin b, Function.Injective (fun s : Fin a ↦ color (π.symm (j, s)))) := by
  classical
  let G : Graph (Fin b ⊕ Fin b) (Fin b × Fin a) :=
    { vertexSet := Set.univ
      IsLink := fun e x y ↦
        (x = Sum.inl e.1 ∧ y = Sum.inr (π e).1) ∨
        (x = Sum.inr (π e).1 ∧ y = Sum.inl e.1)
      edgeSet := Set.univ
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      eq_or_eq_of_isLink_of_isLink := by
        intro e x y v w h₁ h₂
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun _ ↦ ⟨Sum.inl e.1, Sum.inr (π e).1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ trivial }
  let L : Finset (G.vertexSet) := Finset.univ.image (fun i : Fin b ↦ (⟨Sum.inl i, trivial⟩ : _))
  let R : Finset (G.vertexSet) := Finset.univ.image (fun j : Fin b ↦ (⟨Sum.inr j, trivial⟩ : _))
  have hLR : G.IsBipartition L R :=
    { disjoint := by
        rw [Finset.disjoint_left]
        intro x hxL hxR
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hxL
        obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hxR
        have hEq := congrArg Subtype.val (hi.trans hj.symm)
        cases hEq
      mem_or_mem := by
        rintro ⟨x, _⟩
        cases x with
        | inl i => exact Or.inl (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)
        | inr j => exact Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)
      isLink := by
        intro e x y hlink
        rcases hlink with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · left
          refine ⟨Finset.mem_image.2 ⟨e.1, Finset.mem_univ _, Subtype.ext hx.symm⟩,
            Finset.mem_image.2 ⟨(π e).1, Finset.mem_univ _, Subtype.ext hy.symm⟩⟩
        · right
          refine ⟨Finset.mem_image.2 ⟨(π e).1, Finset.mem_univ _, Subtype.ext hx.symm⟩,
            Finset.mem_image.2 ⟨e.1, Finset.mem_univ _, Subtype.ext hy.symm⟩⟩ }
  have hinc_inl : ∀ (i : Fin b) (e : Fin b × Fin a), G.Inc e (Sum.inl i) ↔ e.1 = i := by
    intro i e
    constructor
    · rintro ⟨y, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · exact (Sum.inl.inj h1).symm
      · cases h1
    · intro h
      exact ⟨Sum.inr (π e).1, Or.inl ⟨congrArg Sum.inl h.symm, rfl⟩⟩
  have hinc_inr : ∀ (j : Fin b) (e : Fin b × Fin a), G.Inc e (Sum.inr j) ↔ (π e).1 = j := by
    intro j e
    constructor
    · rintro ⟨y, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · cases h1
      · exact (Sum.inr.inj h1).symm
    · intro h
      exact ⟨Sum.inl e.1, Or.inr ⟨congrArg Sum.inr h.symm, rfl⟩⟩
  have hdeg : ∀ x ∈ G.vertexSet, G.incidenceCount x ≤ a := by
    intro x _
    rw [Graph.incidenceCount_def]
    cases x with
    | inl i =>
      let S : Finset (Fin b × Fin a) := Finset.univ.image (fun r : Fin a ↦ (i, r))
      have hset : G.incidenceSet (Sum.inl i) = (S : Set (Fin b × Fin a)) := by
        ext e
        simp only [Graph.mem_incidenceSet, hinc_inl, Finset.mem_coe, S, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · intro h; exact ⟨e.2, Prod.ext h.symm rfl⟩
        · rintro ⟨r, rfl⟩; rfl
      rw [hset, Set.ncard_coe_finset]
      exact (Finset.card_image_le).trans (by simp)
    | inr j =>
      let S : Finset (Fin b × Fin a) := Finset.univ.image (fun s : Fin a ↦ π.symm (j, s))
      have hset : G.incidenceSet (Sum.inr j) = (S : Set (Fin b × Fin a)) := by
        ext e
        simp only [Graph.mem_incidenceSet, hinc_inr, Finset.mem_coe, S, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨(π e).2, ?_⟩
          have hp : (j, (π e).2) = π e := Prod.ext h.symm rfl
          rw [hp, π.symm_apply_apply]
        · rintro ⟨s, rfl⟩
          simp
      rw [hset, Set.ncard_coe_finset]
      exact (Finset.card_image_le).trans (by simp)
  have hpart := (hLR.exists_matching_partition_iff_forall_incidenceCount_le (k := a)).2 hdeg
  obtain ⟨M, hM, _, hunion⟩ := hpart
  have hex : ∀ e : Fin b × Fin a, ∃ k : Fin a, (⟨e, trivial⟩ : G.edgeSet) ∈ M k := by
    intro e
    have hmem : (⟨e, trivial⟩ : G.edgeSet) ∈ ⋃ k : Fin a, M k := by rw [hunion]; trivial
    exact Set.mem_iUnion.1 hmem
  let color : Fin b × Fin a → Fin a := fun e ↦ Classical.choose (hex e)
  have hcolor_mem : ∀ e : Fin b × Fin a, (⟨e, trivial⟩ : G.edgeSet) ∈ M (color e) :=
    fun e ↦ Classical.choose_spec (hex e)
  refine ⟨color, ?_, ?_⟩
  · intro i r₁ r₂ h
    dsimp only at h
    have h1 : (⟨(i, r₁), trivial⟩ : G.edgeSet) ∈ M (color (i, r₁)) := hcolor_mem (i, r₁)
    have h2 : (⟨(i, r₂), trivial⟩ : G.edgeSet) ∈ M (color (i, r₁)) := by
      rw [h]; exact hcolor_mem (i, r₂)
    have heq := (hM (color (i, r₁))).eq_of_inc h1 h2
      ((hinc_inl i (i, r₁)).2 rfl) ((hinc_inl i (i, r₂)).2 rfl)
    exact congrArg (fun x : G.edgeSet ↦ x.1.2) heq
  · intro j s₁ s₂ h
    dsimp only at h
    have h1 : (⟨π.symm (j, s₁), trivial⟩ : G.edgeSet) ∈ M (color (π.symm (j, s₁))) :=
      hcolor_mem (π.symm (j, s₁))
    have h2 : (⟨π.symm (j, s₂), trivial⟩ : G.edgeSet) ∈ M (color (π.symm (j, s₁))) := by
      rw [h]; exact hcolor_mem (π.symm (j, s₂))
    have heq := (hM (color (π.symm (j, s₁)))).eq_of_inc h1 h2
      ((hinc_inr j _).2 (by simp)) ((hinc_inr j _).2 (by simp))
    have hp : π.symm (j, s₁) = π.symm (j, s₂) := congrArg Subtype.val heq
    exact congrArg Prod.snd (π.symm.injective hp)

/-- The 3-stage Clos network `closNetwork N_a N_b` is rearrangeable non-blocking whenever both
`N_a` and `N_b` are rearrangeable non-blocking. -/
theorem closNetwork_isRearrangeableNonBlocking {V_a V_b : Type*} {a b : ℕ}
    (N_a : DirectedNetwork V_a a) (N_b : DirectedNetwork V_b b)
    (ha : N_a.IsRearrangeableNonBlocking) (hb : N_b.IsRearrangeableNonBlocking) :
    (closNetwork N_a N_b).IsRearrangeableNonBlocking := by
  rw [DirectedNetwork.isRearrangeableNonBlocking_iff_perm] at ha hb ⊢
  intro πFin
  let π : Equiv.Perm (Fin b × Fin a) :=
    finProdFinEquiv.trans (πFin.trans finProdFinEquiv.symm)
  obtain ⟨color, hcol_in, hcol_out⟩ := exists_clos_coloring π
  let πIn : Fin b → Equiv.Perm (Fin a) := fun i ↦
    Equiv.ofBijective (fun r ↦ color (i, r)) (Finite.injective_iff_bijective.1 (hcol_in i))
  let πOutInv : Fin b → Equiv.Perm (Fin a) := fun j ↦
    Equiv.ofBijective (fun s ↦ color (π.symm (j, s)))
      (Finite.injective_iff_bijective.1 (hcol_out j))
  let πOut : Fin b → Equiv.Perm (Fin a) := fun j ↦ (πOutInv j).symm
  have hmid_inj : ∀ k : Fin a, Function.Injective (fun i : Fin b ↦ (π (i, (πIn i).symm k)).1) := by
    intro k i₁ i₂ h
    set r₁ := (πIn i₁).symm k
    set r₂ := (πIn i₂).symm k
    set j := (π (i₁, r₁)).1
    have hc₁ : color (i₁, r₁) = k := (πIn i₁).apply_symm_apply k
    have hc₂ : color (i₂, r₂) = k := (πIn i₂).apply_symm_apply k
    have he₁ : π.symm (j, (π (i₁, r₁)).2) = (i₁, r₁) := by
      have : (j, (π (i₁, r₁)).2) = π (i₁, r₁) := rfl
      rw [this, π.symm_apply_apply]
    have he₂ : π.symm (j, (π (i₂, r₂)).2) = (i₂, r₂) := by
      have : (j, (π (i₂, r₂)).2) = π (i₂, r₂) := Prod.ext h rfl
      rw [this, π.symm_apply_apply]
    have hcs : color (π.symm (j, (π (i₁, r₁)).2)) = color (π.symm (j, (π (i₂, r₂)).2)) := by
      rw [he₁, he₂, hc₁, hc₂]
    have hs : (π (i₁, r₁)).2 = (π (i₂, r₂)).2 := hcol_out j hcs
    have hp : π (i₁, r₁) = π (i₂, r₂) := Prod.ext h hs
    exact congrArg Prod.fst (π.injective hp)
  let πMid : Fin a → Equiv.Perm (Fin b) := fun k ↦
    Equiv.ofBijective (fun i ↦ (π (i, (πIn i).symm k)).1)
      (Finite.injective_iff_bijective.1 (hmid_inj k))
  choose pathIn hnodupIn hdisjIn using fun i ↦ ha (πIn i)
  choose pathMid hnodupMid hdisjMid using fun k ↦ hb (πMid k)
  choose pathOut hnodupOut hdisjOut using fun j ↦ ha (πOut j)
  have hAdjIn : ∀ (i : Fin b) (x y : V_a),
      N_a.graph.Adj x y → (closNetwork N_a N_b).graph.Adj (closEmbIn N_a N_b i x)
        (closEmbIn N_a N_b i y) :=
    fun i x y h ↦ Or.inl ⟨i, x, y, h, rfl, rfl⟩
  have hAdjMid : ∀ (k : Fin a) (x y : V_b),
      N_b.graph.Adj x y → (closNetwork N_a N_b).graph.Adj (closEmbMid N_a N_b k x)
        (closEmbMid N_a N_b k y) :=
    fun k x y h ↦ Or.inr (Or.inl ⟨k, x, y, h, rfl, rfl⟩)
  have hAdjOut : ∀ (j : Fin b) (x y : V_a),
      N_a.graph.Adj x y → (closNetwork N_a N_b).graph.Adj (closEmbOut N_a N_b j x)
        (closEmbOut N_a N_b j y) :=
    fun j x y h ↦ Or.inr (Or.inr ⟨j, x, y, h, rfl, rfl⟩)
  have hmid_val : ∀ (i : Fin b) (r : Fin a), πMid (color (i, r)) i = (π (i, r)).1 := by
    intro i r
    have hr : (πIn i).symm (color (i, r)) = r := (πIn i).symm_apply_apply r
    change (π (i, (πIn i).symm (color (i, r)))).1 = (π (i, r)).1
    rw [hr]
  have hout_val : ∀ (i : Fin b) (r : Fin a), πOut (π (i, r)).1 (color (i, r)) = (π (i, r)).2 := by
    intro i r
    set j := (π (i, r)).1
    set s := (π (i, r)).2
    have hinv : πOutInv j s = color (i, r) := by
      change color (π.symm (j, s)) = color (i, r)
      have hp : (j, s) = π (i, r) := rfl
      rw [hp, π.symm_apply_apply]
    change (πOutInv j).symm (color (i, r)) = s
    rw [← hinv, (πOutInv j).symm_apply_apply]
  have hIn_dropLast : ∀ (i : Fin b) (r : Fin a) (x : V_a),
      x ∈ (pathIn i r).support.dropLast → x ∉ Set.range N_a.outputs := by
    intro i r x hx ⟨k', hk'⟩
    have hx_mem : x ∈ (pathIn i r).support := by
      rw [(pathIn i r).support_eq_dropLast_append_end]
      exact List.mem_append_left _ hx
    have hk_eq : k' = πIn i r := by
      by_contra hne
      let r' := (πIn i).symm k'
      have hrr' : r ≠ r' := by
        intro hEq
        subst hEq
        exact hne ((πIn i).apply_symm_apply k').symm
      have hx_other : x ∈ (pathIn i r').support := by
        rw [← hk']
        have hEnd : N_a.outputs (πIn i r') = N_a.outputs k' :=
          congrArg N_a.outputs ((πIn i).apply_symm_apply k')
        exact hEnd ▸ (pathIn i r').end_mem_support
      exact hdisjIn i r r' hrr' hx_mem hx_other
    rw [hk_eq] at hk'
    rw [← hk'] at hx
    exact (pathIn i r).end_not_mem_dropLast (hnodupIn i r) hx
  have hOut_tail : ∀ (j : Fin b) (k : Fin a) (x : V_a),
      x ∈ (pathOut j k).support.tail → x ∉ Set.range N_a.inputs := by
    intro j k x hx ⟨k', hk'⟩
    have hx_mem : x ∈ (pathOut j k).support := by
      rw [(pathOut j k).support_eq_start_cons_tail]
      exact List.mem_cons_of_mem _ hx
    have hk_eq : k' = k := by
      by_contra hne
      have hx_other : x ∈ (pathOut j k').support := by
        rw [← hk']
        exact (pathOut j k').start_mem_support
      exact hdisjOut j k k' (Ne.symm hne) hx_mem hx_other
    rw [hk_eq] at hk'
    rw [← hk'] at hx
    exact (pathOut j k).start_not_mem_tail (hnodupOut j k) hx
  have hMid_classify : ∀ (k : Fin a) (i : Fin b) (x : V_b),
      x ∈ (pathMid k i).support →
        x = N_b.inputs i ∨ x = N_b.outputs (πMid k i) ∨
        (x ∉ Set.range N_b.inputs ∧ x ∉ Set.range N_b.outputs) := by
    intro k i x hx
    by_cases hi : x ∈ Set.range N_b.inputs
    · obtain ⟨i', rfl⟩ := hi
      left
      by_contra hne
      have hi_ne : i ≠ i' := fun h ↦ hne (congrArg N_b.inputs h.symm)
      exact hdisjMid k i i' hi_ne hx (pathMid k i').start_mem_support
    · by_cases ho : x ∈ Set.range N_b.outputs
      · obtain ⟨j', rfl⟩ := ho
        right; left
        by_contra hne
        let i' := (πMid k).symm j'
        have hi_ne : i ≠ i' := by
          intro hEq; subst hEq
          exact hne (congrArg N_b.outputs ((πMid k).apply_symm_apply j').symm)
        have hx' : N_b.outputs j' ∈ (pathMid k i').support := by
          have hEnd : N_b.outputs (πMid k i') = N_b.outputs j' :=
            congrArg N_b.outputs ((πMid k).apply_symm_apply j')
          exact hEnd ▸ (pathMid k i').end_mem_support
        exact hdisjMid k i i' hi_ne hx hx'
      · exact Or.inr (Or.inr ⟨hi, ho⟩)
  -- Assemble the 3-stage path for each `(i, r) : Fin b × Fin a` via `DirWalk.copy`
  let mkStage1 : ∀ (i : Fin b) (r : Fin a),
      DirWalk (closNetwork N_a N_b).graph
        (closEmbIn N_a N_b i (N_a.inputs r)) (ClosVertex.iface1 i (color (i, r))) := fun i r ↦
    ((pathIn i r).map (closEmbIn N_a N_b i) (hAdjIn i)).copy
      rfl (closEmbIn_output N_a N_b i (color (i, r)))
  let mkStage2 : ∀ (i : Fin b) (r : Fin a),
      DirWalk (closNetwork N_a N_b).graph
        (ClosVertex.iface1 i (color (i, r))) (ClosVertex.iface2 (color (i, r)) (π (i, r)).1) :=
    fun i r ↦
      ((pathMid (color (i, r)) i).map (closEmbMid N_a N_b (color (i, r)))
        (hAdjMid (color (i, r)))).copy
        (closEmbMid_input N_a N_b (color (i, r)) i)
        (by rw [hmid_val, closEmbMid_output])
  let mkStage3 : ∀ (i : Fin b) (r : Fin a),
      DirWalk (closNetwork N_a N_b).graph
        (ClosVertex.iface2 (color (i, r)) (π (i, r)).1)
        (closEmbOut N_a N_b (π (i, r)).1 (N_a.outputs (π (i, r)).2)) := fun i r ↦
      ((pathOut (π (i, r)).1 (color (i, r))).map (closEmbOut N_a N_b (π (i, r)).1)
        (hAdjOut (π (i, r)).1)).copy
        (closEmbOut_input N_a N_b (π (i, r)).1 (color (i, r)))
        (by rw [hout_val])
  let fullWalk : ∀ (i : Fin b) (r : Fin a),
      DirWalk (closNetwork N_a N_b).graph
        (closEmbIn N_a N_b i (N_a.inputs r))
        (closEmbOut N_a N_b (π (i, r)).1 (N_a.outputs (π (i, r)).2)) :=
    fun i r ↦ (mkStage1 i r).append ((mkStage2 i r).append (mkStage3 i r))
  have hfull_supp : ∀ i r, (fullWalk i r).support =
      (pathIn i r).support.dropLast.map (closEmbIn N_a N_b i) ++
      (pathMid (color (i, r)) i).support.map (closEmbMid N_a N_b (color (i, r))) ++
      (pathOut (π (i, r)).1 (color (i, r))).support.tail.map (closEmbOut N_a N_b (π (i, r)).1) := by
    intro i r
    dsimp only [fullWalk, mkStage1, mkStage2, mkStage3]
    rw [DirWalk.support_append_dropLast, DirWalk.support_append_tail,
      DirWalk.support_copy, DirWalk.support_copy, DirWalk.support_copy,
      DirWalk.support_map, DirWalk.support_map, DirWalk.support_map,
      List.map_dropLast, List.map_tail, List.append_assoc]
  have hseg1_is_in : ∀ i r v,
      v ∈ (pathIn i r).support.dropLast.map (closEmbIn N_a N_b i) →
        ∃ (x : { x : V_a // x ∉ Set.range N_a.outputs }),
          v = ClosVertex.inNonOut i x ∧ x.1 ∈ (pathIn i r).support := by
    intro i r v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    have hx_notOut := hIn_dropLast i r x hx
    have hx_mem : x ∈ (pathIn i r).support := by
      rw [(pathIn i r).support_eq_dropLast_append_end]
      exact List.mem_append_left _ hx
    exact ⟨⟨x, hx_notOut⟩, closEmbIn_nonOut N_a N_b i hx_notOut, hx_mem⟩
  have hseg2_cases : ∀ i r v,
      v ∈ (pathMid (color (i, r)) i).support.map (closEmbMid N_a N_b (color (i, r))) →
        v = ClosVertex.iface1 i (color (i, r)) ∨
        v = ClosVertex.iface2 (color (i, r)) (π (i, r)).1 ∨
        ∃ (x : { x : V_b // x ∉ Set.range N_b.inputs ∧ x ∉ Set.range N_b.outputs }),
          v = ClosVertex.midInt (color (i, r)) x ∧ x.1 ∈ (pathMid (color (i, r)) i).support := by
    intro i r v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    rcases hMid_classify (color (i, r)) i x hx with rfl | rfl | ⟨hi, ho⟩
    · exact Or.inl (closEmbMid_input N_a N_b (color (i, r)) i)
    · right; left
      rw [hmid_val, closEmbMid_output]
    · exact Or.inr (Or.inr ⟨⟨x, hi, ho⟩, closEmbMid_int N_a N_b (color (i, r)) hi ho, hx⟩)
  have hseg3_is_out : ∀ i r v,
      v ∈ (pathOut (π (i, r)).1 (color (i, r))).support.tail.map
            (closEmbOut N_a N_b (π (i, r)).1) →
        ∃ (x : { x : V_a // x ∉ Set.range N_a.inputs }),
          v = ClosVertex.outNonIn (π (i, r)).1 x ∧
          x.1 ∈ (pathOut (π (i, r)).1 (color (i, r))).support := by
    intro i r v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    have hx_notIn := hOut_tail (π (i, r)).1 (color (i, r)) x hx
    have hx_mem : x ∈ (pathOut (π (i, r)).1 (color (i, r))).support := by
      rw [(pathOut (π (i, r)).1 (color (i, r))).support_eq_start_cons_tail]
      exact List.mem_cons_of_mem _ hx
    exact ⟨⟨x, hx_notIn⟩, closEmbOut_nonIn N_a N_b (π (i, r)).1 hx_notIn, hx_mem⟩
  have hfull_nodup : ∀ i r, (fullWalk i r).support.Nodup := by
    intro i r
    rw [hfull_supp]
    have hn1 : ((pathIn i r).support.dropLast.map (closEmbIn N_a N_b i)).Nodup := by
      have hdl : (pathIn i r).support.dropLast.Nodup := by
        have := hnodupIn i r
        rw [(pathIn i r).support_eq_dropLast_append_end, List.nodup_append] at this
        exact this.1
      exact hdl.map (fun _ _ h ↦ (closEmbIn_injective N_a N_b h).2)
    have hn2 : ((pathMid (color (i, r)) i).support.map (closEmbMid N_a N_b (color (i, r)))).Nodup :=
      (hnodupMid (color (i, r)) i).map (fun _ _ h ↦ (closEmbMid_injective N_a N_b h).2)
    have hn3 : ((pathOut (π (i, r)).1 (color (i, r))).support.tail.map
        (closEmbOut N_a N_b (π (i, r)).1)).Nodup := by
      have htl : (pathOut (π (i, r)).1 (color (i, r))).support.tail.Nodup := by
        have := hnodupOut (π (i, r)).1 (color (i, r))
        rw [(pathOut (π (i, r)).1 (color (i, r))).support_eq_start_cons_tail,
          List.nodup_cons] at this
        exact this.2
      exact htl.map (fun _ _ h ↦ (closEmbOut_injective N_a N_b h).2)
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hn1, hn2, ?_⟩, hn3, ?_⟩
    · intro u hu v hv huv
      subst huv
      obtain ⟨x, rfl, _⟩ := hseg1_is_in i r u hu
      rcases hseg2_cases i r _ hv with h | h | ⟨y, h, _⟩ <;> cases h
    · intro u hu v hv huv
      subst huv
      obtain ⟨y, rfl, _⟩ := hseg3_is_out i r u hv
      rw [List.mem_append] at hu
      rcases hu with hu | hu
      · obtain ⟨x, h, _⟩ := hseg1_is_in i r _ hu; cases h
      · rcases hseg2_cases i r _ hu with h | h | ⟨x, h, _⟩ <;> cases h
  have hfull_disj : ∀ (i₁ : Fin b) (r₁ : Fin a) (i₂ : Fin b) (r₂ : Fin a),
      (i₁, r₁) ≠ (i₂, r₂) → List.Disjoint (fullWalk i₁ r₁).support (fullWalk i₂ r₂).support := by
    intro i₁ r₁ i₂ r₂ hne v hv₁ hv₂
    rw [hfull_supp] at hv₁ hv₂
    rw [List.mem_append, List.mem_append] at hv₁ hv₂
    rcases hv₁ with (hv₁ | hv₁) | hv₁
    · obtain ⟨x₁, rfl, hx₁⟩ := hseg1_is_in i₁ r₁ v hv₁
      rcases hv₂ with (hv₂ | hv₂) | hv₂
      · obtain ⟨x₂, hEq, hx₂⟩ := hseg1_is_in i₂ r₂ _ hv₂
        injection hEq with hi hx
        subst hi
        have hxval : x₁.1 = x₂.1 := congrArg Subtype.val hx
        have hr_ne : r₁ ≠ r₂ := fun hr ↦ hne (Prod.ext rfl hr)
        exact hdisjIn i₁ r₁ r₂ hr_ne hx₁ (hxval ▸ hx₂)
      · rcases hseg2_cases i₂ r₂ _ hv₂ with h | h | ⟨_, h, _⟩ <;> cases h
      · obtain ⟨_, h, _⟩ := hseg3_is_out i₂ r₂ _ hv₂; cases h
    · rcases hseg2_cases i₁ r₁ v hv₁ with rfl | rfl | ⟨x₁, rfl, hx₁⟩
      · rcases hv₂ with (hv₂ | hv₂) | hv₂
        · obtain ⟨_, h, _⟩ := hseg1_is_in i₂ r₂ _ hv₂; cases h
        · rcases hseg2_cases i₂ r₂ _ hv₂ with h | h | ⟨_, h, _⟩
          · injection h with hi hc
            subst hi
            exact hne (Prod.ext rfl (hcol_in i₁ hc))
          · cases h
          · cases h
        · obtain ⟨_, h, _⟩ := hseg3_is_out i₂ r₂ _ hv₂; cases h
      · rcases hv₂ with (hv₂ | hv₂) | hv₂
        · obtain ⟨_, h, _⟩ := hseg1_is_in i₂ r₂ _ hv₂; cases h
        · rcases hseg2_cases i₂ r₂ _ hv₂ with h | h | ⟨_, h, _⟩
          · cases h
          · injection h with hc hj
            have h1 : π.symm ((π (i₁, r₁)).1, (π (i₁, r₁)).2) = (i₁, r₁) :=
              π.symm_apply_apply (i₁, r₁)
            have h2 : π.symm ((π (i₁, r₁)).1, (π (i₂, r₂)).2) = (i₂, r₂) := by
              rw [hj]; exact π.symm_apply_apply (i₂, r₂)
            have hcs : color (π.symm ((π (i₁, r₁)).1, (π (i₁, r₁)).2)) =
                color (π.symm ((π (i₁, r₁)).1, (π (i₂, r₂)).2)) := by
              rw [h1, h2, hc]
            have hs := hcol_out (π (i₁, r₁)).1 hcs
            exact hne (π.injective (Prod.ext hj hs))
          · cases h
        · obtain ⟨_, h, _⟩ := hseg3_is_out i₂ r₂ _ hv₂; cases h
      · rcases hv₂ with (hv₂ | hv₂) | hv₂
        · obtain ⟨_, h, _⟩ := hseg1_is_in i₂ r₂ _ hv₂; cases h
        · rcases hseg2_cases i₂ r₂ _ hv₂ with h | h | ⟨x₂, h, hx₂⟩
          · cases h
          · cases h
          · injection h with hc hx
            have hxval : x₁.1 = x₂.1 := congrArg Subtype.val hx
            have hi_ne : i₁ ≠ i₂ := by
              intro hi; subst hi
              exact hne (Prod.ext rfl (hcol_in i₁ hc))
            rw [hc] at hx₁
            exact hdisjMid (color (i₂, r₂)) i₁ i₂ hi_ne hx₁ (hxval ▸ hx₂)
        · obtain ⟨_, h, _⟩ := hseg3_is_out i₂ r₂ _ hv₂; cases h
    · obtain ⟨x₁, rfl, hx₁⟩ := hseg3_is_out i₁ r₁ v hv₁
      rcases hv₂ with (hv₂ | hv₂) | hv₂
      · obtain ⟨_, h, _⟩ := hseg1_is_in i₂ r₂ _ hv₂; cases h
      · rcases hseg2_cases i₂ r₂ _ hv₂ with h | h | ⟨_, h, _⟩ <;> cases h
      · obtain ⟨x₂, hEq, hx₂⟩ := hseg3_is_out i₂ r₂ _ hv₂
        injection hEq with hj hx
        have hxval : x₁.1 = x₂.1 := congrArg Subtype.val hx
        have hc_ne : color (i₁, r₁) ≠ color (i₂, r₂) := by
          intro hc
          have h1 : π.symm ((π (i₁, r₁)).1, (π (i₁, r₁)).2) = (i₁, r₁) :=
            π.symm_apply_apply (i₁, r₁)
          have h2 : π.symm ((π (i₁, r₁)).1, (π (i₂, r₂)).2) = (i₂, r₂) := by
            rw [hj]; exact π.symm_apply_apply (i₂, r₂)
          have hcs : color (π.symm ((π (i₁, r₁)).1, (π (i₁, r₁)).2)) =
              color (π.symm ((π (i₁, r₁)).1, (π (i₂, r₂)).2)) := by
            rw [h1, h2, hc]
          exact hne (π.injective (Prod.ext hj (hcol_out (π (i₁, r₁)).1 hcs)))
        rw [hj] at hx₁
        exact hdisjOut (π (i₂, r₂)).1 (color (i₁, r₁)) (color (i₂, r₂)) hc_ne hx₁ (hxval ▸ hx₂)
  have hπ_eq : ∀ idx : Fin (b * a),
      π (finProdFinEquiv.symm idx) = finProdFinEquiv.symm (πFin idx) := by
    intro idx
    simp only [π, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hStart : ∀ idx : Fin (b * a),
      closEmbIn N_a N_b (finProdFinEquiv.symm idx).1
          (N_a.inputs (finProdFinEquiv.symm idx).2) =
        (closNetwork N_a N_b).inputs idx := fun _ ↦ rfl
  have hEnd : ∀ idx : Fin (b * a),
      closEmbOut N_a N_b (π (finProdFinEquiv.symm idx)).1
          (N_a.outputs (π (finProdFinEquiv.symm idx)).2) =
        (closNetwork N_a N_b).outputs (πFin idx) := by
    intro idx
    change closEmbOut N_a N_b (π (finProdFinEquiv.symm idx)).1
          (N_a.outputs (π (finProdFinEquiv.symm idx)).2) =
        closEmbOut N_a N_b (finProdFinEquiv.symm (πFin idx)).1
          (N_a.outputs (finProdFinEquiv.symm (πFin idx)).2)
    rw [hπ_eq idx]
  refine ⟨fun idx ↦ (fullWalk (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).copy
      (hStart idx) (hEnd idx),
    fun idx ↦ ?_, fun idx₁ idx₂ hne ↦ ?_⟩
  · dsimp only
    rw [DirWalk.support_copy]
    exact hfull_nodup _ _
  · dsimp only
    rw [DirWalk.support_copy, DirWalk.support_copy]
    apply hfull_disj
    intro hEq
    exact hne (finProdFinEquiv.symm.injective hEq)

/-! ### Lemma 4 (`lem:clos`): Clos Capacity Squaring -/

/-- **Lemma 4 (`lem:clos`, Clos 1953)**: Given a rearrangeable non-blocking network `N` of capacity
`c` with `n` vertices and `m` edges, `closNetwork N N` is a rearrangeable non-blocking network of
capacity `c^2` with `3 * c * n - 2 * c^2` vertices and `3 * c * m` edges. -/
theorem clos_lemma {V : Type*} [Fintype V] {c : ℕ} (N : DirectedNetwork V c)
    (hN : N.IsRearrangeableNonBlocking) :
    (closNetwork N N).IsRearrangeableNonBlocking ∧
    (closNetwork N N).NoEdgeOutToIn ∧
    Nat.card (ClosVertex N N) = 3 * c * Fintype.card V - 2 * c ^ 2 ∧
    edgeCount (closNetwork N N).graph = 3 * c * edgeCount N.graph := by
  refine ⟨closNetwork_isRearrangeableNonBlocking N N hN hN, closNetwork_noEdgeOutToIn N N, ?_, ?_⟩
  · rw [card_closVertex]
    have h1 : 2 * c * Fintype.card V + c * Fintype.card V = 3 * c * Fintype.card V := by ring
    have h2 : 2 * c * c = 2 * c ^ 2 := by ring
    rw [h1, h2]
  · rw [edgeCount_closNetwork]
    ring

end Papers.arxiv_2305_09230
