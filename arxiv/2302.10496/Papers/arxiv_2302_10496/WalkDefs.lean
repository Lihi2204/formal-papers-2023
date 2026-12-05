module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Papers.arxiv_2302_10496.Defs

/-!
# Closed Walks, Parity-Closed Walks, Connected Edge-Subgraphs, and Graph Motifs

This module defines the combinatorial walk and subgraph carriers for `arXiv:2302.10496` on
canonical `SimpleGraph` types under standard Lean axioms:

1. **Closed walks of length `d`**: `ClosedWalkOfLength`, arc/edge traversal counts `walkArcCount`
   and `walkEdgeCount`, Eulerian balance, `IsParityClosedWalk`, `IsCoveringWalk`, counts
   `parityClosedWalkCount` ($P_d(G)$), `coveringClosedWalkCount` ($c_d(G)$), and
   `coveringParityClosedWalkCount` ($p_d(G)$), isomorphism invariance, and acyclic graphs.
2. **Connected edge-subgraphs and motifs**: `ConnectedEdgeSubgraph`, walk support subgraphs
   `walkSupportSubgraph`, partition of parity-closed walks by support subgraph, isomorphism-class
   motifs `GraphMotif` ($\mathcal{G}(m)$), subgraph counts `subgraphIsoCount` ($N_G(\widehat{G})$),
   and the motif decomposition of $P_d(G)$.
-/

@[expose] public section

namespace Papers.arxiv_2302_10496

open scoped Finset

/-! ### 1. Closed Walks of Length `d` and Edge/Arc Traversal Counts -/

/-- A closed walk of length `d` in a simple graph `G`, represented as a function
`Fin (d + 1) → V` whose endpoints coincide and whose consecutive vertices are adjacent. -/
abbrev ClosedWalkOfLength {V : Type*} (G : SimpleGraph V) (d : ℕ) : Type _ :=
  { w : Fin (d + 1) → V //
    w 0 = w (Fin.last d) ∧ ∀ t : Fin d, G.Adj (w t.castSucc) (w t.succ) }

/-- Finiteness of closed walks of length `d` on a finite vertex type. -/
noncomputable instance instFintypeClosedWalkOfLength {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d : ℕ) : Fintype (ClosedWalkOfLength G d) :=
  Fintype.ofFinite (ClosedWalkOfLength G d)

/-- Number of steps of a closed walk `w` traversing the directed arc `(u, v)`. -/
noncomputable def walkArcCount {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) (u v : V) : ℕ := by
  classical
  exact #(Finset.univ.filter fun t : Fin d ↦ w.1 t.castSucc = u ∧ w.1 t.succ = v)

/-- Formula for `walkArcCount` as a filtered cardinality. -/
theorem walkArcCount_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) (u v : V) :
    walkArcCount w u v =
      #(Finset.univ.filter fun t : Fin d ↦ w.1 t.castSucc = u ∧ w.1 t.succ = v) := by
  rw [walkArcCount]
  congr 1; ext t; simp

/-- Number of steps of a closed walk `w` traversing the undirected edge `e`. -/
noncomputable def walkEdgeCount {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) (e : Sym2 V) : ℕ := by
  classical
  exact #(Finset.univ.filter fun t : Fin d ↦ s(w.1 t.castSucc, w.1 t.succ) = e)

/-- Formula for `walkEdgeCount` as a filtered cardinality. -/
theorem walkEdgeCount_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) (e : Sym2 V) :
    walkEdgeCount w e =
      #(Finset.univ.filter fun t : Fin d ↦ s(w.1 t.castSucc, w.1 t.succ) = e) := by
  rw [walkEdgeCount]
  congr 1; ext t; simp

/-- Positivity characterization of `walkEdgeCount`. -/
@[simp]
theorem walkEdgeCount_pos_iff {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) (e : Sym2 V) :
    0 < walkEdgeCount w e ↔ ∃ t : Fin d, s(w.1 t.castSucc, w.1 t.succ) = e := by
  classical
  simp [walkEdgeCount_def, Finset.card_pos, Finset.Nonempty]

/-- For distinct vertices `u ≠ v`, the undirected edge count equals the sum of the two directed
arc counts. -/
theorem walkEdgeCount_mk_of_ne {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) {u v : V} (huv : u ≠ v) :
    walkEdgeCount w s(u, v) = walkArcCount w u v + walkArcCount w v u := by
  classical
  rw [walkEdgeCount_def, walkArcCount_def, walkArcCount_def]
  have hdisj : Disjoint
      (Finset.univ.filter fun t : Fin d ↦ w.1 t.castSucc = u ∧ w.1 t.succ = v)
      (Finset.univ.filter fun t : Fin d ↦ w.1 t.castSucc = v ∧ w.1 t.succ = u) := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2
    exact huv (h1.1.symm.trans h2.1)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext t; simp

/-- Any non-edge of `G` has traversal count `0`. -/
theorem walkEdgeCount_eq_zero_of_not_mem {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) {e : Sym2 V} (he : e ∉ G.edgeSet) :
    walkEdgeCount w e = 0 := by
  classical
  rw [walkEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ ht
  exact he (ht ▸ G.mem_edgeSet.mpr (w.2.2 t))

/-- The sum of all directed arc traversal counts equals the walk length `d`. -/
theorem sum_walkArcCount_eq_length {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) :
    ∑ u : V, ∑ v : V, walkArcCount w u v = d := by
  classical
  calc
    ∑ u : V, ∑ v : V, walkArcCount w u v
        = ∑ p : V × V,
            #(Finset.univ.filter fun t : Fin d ↦ (w.1 t.castSucc, w.1 t.succ) = p) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              simp [walkArcCount_def, Prod.mk.injEq]
    _ = #(Finset.univ : Finset (Fin d)) :=
          (Finset.card_eq_sum_card_fiberwise
            (f := fun t : Fin d ↦ (w.1 t.castSucc, w.1 t.succ))
            fun _ _ ↦ Finset.mem_univ _).symm
    _ = d := by simp

/-- The sum of edge traversal counts over `G.edgeFinset` equals the walk length `d`. -/
theorem sum_walkEdgeCount_eq_length {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] {d : ℕ}
    (w : ClosedWalkOfLength G d) :
    ∑ e ∈ G.edgeFinset, walkEdgeCount w e = d := by
  classical
  calc
    ∑ e ∈ G.edgeFinset, walkEdgeCount w e
        = ∑ e ∈ G.edgeFinset,
            #(Finset.univ.filter fun t : Fin d ↦ s(w.1 t.castSucc, w.1 t.succ) = e) :=
              Finset.sum_congr rfl fun e _ ↦ walkEdgeCount_def w e
    _ = #(Finset.univ : Finset (Fin d)) :=
          (Finset.card_eq_sum_card_fiberwise
            (f := fun t : Fin d ↦ s(w.1 t.castSucc, w.1 t.succ))
            fun t _ ↦ G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (w.2.2 t))).symm
    _ = d := by simp

/-- Eulerian balance of a closed walk: at every vertex `v`, the number of incoming steps equals
the number of outgoing steps. -/
theorem sum_walkArcCount_right_eq_left {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) (v : V) :
    ∑ u : V, walkArcCount w u v = ∑ u : V, walkArcCount w v u := by
  classical
  have hin : ∑ u : V, walkArcCount w u v =
      #(Finset.univ.filter fun t : Fin d ↦ w.1 t.succ = v) := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset V))
      (f := fun t : Fin d ↦ w.1 t.castSucc) fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [walkArcCount_def]; congr 1; ext t; simp [and_comm]
  have hout : ∑ u : V, walkArcCount w v u =
      #(Finset.univ.filter fun t : Fin d ↦ w.1 t.castSucc = v) := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset V))
      (f := fun t : Fin d ↦ w.1 t.succ) fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [walkArcCount_def]; congr 1; ext t; simp
  rw [hin, hout, Finset.card_filter, Finset.card_filter]
  have h1 : (∑ i : Fin (d + 1), if w.1 i = v then (1 : ℕ) else 0) =
      (if w.1 0 = v then 1 else 0) + ∑ t : Fin d, if w.1 t.succ = v then 1 else 0 :=
    Fin.sum_univ_succ _
  have h2 : (∑ i : Fin (d + 1), if w.1 i = v then (1 : ℕ) else 0) =
      (∑ t : Fin d, if w.1 t.castSucc = v then 1 else 0) +
        (if w.1 (Fin.last d) = v then 1 else 0) :=
    Fin.sum_univ_castSucc _
  rw [w.2.1] at h1
  omega

/-- A closed walk is parity-closed if it traverses every undirected edge an even number of times. -/
def IsParityClosedWalk {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) : Prop :=
  ∀ e : Sym2 V, Even (walkEdgeCount w e)

/-- Unapplied definition of `IsParityClosedWalk`. -/
theorem isParityClosedWalk_def {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) :
    IsParityClosedWalk w = (∀ e : Sym2 V, Even (walkEdgeCount w e)) := by rfl

/-- Characterization of `IsParityClosedWalk`. -/
@[simp]
theorem isParityClosedWalk_iff {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {w : ClosedWalkOfLength G d} :
    IsParityClosedWalk w ↔ ∀ e : Sym2 V, Even (walkEdgeCount w e) := by rfl

/-- A closed walk is covering if it traverses every edge of `G` at least once. -/
def IsCoveringWalk {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) : Prop :=
  ∀ e ∈ G.edgeSet, 0 < walkEdgeCount w e

/-- Unapplied definition of `IsCoveringWalk`. -/
theorem isCoveringWalk_def {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (w : ClosedWalkOfLength G d) :
    IsCoveringWalk w = (∀ e ∈ G.edgeSet, 0 < walkEdgeCount w e) := by rfl

/-- Characterization of `IsCoveringWalk`. -/
@[simp]
theorem isCoveringWalk_iff {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {w : ClosedWalkOfLength G d} :
    IsCoveringWalk w ↔ ∀ e ∈ G.edgeSet, 0 < walkEdgeCount w e := by rfl

/-- Number `P_d(G)` of parity-closed walks of length `d` in `G`. -/
noncomputable def parityClosedWalkCount {V : Type*} (G : SimpleGraph V) (d : ℕ) : ℕ :=
  Nat.card { w : ClosedWalkOfLength G d // IsParityClosedWalk w }

/-- Formula for `parityClosedWalkCount` as a filtered cardinality. -/
theorem parityClosedWalkCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    [DecidablePred (IsParityClosedWalk (G := G) (d := d))] :
    parityClosedWalkCount G d =
      #(Finset.univ.filter fun w : ClosedWalkOfLength G d ↦ IsParityClosedWalk w) := by
  rw [parityClosedWalkCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Number `c_d(G)` of covering closed walks of length `d` in `G`. -/
noncomputable def coveringClosedWalkCount {V : Type*} (G : SimpleGraph V) (d : ℕ) : ℕ :=
  Nat.card { w : ClosedWalkOfLength G d // IsCoveringWalk w }

/-- Formula for `coveringClosedWalkCount` as a filtered cardinality. -/
theorem coveringClosedWalkCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    [DecidablePred (IsCoveringWalk (G := G) (d := d))] :
    coveringClosedWalkCount G d =
      #(Finset.univ.filter fun w : ClosedWalkOfLength G d ↦ IsCoveringWalk w) := by
  rw [coveringClosedWalkCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Number `p_d(G)` of covering parity-closed walks of length `d` in `G`. -/
noncomputable def coveringParityClosedWalkCount {V : Type*} (G : SimpleGraph V) (d : ℕ) : ℕ :=
  Nat.card { w : ClosedWalkOfLength G d // IsParityClosedWalk w ∧ IsCoveringWalk w }

/-- Formula for `coveringParityClosedWalkCount` as a filtered cardinality. -/
theorem coveringParityClosedWalkCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    [DecidablePred fun w : ClosedWalkOfLength G d ↦ IsParityClosedWalk w ∧ IsCoveringWalk w] :
    coveringParityClosedWalkCount G d =
      #(Finset.univ.filter fun w : ClosedWalkOfLength G d ↦
        IsParityClosedWalk w ∧ IsCoveringWalk w) := by
  rw [coveringParityClosedWalkCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- At length `0`, every vertex gives a unique trivial parity-closed walk. -/
theorem parityClosedWalkCount_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    parityClosedWalkCount G 0 = Fintype.card V := by
  classical
  rw [parityClosedWalkCount_def]
  have hfilt : (Finset.univ.filter fun w : ClosedWalkOfLength G 0 ↦ IsParityClosedWalk w) =
      Finset.univ := by
    rw [Finset.filter_eq_self]
    intro w _ e
    simp [walkEdgeCount_def]
  rw [hfilt, Finset.card_univ]
  refine Fintype.card_congr
    { toFun := fun w ↦ w.1 0
      invFun := fun v ↦ ⟨fun _ ↦ v, rfl, fun t ↦ Fin.elim0 t⟩
      left_inv := fun w ↦ by ext i; rw [Fin.eq_zero i]
      right_inv := fun _ ↦ rfl }

/-- Every parity-closed walk on a finite graph has even length. -/
private theorem even_of_isParityClosedWalk {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ}
    {w : ClosedWalkOfLength G d} (hw : IsParityClosedWalk w) : Even d := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [← sum_walkEdgeCount_eq_length w]
  exact Finset.even_sum _ fun e _ ↦ hw e

/-- No parity-closed walks of odd length exist. -/
theorem parityClosedWalkCount_eq_zero_of_odd {V : Type*} [Finite V] (G : SimpleGraph V) {d : ℕ}
    (hd : Odd d) : parityClosedWalkCount G d = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  rw [parityClosedWalkCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hw
  exact (Nat.not_even_iff_odd.mpr hd) (even_of_isParityClosedWalk hw)

/-- No covering parity-closed walks of odd length exist. -/
theorem coveringParityClosedWalkCount_eq_zero_of_odd {V : Type*} [Finite V] (G : SimpleGraph V)
    {d : ℕ} (hd : Odd d) : coveringParityClosedWalkCount G d = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  rw [coveringParityClosedWalkCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hw
  exact (Nat.not_even_iff_odd.mpr hd) (even_of_isParityClosedWalk hw.1)

/-- A covering parity-closed walk traverses every edge at least twice. -/
private theorem two_mul_edgeFinset_le_of_covering_parity {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} {w : ClosedWalkOfLength G d}
    (hp : IsParityClosedWalk w) (hc : IsCoveringWalk w) : 2 * #G.edgeFinset ≤ d := by
  have hle : ∀ e ∈ G.edgeFinset, 2 ≤ walkEdgeCount w e := by
    intro e he
    have hpos : 0 < walkEdgeCount w e := hc e (G.mem_edgeFinset.mp he)
    rcases hp e with ⟨k, hk⟩
    omega
  calc
    2 * #G.edgeFinset = ∑ _e ∈ G.edgeFinset, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ G.edgeFinset, walkEdgeCount w e := Finset.sum_le_sum hle
    _ = d := sum_walkEdgeCount_eq_length w

/-- No covering parity-closed walks exist when `d < 2 * #G.edgeFinset`. -/
theorem coveringParityClosedWalkCount_eq_zero_of_lt {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] {d : ℕ} (hd : d < 2 * #G.edgeFinset) :
    coveringParityClosedWalkCount G d = 0 := by
  rw [coveringParityClosedWalkCount]
  exact Nat.card_eq_zero.mpr <| Or.inl
    ⟨fun ⟨w, hw⟩ ↦ not_le_of_gt hd (two_mul_edgeFinset_le_of_covering_parity hw.1 hw.2)⟩

/-- Transporting closed walks across a graph isomorphism `e : G ≃g H`. -/
private def closedWalkEquivOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (d : ℕ) : ClosedWalkOfLength G d ≃ ClosedWalkOfLength H d where
  toFun w := ⟨fun i ↦ e (w.1 i), congrArg e w.2.1, fun t ↦ e.map_rel_iff.mpr (w.2.2 t)⟩
  invFun w := ⟨fun i ↦ e.symm (w.1 i), congrArg e.symm w.2.1,
    fun t ↦ e.symm.map_rel_iff.mpr (w.2.2 t)⟩
  left_inv w := by ext i; exact e.symm_apply_apply (w.1 i)
  right_inv w := by ext i; exact e.apply_symm_apply (w.1 i)

private theorem walkEdgeCount_closedWalkEquivOfIso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} (w : ClosedWalkOfLength G d) (x : Sym2 V) :
    walkEdgeCount (closedWalkEquivOfIso e d w) (Sym2.map e x) = walkEdgeCount w x := by
  classical
  rw [walkEdgeCount_def, walkEdgeCount_def]
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change Sym2.map e s(w.1 t.castSucc, w.1 t.succ) = Sym2.map e x ↔ _
  exact (Sym2.map.injective e.injective).eq_iff

private theorem isParityClosedWalk_closedWalkEquivOfIso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} (w : ClosedWalkOfLength G d) :
    IsParityClosedWalk (closedWalkEquivOfIso e d w) ↔ IsParityClosedWalk w := by
  constructor
  · intro h x
    simpa [walkEdgeCount_closedWalkEquivOfIso e w x] using h (Sym2.map e x)
  · intro h y
    have hy : y = Sym2.map e (Sym2.map e.symm y) := by
      induction y using Sym2.ind with | _ u v => simp
    rw [hy, walkEdgeCount_closedWalkEquivOfIso]
    exact h _

private theorem isCoveringWalk_closedWalkEquivOfIso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} (w : ClosedWalkOfLength G d) :
    IsCoveringWalk (closedWalkEquivOfIso e d w) ↔ IsCoveringWalk w := by
  constructor
  · intro h x hx
    have hx' : Sym2.map e x ∈ H.edgeSet := by
      induction x using Sym2.ind with
      | _ u v => exact H.mem_edgeSet.mpr (e.map_rel_iff.mpr (G.mem_edgeSet.mp hx))
    simpa [walkEdgeCount_closedWalkEquivOfIso e w x] using h _ hx'
  · intro h y hy
    have hy' : Sym2.map e.symm y ∈ G.edgeSet := by
      induction y using Sym2.ind with
      | _ u v => exact G.mem_edgeSet.mpr (e.symm.map_rel_iff.mpr (H.mem_edgeSet.mp hy))
    have heq : y = Sym2.map e (Sym2.map e.symm y) := by
      induction y using Sym2.ind with | _ u v => simp
    rw [heq, walkEdgeCount_closedWalkEquivOfIso]
    exact h _ hy'

/-- `coveringParityClosedWalkCount` is invariant under graph isomorphism. -/
theorem coveringParityClosedWalkCount_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (d : ℕ) :
    coveringParityClosedWalkCount G d = coveringParityClosedWalkCount H d :=
  Nat.card_congr <| Equiv.subtypeEquiv (closedWalkEquivOfIso e d) fun w ↦ by
    simp only [isParityClosedWalk_closedWalkEquivOfIso, isCoveringWalk_closedWalkEquivOfIso]

/-- `coveringClosedWalkCount` is invariant under graph isomorphism. -/
theorem coveringClosedWalkCount_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (d : ℕ) :
    coveringClosedWalkCount G d = coveringClosedWalkCount H d :=
  Nat.card_congr <| Equiv.subtypeEquiv (closedWalkEquivOfIso e d) fun w ↦
    (isCoveringWalk_closedWalkEquivOfIso e w).symm

/-- `parityClosedWalkCount` is invariant under graph isomorphism. -/
theorem parityClosedWalkCount_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (d : ℕ) :
    parityClosedWalkCount G d = parityClosedWalkCount H d :=
  Nat.card_congr <| Equiv.subtypeEquiv (closedWalkEquivOfIso e d) fun w ↦
    (isParityClosedWalk_closedWalkEquivOfIso e w).symm

/-- Telescoping product for a `±1`-valued sequence on `Fin (d + 1)`. -/
private theorem prod_sign_adj {d : ℕ} (f : Fin (d + 1) → ℤ) (hf : ∀ i, f i * f i = 1) :
    ∏ t : Fin d, (f t.castSucc * f t.succ) = f 0 * f (Fin.last d) := by
  induction d with
  | zero => simp [hf 0]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have hprev := ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
    change (∏ t : Fin n, f t.castSucc.castSucc * f t.succ.castSucc) *
      (f (Fin.last n).castSucc * f (Fin.last (n + 1))) = f 0 * f (Fin.last (n + 1))
    rw [hprev]
    calc
      f 0 * f (Fin.last n).castSucc * (f (Fin.last n).castSucc * f (Fin.last (n + 1)))
          = f 0 * (f (Fin.last n).castSucc * f (Fin.last n).castSucc) *
              f (Fin.last (n + 1)) := by ring
      _ = f 0 * f (Fin.last (n + 1)) := by rw [hf, mul_one]

/-- Every closed walk in an acyclic graph is parity-closed. -/
theorem isParityClosedWalk_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {d : ℕ} (w : ClosedWalkOfLength G d) : IsParityClosedWalk w := by
  classical
  intro e
  by_cases he : e ∈ G.edgeSet
  · induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      have hbr : G.IsBridge s(u, v) := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG huv
      have hnot : ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
        SimpleGraph.isBridge_iff.mp hbr
      let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
      let S : Set V := { x : V | G'.Reachable u x }
      let f : Fin (d + 1) → ℤ := fun i ↦ if w.1 i ∈ S then 1 else -1
      have hf : ∀ i, f i * f i = 1 := fun i ↦ by dsimp only [f]; split_ifs <;> norm_num
      have hstep : ∀ t : Fin d,
          f t.castSucc * f t.succ =
            if s(w.1 t.castSucc, w.1 t.succ) = s(u, v) then (-1 : ℤ) else 1 := by
        intro t
        dsimp only [f]
        by_cases ht : s(w.1 t.castSucc, w.1 t.succ) = s(u, v)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
          rcases Sym2.eq_iff.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu : w.1 t.castSucc ∈ S := by rw [h1]; exact SimpleGraph.Reachable.refl u
            have hv : w.1 t.succ ∉ S := by rw [h2]; exact hnot
            simp [hu, hv]
          · have hv : w.1 t.castSucc ∉ S := by rw [h1]; exact hnot
            have hu : w.1 t.succ ∈ S := by rw [h2]; exact SimpleGraph.Reachable.refl u
            simp [hu, hv]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
          have hadj' : G'.Adj (w.1 t.castSucc) (w.1 t.succ) := ⟨w.2.2 t, by simp [ht]⟩
          have hiff : w.1 t.castSucc ∈ S ↔ w.1 t.succ ∈ S :=
            ⟨fun h ↦ h.trans hadj'.reachable, fun h ↦ h.trans hadj'.symm.reachable⟩
          by_cases hmem : w.1 t.castSucc ∈ S
          · simp [hmem, hiff.mp hmem]
          · simp [hmem, mt hiff.mpr hmem]
      have hprod : (-1 : ℤ) ^ walkEdgeCount w s(u, v) = 1 := by
        calc
          (-1 : ℤ) ^ walkEdgeCount w s(u, v)
              = ∏ t : Fin d,
                  (if s(w.1 t.castSucc, w.1 t.succ) = s(u, v) then (-1 : ℤ) else 1) := by
                    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
                      walkEdgeCount_def]
          _ = ∏ t : Fin d, (f t.castSucc * f t.succ) :=
                Finset.prod_congr rfl fun t _ ↦ (hstep t).symm
          _ = f 0 * f (Fin.last d) := prod_sign_adj f hf
          _ = 1 := by
                have h0 : f 0 = f (Fin.last d) := by simp [f, w.2.1]
                rw [h0, hf]
      exact neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1) |>.mp hprod
  · rw [walkEdgeCount_eq_zero_of_not_mem w he]
    exact Even.zero

/-- In an acyclic graph, `p_d(G) = c_d(G)`. -/
theorem coveringParityClosedWalkCount_eq_coveringClosedWalkCount_of_isAcyclic {V : Type*}
    {G : SimpleGraph V} (hG : G.IsAcyclic) (d : ℕ) :
    coveringParityClosedWalkCount G d = coveringClosedWalkCount G d :=
  Nat.card_congr <| Equiv.subtypeEquivRight fun w ↦ by
    simp only [isParityClosedWalk_of_isAcyclic hG w, true_and]

/-- In an acyclic graph, `P_d(G)` equals the total number of closed walks of length `d`. -/
theorem parityClosedWalkCount_eq_card_closedWalk_of_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (d : ℕ) :
    parityClosedWalkCount G d = Fintype.card (ClosedWalkOfLength G d) := by
  classical
  rw [parityClosedWalkCount_def]
  have hfilt : (Finset.univ.filter fun w : ClosedWalkOfLength G d ↦ IsParityClosedWalk w) =
      Finset.univ := by
    rw [Finset.filter_eq_self]
    intro w _
    exact isParityClosedWalk_of_isAcyclic hG w
  rw [hfilt, Finset.card_univ]

/-! ### 2. Connected Edge-Subgraphs and Walk Support Decomposition -/

/-- A connected subgraph of `G` containing at least one edge. -/
abbrev ConnectedEdgeSubgraph {V : Type*} (G : SimpleGraph V) : Type _ :=
  { H : G.Subgraph // H.coe.Connected ∧ H.edgeSet.Nonempty }

/-- Finiteness of `ConnectedEdgeSubgraph G` on a finite vertex type. -/
noncomputable instance instFintypeConnectedEdgeSubgraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Fintype (ConnectedEdgeSubgraph G) := by
  have : Finite G.Subgraph :=
    Finite.of_injective (fun H : G.Subgraph ↦ (H.verts, H.Adj)) fun H₁ H₂ h ↦
      SimpleGraph.Subgraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Fintype.ofFinite (ConnectedEdgeSubgraph G)

/-- Every `ConnectedEdgeSubgraph` has at least one edge. -/
theorem ConnectedEdgeSubgraph.edgeFinset_nonempty {V : Type*} {G : SimpleGraph V}
    (H : ConnectedEdgeSubgraph G) [Fintype H.1.coe.edgeSet] : 1 ≤ #H.1.coe.edgeFinset := by
  rcases H.2.2 with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : H.1.Adj u v := H.1.mem_edgeSet.mp he
    refine Finset.one_le_card.mpr ⟨s(⟨u, H.1.edge_vert huv⟩, ⟨v, H.1.edge_vert huv.symm⟩), ?_⟩
    exact H.1.coe.mem_edgeFinset.mpr huv

/-- Every `ConnectedEdgeSubgraph` has at least two vertices. -/
theorem ConnectedEdgeSubgraph.two_le_card_verts {V : Type*} {G : SimpleGraph V}
    (H : ConnectedEdgeSubgraph G) [Fintype H.1.verts] : 2 ≤ Fintype.card H.1.verts := by
  rcases H.2.2 with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : H.1.Adj u v := H.1.mem_edgeSet.mp he
    have hlt : 1 < Fintype.card H.1.verts := Fintype.one_lt_card_iff.mpr
      ⟨⟨u, H.1.edge_vert huv⟩, ⟨v, H.1.edge_vert huv.symm⟩,
        fun h ↦ G.ne_of_adj (H.1.adj_sub huv) (congrArg Subtype.val h)⟩
    omega

/-- In a connected edge-subgraph, a vertex lies in `H.1.verts` iff it is incident to an edge. -/
private theorem mem_verts_iff_exists_adj {V : Type*} {G : SimpleGraph V}
    (H : ConnectedEdgeSubgraph G) (v : V) :
    v ∈ H.1.verts ↔ ∃ u : V, H.1.Adj v u := by
  constructor
  · intro hv
    rcases H.2.2 with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.1.Adj a b := H.1.mem_edgeSet.mp he
      by_cases hva : v = a
      · exact ⟨b, hva ▸ hab⟩
      · obtain ⟨p⟩ := H.2.1 ⟨v, hv⟩ ⟨a, H.1.edge_vert hab⟩
        cases p with
        | nil => exact absurd rfl hva
        | @cons _ w _ hvw _ => exact ⟨w.1, hvw⟩
  · rintro ⟨u, huv⟩
    exact H.1.edge_vert huv

/-- Two `ConnectedEdgeSubgraph`s with the same edge set are equal. -/
theorem ConnectedEdgeSubgraph.edgeSet_inj {V : Type*} {G : SimpleGraph V}
    {H₁ H₂ : ConnectedEdgeSubgraph G} (h : H₁.1.edgeSet = H₂.1.edgeSet) : H₁ = H₂ := by
  have hadj : H₁.1.Adj = H₂.1.Adj := by
    funext u v
    exact propext (by rw [← H₁.1.mem_edgeSet, ← H₂.1.mem_edgeSet, h])
  have hverts : H₁.1.verts = H₂.1.verts := by
    ext v; rw [mem_verts_iff_exists_adj H₁, mem_verts_iff_exists_adj H₂, hadj]
  exact Subtype.ext (SimpleGraph.Subgraph.ext hverts hadj)

/-- The connected edge-subgraph spanned by the vertices and traversed edges of a closed walk
of length `d ≥ 1`. -/
noncomputable def walkSupportSubgraph {V : Type*} {G : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d)
    (w : ClosedWalkOfLength G d) : ConnectedEdgeSubgraph G := by
  let H : G.Subgraph :=
    { verts := { v : V | ∃ i : Fin (d + 1), w.1 i = v }
      Adj := fun u v ↦ 0 < walkEdgeCount w s(u, v)
      adj_sub := fun {u v} h ↦ by
        rcases (walkEdgeCount_pos_iff w s(u, v)).mp h with ⟨t, ht⟩
        exact G.mem_edgeSet.mp (ht ▸ G.mem_edgeSet.mpr (w.2.2 t))
      edge_vert := fun {u v} h ↦ by
        rcases (walkEdgeCount_pos_iff w s(u, v)).mp h with ⟨t, ht⟩
        rcases Sym2.eq_iff.mp ht with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨t.castSucc, h1⟩
        · exact ⟨t.succ, h2⟩
      symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩ }
  have hconn : H.coe.Connected := by
    have hreach : ∀ k : ℕ, (hk : k ≤ d) →
        H.coe.Reachable ⟨w.1 0, 0, rfl⟩ ⟨w.1 ⟨k, Nat.lt_succ_of_le hk⟩, ⟨k, _⟩, rfl⟩ := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        intro hn
        let t : Fin d := ⟨n, hn⟩
        have hadj : H.coe.Adj ⟨w.1 t.castSucc, t.castSucc, rfl⟩ ⟨w.1 t.succ, t.succ, rfl⟩ :=
          (walkEdgeCount_pos_iff w _).mpr ⟨t, rfl⟩
        exact (ih (Nat.le_of_succ_le hn)).trans hadj.reachable
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨w.1 0, 0, rfl⟩⟩ }
    rcases x with ⟨x, i, rfl⟩; rcases y with ⟨y, j, rfl⟩
    exact (hreach i.1 (Nat.le_of_lt_succ i.2)).symm.trans (hreach j.1 (Nat.le_of_lt_succ j.2))
  have hedge : H.edgeSet.Nonempty :=
    ⟨s(w.1 (⟨0, hd⟩ : Fin d).castSucc, w.1 (⟨0, hd⟩ : Fin d).succ),
      H.mem_edgeSet.mpr ((walkEdgeCount_pos_iff w _).mpr ⟨⟨0, hd⟩, rfl⟩)⟩
  exact ⟨H, hconn, hedge⟩

/-- Membership characterization for the vertex set of `walkSupportSubgraph`. -/
@[simp]
theorem mem_walkSupportSubgraph_verts {V : Type*} {G : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d)
    (w : ClosedWalkOfLength G d) (v : V) :
    v ∈ (walkSupportSubgraph hd w).1.verts ↔ ∃ i : Fin (d + 1), w.1 i = v := by rfl

/-- Membership characterization for the edge set of `walkSupportSubgraph`. -/
@[simp]
theorem mem_walkSupportSubgraph_edgeSet {V : Type*} {G : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d)
    (w : ClosedWalkOfLength G d) (e : Sym2 V) :
    e ∈ (walkSupportSubgraph hd w).1.edgeSet ↔ 0 < walkEdgeCount w e := by
  induction e using Sym2.ind with | _ u v => rfl

/-- Restriction of a closed walk `w` to its support subgraph `walkSupportSubgraph hd w`. -/
noncomputable def walkRestrictSupport {V : Type*} {G : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d)
    (w : ClosedWalkOfLength G d) : ClosedWalkOfLength (walkSupportSubgraph hd w).1.coe d :=
  ⟨fun i ↦ ⟨w.1 i, i, rfl⟩, Subtype.ext w.2.1, fun t ↦ (walkEdgeCount_pos_iff w _).mpr ⟨t, rfl⟩⟩

/-- Lifting a closed walk in a subgraph `H.coe` back to the ambient graph `G`. -/
private def walkLiftSubgraph {V : Type*} {G : SimpleGraph V} {d : ℕ} (H : G.Subgraph)
    (w : ClosedWalkOfLength H.coe d) : ClosedWalkOfLength G d :=
  ⟨fun i ↦ (w.1 i).1, congrArg Subtype.val w.2.1, fun t ↦ H.adj_sub (w.2.2 t)⟩

private theorem walkEdgeCount_walkLiftSubgraph {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (H : G.Subgraph) (w : ClosedWalkOfLength H.coe d) (e : Sym2 H.verts) :
    walkEdgeCount (walkLiftSubgraph H w) (Sym2.map Subtype.val e) = walkEdgeCount w e := by
  classical
  rw [walkEdgeCount_def, walkEdgeCount_def]
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change Sym2.map Subtype.val s(w.1 t.castSucc, w.1 t.succ) = Sym2.map Subtype.val e ↔ _
  exact (Sym2.map.injective Subtype.val_injective).eq_iff

private theorem isParityClosedWalk_walkLiftSubgraph_iff {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (H : G.Subgraph) (w : ClosedWalkOfLength H.coe d) :
    IsParityClosedWalk (walkLiftSubgraph H w) ↔ IsParityClosedWalk w := by
  constructor
  · intro hp e
    simpa [walkEdgeCount_walkLiftSubgraph H w e] using hp (Sym2.map Subtype.val e)
  · intro hp e
    by_cases hpos : 0 < walkEdgeCount (walkLiftSubgraph H w) e
    · rcases (walkEdgeCount_pos_iff _ e).mp hpos with ⟨t, ht⟩
      have he : e = Sym2.map Subtype.val s(w.1 t.castSucc, w.1 t.succ) := ht.symm
      rw [he, walkEdgeCount_walkLiftSubgraph]
      exact hp _
    · rw [Nat.eq_zero_of_not_pos hpos]; exact Even.zero

/-- `walkRestrictSupport` is a covering closed walk on the support subgraph. -/
theorem walkRestrictSupport_isCovering {V : Type*} {G : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d)
    (w : ClosedWalkOfLength G d) : IsCoveringWalk (walkRestrictSupport hd w) := by
  intro e he
  have hlift : walkLiftSubgraph (walkSupportSubgraph hd w).1 (walkRestrictSupport hd w) = w := by
    ext i; rfl
  rw [← walkEdgeCount_walkLiftSubgraph, hlift]
  induction e using Sym2.ind with | _ u v => exact he

/-- `walkRestrictSupport` preserves `IsParityClosedWalk`. -/
theorem walkRestrictSupport_isParityClosed_iff {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hd : 1 ≤ d) (w : ClosedWalkOfLength G d) :
    IsParityClosedWalk (walkRestrictSupport hd w) ↔ IsParityClosedWalk w := by
  have hlift : walkLiftSubgraph (walkSupportSubgraph hd w).1 (walkRestrictSupport hd w) = w := by
    ext i; rfl
  rw [← isParityClosedWalk_walkLiftSubgraph_iff, hlift]

private theorem walkSupportSubgraph_walkLiftSubgraph {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hd : 1 ≤ d) (H : ConnectedEdgeSubgraph G) {w : ClosedWalkOfLength H.1.coe d}
    (hc : IsCoveringWalk w) :
    walkSupportSubgraph hd (walkLiftSubgraph H.1 w) = H := by
  apply ConnectedEdgeSubgraph.edgeSet_inj
  ext e
  rw [mem_walkSupportSubgraph_edgeSet]
  constructor
  · intro hpos
    rcases (walkEdgeCount_pos_iff _ e).mp hpos with ⟨t, ht⟩
    exact ht ▸ H.1.mem_edgeSet.mpr (w.2.2 t)
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : H.1.Adj u v := H.1.mem_edgeSet.mp he
      let e' : Sym2 H.1.verts := s(⟨u, H.1.edge_vert huv⟩, ⟨v, H.1.edge_vert huv.symm⟩)
      have hpos : 0 < walkEdgeCount w e' := hc e' huv
      rw [← walkEdgeCount_walkLiftSubgraph H.1 w e'] at hpos
      exact hpos

/-- Exact partition of parity-closed walks of length `d ≥ 1` by their connected edge-subgraph
support, whose edge count is at most `d / 2`. -/
theorem parityClosedWalkCount_eq_sum_connectedEdgeSubgraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d) :
    parityClosedWalkCount G d =
      ∑ H ∈ (Finset.univ.filter fun H : ConnectedEdgeSubgraph G ↦
          Nat.card H.1.coe.edgeSet ≤ d / 2),
        coveringParityClosedWalkCount H.1.coe d := by
  classical
  rw [parityClosedWalkCount_def]
  have hmap : ∀ w ∈ (Finset.univ.filter fun w : ClosedWalkOfLength G d ↦ IsParityClosedWalk w),
      walkSupportSubgraph hd w ∈
        (Finset.univ.filter fun H : ConnectedEdgeSubgraph G ↦
          Nat.card H.1.coe.edgeSet ≤ d / 2) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    let _ : Fintype (walkSupportSubgraph hd w).1.verts := Fintype.ofFinite _
    let _ : Fintype (walkSupportSubgraph hd w).1.coe.edgeSet := Fintype.ofFinite _
    have h2 := two_mul_edgeFinset_le_of_covering_parity
      ((walkRestrictSupport_isParityClosed_iff hd w).mpr hw) (walkRestrictSupport_isCovering hd w)
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    change #((walkSupportSubgraph hd w).1.coe.edgeFinset) ≤ d / 2
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  let _ : Fintype H.1.verts := Fintype.ofFinite _
  rw [coveringParityClosedWalkCount_def]
  symm
  refine Finset.card_bij (fun w' _ ↦ walkLiftSubgraph H.1 w') ?_ ?_ ?_
  · intro w' hw'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
    exact ⟨(isParityClosedWalk_walkLiftSubgraph_iff H.1 w').mpr hw'.1,
      walkSupportSubgraph_walkLiftSubgraph hd H hw'.2⟩
  · intro w₁ _ w₂ _ heq
    ext i
    exact congrArg (fun w : ClosedWalkOfLength G d ↦ w.1 i) heq
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hp, hH⟩
    have hv : ∀ i : Fin (d + 1), w.1 i ∈ H.1.verts := fun i ↦ hH ▸ ⟨i, rfl⟩
    have hadj : ∀ t : Fin d, H.1.Adj (w.1 t.castSucc) (w.1 t.succ) := fun t ↦
      hH ▸ (walkEdgeCount_pos_iff w _).mpr ⟨t, rfl⟩
    let w' : ClosedWalkOfLength H.1.coe d := ⟨fun i ↦ ⟨w.1 i, hv i⟩, Subtype.ext w.2.1, hadj⟩
    refine ⟨w', ?_, by ext i; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlift : walkLiftSubgraph H.1 w' = w := by ext i; rfl
    refine ⟨(isParityClosedWalk_walkLiftSubgraph_iff H.1 w').mp (hlift.symm ▸ hp), ?_⟩
    intro e he
    rw [← walkEdgeCount_walkLiftSubgraph H.1 w' e, hlift]
    set e0 : Sym2 V := Sym2.map Subtype.val e
    have he0 : e0 ∈ H.1.edgeSet := by
      induction e using Sym2.ind with | _ u v => exact H.1.mem_edgeSet.mpr he
    rw [← hH] at he0
    exact (mem_walkSupportSubgraph_edgeSet hd w e0).mp he0

/-! ### 3. Graph Motifs $\mathcal{G}(m)$ and Subgraph Multiplicity Sums -/

/-- The isomorphism setoid on connected edge-subgraphs of `G` with at most `m` edges. -/
noncomputable def motifSetoid {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    Setoid { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m } where
  r H₁ H₂ := Nonempty (H₁.1.1.coe ≃g H₂.1.1.coe)
  iseqv :=
    { refl := fun _ ↦ ⟨SimpleGraph.Iso.refl⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Characterization of equivalence in `motifSetoid`. -/
@[simp]
theorem motifSetoid_iff {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (H₁ H₂ : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m }) :
    (motifSetoid G m).r H₁ H₂ ↔ Nonempty (H₁.1.1.coe ≃g H₂.1.1.coe) := by rfl

/-- The finite set $\mathcal{G}(m)$ of isomorphism classes of connected edge-subgraphs of `G`
with at most `m` edges. -/
abbrev GraphMotif {V : Type*} (G : SimpleGraph V) (m : ℕ) : Type _ :=
  Quotient (motifSetoid G m)

/-- Finiteness of `GraphMotif G m`. -/
noncomputable instance instFintypeGraphMotif {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    Fintype (GraphMotif G m) :=
  Fintype.ofFinite (GraphMotif G m)

/-- Decidable equality on `GraphMotif G m`. -/
noncomputable instance instDecidableEqGraphMotif {V : Type*} (G : SimpleGraph V)
    (m : ℕ) : DecidableEq (GraphMotif G m) :=
  Classical.decEq (GraphMotif G m)

/-- Number of vertices of a graph motif `M`. -/
noncomputable def motifVertCard {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (M : GraphMotif G m) : ℕ :=
  Quotient.liftOn M (fun H ↦ Nat.card H.1.1.verts) fun _ _ h ↦
    let ⟨e⟩ := (motifSetoid_iff G m _ _).mp h
    Nat.card_congr e.toEquiv

/-- Evaluation of `motifVertCard` on a quotient class. -/
@[simp]
theorem motifVertCard_mk {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (H : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m }) :
    motifVertCard (Quotient.mk (motifSetoid G m) H) = Nat.card H.1.1.verts := by rfl

/-- Number of edges of a graph motif `M`. -/
noncomputable def motifEdgeCard {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (M : GraphMotif G m) : ℕ :=
  Quotient.liftOn M (fun H ↦ Nat.card H.1.1.coe.edgeSet) fun _ _ h ↦
    let ⟨e⟩ := (motifSetoid_iff G m _ _).mp h
    Nat.card_congr e.mapEdgeSet

/-- Evaluation of `motifEdgeCard` on a quotient class. -/
@[simp]
theorem motifEdgeCard_mk {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (H : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m }) :
    motifEdgeCard (Quotient.mk (motifSetoid G m) H) = Nat.card H.1.1.coe.edgeSet := by rfl

/-- Every motif in `GraphMotif G m` has at most `m` edges. -/
theorem motifEdgeCard_le {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (M : GraphMotif G m) : motifEdgeCard M ≤ m :=
  Quotient.inductionOn M fun H ↦ H.2

/-- Every motif has at least `1` edge. -/
theorem one_le_motifEdgeCard {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    (M : GraphMotif G m) : 1 ≤ motifEdgeCard M := by
  exact Quotient.inductionOn M fun H ↦ by
    let _ : Fintype H.1.1.coe.edgeSet := Fintype.ofFinite _
    rw [motifEdgeCard_mk, Nat.card_eq_fintype_card, ← Set.toFinset_card]
    exact ConnectedEdgeSubgraph.edgeFinset_nonempty H.1

/-- Every motif has at least `2` vertices. -/
theorem two_le_motifVertCard {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    (M : GraphMotif G m) : 2 ≤ motifVertCard M := by
  exact Quotient.inductionOn M fun H ↦ by
    let _ : Fintype H.1.1.verts := Fintype.ofFinite _
    rw [motifVertCard_mk, Nat.card_eq_fintype_card]
    exact ConnectedEdgeSubgraph.two_le_card_verts H.1

/-- Number `p_d(M)` of covering parity-closed walks of length `d` in a motif `M`. -/
noncomputable def motifCoveringParityWalkCount {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (M : GraphMotif G m) (d : ℕ) : ℕ :=
  Quotient.liftOn M (fun H ↦ coveringParityClosedWalkCount H.1.1.coe d) fun _ _ h ↦
    let ⟨e⟩ := (motifSetoid_iff G m _ _).mp h
    coveringParityClosedWalkCount_congr e d

/-- Evaluation of `motifCoveringParityWalkCount` on a quotient class. -/
@[simp]
theorem motifCoveringParityWalkCount_mk {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (H : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m }) (d : ℕ) :
    motifCoveringParityWalkCount (Quotient.mk (motifSetoid G m) H) d =
      coveringParityClosedWalkCount H.1.1.coe d := by rfl

/-- Number `c_d(M)` of covering closed walks of length `d` in a motif `M`. -/
noncomputable def motifCoveringWalkCount {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (M : GraphMotif G m) (d : ℕ) : ℕ :=
  Quotient.liftOn M (fun H ↦ coveringClosedWalkCount H.1.1.coe d) fun _ _ h ↦
    let ⟨e⟩ := (motifSetoid_iff G m _ _).mp h
    coveringClosedWalkCount_congr e d

/-- Evaluation of `motifCoveringWalkCount` on a quotient class. -/
@[simp]
theorem motifCoveringWalkCount_mk {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (H : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m }) (d : ℕ) :
    motifCoveringWalkCount (Quotient.mk (motifSetoid G m) H) d =
      coveringClosedWalkCount H.1.1.coe d := by rfl

/-- Number `N_G(M)` of connected edge-subgraphs of `G` with at most `m` edges isomorphic to `M`. -/
noncomputable def subgraphIsoCount {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (M : GraphMotif G m) : ℕ :=
  #(Finset.univ.filter fun H : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m } ↦
    Quotient.mk (motifSetoid G m) H = M)

/-- Formula for `subgraphIsoCount` as a fiber cardinality. -/
theorem subgraphIsoCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (M : GraphMotif G m) :
    subgraphIsoCount G M =
      #(Finset.univ.filter
        fun H : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m } ↦
          Quotient.mk (motifSetoid G m) H = M) := by rfl

/-- Every motif occurring in `G` has strictly positive subgraph count `N_G(M) > 0`. -/
theorem subgraphIsoCount_pos {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (M : GraphMotif G m) : 0 < subgraphIsoCount G M :=
  Quotient.inductionOn M fun H ↦ by
    rw [subgraphIsoCount_def, Finset.card_pos]
    exact ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Grouping a sum over connected edge-subgraphs of `G` (with `≤ m` edges) by isomorphism class
in `GraphMotif G m`. -/
theorem sum_connectedEdgeSubgraph_eq_sum_graphMotif {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m : ℕ) {R : Type*} [Semiring R] (f : ConnectedEdgeSubgraph G → R)
    (hf : ∀ H₁ H₂ : ConnectedEdgeSubgraph G, Nonempty (H₁.1.coe ≃g H₂.1.coe) → f H₁ = f H₂) :
    ∑ H : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m }, f H.1 =
      ∑ M : GraphMotif G m,
        (subgraphIsoCount G M : R) *
          Quotient.liftOn M (fun H ↦ f H.1)
            (fun _ _ h ↦ hf _ _ ((motifSetoid_iff G m _ _).mp h)) := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := Quotient.mk (motifSetoid G m))
    (t := (Finset.univ : Finset (GraphMotif G m)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hconst : ∀ H ∈ Finset.univ.filter
      (fun H : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m } ↦
        Quotient.mk (motifSetoid G m) H = M),
      f H.1 = Quotient.liftOn M (fun H ↦ f H.1)
        (fun _ _ h ↦ hf _ _ ((motifSetoid_iff G m _ _).mp h)) := by
    intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
    rw [← hH]; rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, subgraphIsoCount_def]

/-- Motif decomposition of `P_d(G)` for `1 ≤ d`:
`P_d(G) = ∑ M : GraphMotif G (d / 2), p_d(M) * N_G(M)`. -/
theorem parityClosedWalkCount_eq_sum_graphMotif {V : Type*} [Fintype V] (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) :
    parityClosedWalkCount G d =
      ∑ M : GraphMotif G (d / 2), motifCoveringParityWalkCount M d * subgraphIsoCount G M := by
  classical
  rw [parityClosedWalkCount_eq_sum_connectedEdgeSubgraph G hd]
  have hsub :
      (∑ H ∈ (Finset.univ.filter fun H : ConnectedEdgeSubgraph G ↦
          Nat.card H.1.coe.edgeSet ≤ d / 2),
          coveringParityClosedWalkCount H.1.coe d) =
        ∑ H : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ d / 2 },
          coveringParityClosedWalkCount H.1.1.coe d := by
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_equiv
      { toFun := fun H ↦ ⟨H.1, (Finset.mem_filter.mp H.2).2⟩
        invFun := fun H ↦ ⟨H.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } (fun _ ↦ by simp only [Finset.mem_univ]) (fun _ _ ↦ rfl)
  rw [hsub, sum_connectedEdgeSubgraph_eq_sum_graphMotif G (d / 2)
    (fun H ↦ coveringParityClosedWalkCount H.1.coe d)
    (fun _ _ ⟨e⟩ ↦ coveringParityClosedWalkCount_congr e d)]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Nat.cast_id, mul_comm]; rfl

/-- Monotone embedding `GraphMotif G m₁ ↪ GraphMotif G m₂` for `m₁ ≤ m₂`. -/
noncomputable def graphMotif_mono_embed {V : Type*} (G : SimpleGraph V)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : GraphMotif G m₁ ↪ GraphMotif G m₂ where
  toFun := Quotient.lift
    (fun H ↦ Quotient.mk (motifSetoid G m₂) ⟨H.1, H.2.trans h⟩)
    (fun _ _ heq ↦ Quotient.sound
      ((motifSetoid_iff G m₂ _ _).mpr ((motifSetoid_iff G m₁ _ _).mp heq)))
  inj' M₁ M₂ := Quotient.inductionOn₂ M₁ M₂ fun _ _ heq ↦
    Quotient.sound ((motifSetoid_iff G m₁ _ _).mpr
      ((motifSetoid_iff G m₂ _ _).mp (Quotient.exact heq)))

/-- Evaluation of `graphMotif_mono_embed` on a quotient class. -/
@[simp]
theorem graphMotif_mono_embed_mk {V : Type*} (G : SimpleGraph V)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (H : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m₁ }) :
    graphMotif_mono_embed G h (Quotient.mk (motifSetoid G m₁) H) =
      Quotient.mk (motifSetoid G m₂) ⟨H.1, H.2.trans h⟩ := by rfl

/-- `graphMotif_mono_embed` preserves `motifVertCard`. -/
@[simp]
theorem motifVertCard_graphMotif_mono_embed {V : Type*} (G : SimpleGraph V)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (M : GraphMotif G m₁) :
    motifVertCard (graphMotif_mono_embed G h M) = motifVertCard M :=
  Quotient.inductionOn M fun _ ↦ rfl

/-- `graphMotif_mono_embed` preserves `motifEdgeCard`. -/
@[simp]
theorem motifEdgeCard_graphMotif_mono_embed {V : Type*} (G : SimpleGraph V)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (M : GraphMotif G m₁) :
    motifEdgeCard (graphMotif_mono_embed G h M) = motifEdgeCard M :=
  Quotient.inductionOn M fun _ ↦ rfl

/-- `graphMotif_mono_embed` preserves `motifCoveringParityWalkCount`. -/
@[simp]
theorem motifCoveringParityWalkCount_graphMotif_mono_embed {V : Type*}
    (G : SimpleGraph V) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (M : GraphMotif G m₁) (d : ℕ) :
    motifCoveringParityWalkCount (graphMotif_mono_embed G h M) d =
      motifCoveringParityWalkCount M d :=
  Quotient.inductionOn M fun _ ↦ rfl

/-- `graphMotif_mono_embed` preserves `motifCoveringWalkCount`. -/
@[simp]
theorem motifCoveringWalkCount_graphMotif_mono_embed {V : Type*}
    (G : SimpleGraph V) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (M : GraphMotif G m₁) (d : ℕ) :
    motifCoveringWalkCount (graphMotif_mono_embed G h M) d =
      motifCoveringWalkCount M d :=
  Quotient.inductionOn M fun _ ↦ rfl

/-- `graphMotif_mono_embed` preserves `subgraphIsoCount`. -/
@[simp]
theorem subgraphIsoCount_graphMotif_mono_embed {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (M : GraphMotif G m₁) :
    subgraphIsoCount G (graphMotif_mono_embed G h M) = subgraphIsoCount G M :=
  Quotient.inductionOn M fun H₀ ↦ by
    classical
    rw [graphMotif_mono_embed_mk, subgraphIsoCount_def, subgraphIsoCount_def]
    symm
    refine Finset.card_bij (fun H _ ↦ ⟨H.1, H.2.trans h⟩) ?_ ?_ ?_
    · intro H hH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
      exact Quotient.sound
        ((motifSetoid_iff G m₂ _ _).mpr ((motifSetoid_iff G m₁ _ _).mp (Quotient.exact hH)))
    · intro H₁ _ H₂ _ heq
      exact Subtype.ext (congrArg
        (fun x : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m₂ } ↦ x.1) heq)
    · intro H hH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
      obtain ⟨e⟩ := (motifSetoid_iff G m₂ _ _).mp (Quotient.exact hH)
      have hle : Nat.card H.1.1.coe.edgeSet ≤ m₁ := by
        rw [Nat.card_congr e.mapEdgeSet]; exact H₀.2
      refine ⟨⟨H.1, hle⟩, ?_, Subtype.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Quotient.sound ((motifSetoid_iff G m₁ _ _).mpr ⟨e⟩)

/-- If `d < 2 * motifEdgeCard M`, then `motifCoveringParityWalkCount M d = 0`. -/
theorem motifCoveringParityWalkCount_eq_zero_of_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {m : ℕ} (M : GraphMotif G m) {d : ℕ} (h : d < 2 * motifEdgeCard M) :
    motifCoveringParityWalkCount M d = 0 := by
  exact Quotient.inductionOn M
    (fun H hlt ↦ by
      let _ : Fintype H.1.1.verts := Fintype.ofFinite _
      let _ : Fintype H.1.1.coe.edgeSet := Fintype.ofFinite _
      have hlt' : d < 2 * #H.1.1.coe.edgeFinset := by
        rw [motifEdgeCard_mk, Nat.card_eq_fintype_card, ← Set.toFinset_card] at hlt
        exact hlt
      exact coveringParityClosedWalkCount_eq_zero_of_lt H.1.1.coe hlt') h

/-- For any `1 ≤ d` and `d / 2 ≤ m`, `P_d(G)` expands as a sum over `GraphMotif G m`. -/
theorem parityClosedWalkCount_eq_sum_graphMotif_of_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {d m : ℕ} (hd : 1 ≤ d) (hm : d / 2 ≤ m) :
    parityClosedWalkCount G d =
      ∑ M : GraphMotif G m, motifCoveringParityWalkCount M d * subgraphIsoCount G M := by
  rw [parityClosedWalkCount_eq_sum_graphMotif G hd]
  let emb := graphMotif_mono_embed G hm
  have hsum : (∑ M : GraphMotif G (d / 2),
        motifCoveringParityWalkCount M d * subgraphIsoCount G M) =
      ∑ M ∈ Finset.univ.map emb,
        motifCoveringParityWalkCount M d * subgraphIsoCount G M := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    simp [emb]
  rw [hsum]
  refine Finset.sum_subset (Finset.subset_univ _) fun M _ hM ↦ ?_
  have hlt : d < 2 * motifEdgeCard M := by
    by_contra hge
    have hle : motifEdgeCard M ≤ d / 2 := by omega
    refine hM (Finset.mem_map.mpr ?_)
    refine Quotient.inductionOn M (fun H hH ↦ ?_) hle
    exact ⟨Quotient.mk (motifSetoid G (d / 2)) ⟨H.1, hH⟩, Finset.mem_univ _, rfl⟩
  rw [motifCoveringParityWalkCount_eq_zero_of_lt M hlt, zero_mul]

end Papers.arxiv_2302_10496
