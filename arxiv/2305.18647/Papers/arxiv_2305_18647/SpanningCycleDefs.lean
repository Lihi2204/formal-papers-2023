module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Bodwin, "An Alternate Proof of
   Near-Optimal Light Spanners", arXiv:2305.18647, https://arxiv.org/abs/2305.18647v6, DOI:
   https://doi.org/10.46298/theoretics.25.2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spanner.WeightedExt
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Unit-Weight Spanning Cycles and Cyclic Orientation Toolkit

This module formalizes unit-weight spanning cycles (`cycleSubgraph`, `IsUnitWeightSpanningCycle`,
minimum spanning tree weight `|V| - 1`, and self-lightness) and the forward/backward cyclic
step-walk toolkit (`IsForwardDart`, `IsBackwardDart`, `cycEquiv`, `cycFwdEquiv`, `cycFwdWalk`,
`cycBwdWalk`, `shortCycPath`, and uniqueness of short non-backtracking cycle subwalks) from
Section 3.2 of Greg Bodwin (`arXiv:2305.18647`). All results use standard Lean axioms.

## Source correspondence

Corresponds to `final-theoretics.tex`, Section 3.2
(`\label{sec:utmst}`, lines 461–468) and Sections 4–5 (lines 663–675, 998–1008, 1444–1467).
-/

public section

namespace Papers.arxiv_2305_18647

open SimpleGraph
open scoped BigOperators

private lemma val_finRotate {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  match n with
  | 0 => exact i.elim0
  | m + 1 =>
    rw [coe_finRotate]; by_cases h : i = Fin.last m
    · subst h; simp
    · simp [h, show i.val ≠ m from fun heq ↦ h (Fin.ext heq)]

private lemma val_finRotate_iterate {n : ℕ} (i : Fin n) (s : ℕ) :
    (((finRotate n)^[s]) i).val = (i.val + s) % n := by
  induction s generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ s ih =>
    rw [Function.iterate_succ_apply, ih, val_finRotate]; split_ifs with hlast
    · rw [zero_add, ← Nat.add_mod_right s n, show s + n = i.val + (s + 1) by omega]
    · rw [Nat.add_assoc, Nat.add_comm 1 s]

private lemma getVert_transfer_eq {V : Type*} {G H : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ H.edgeSet) (k : ℕ),
      (p.transfer H hp).getVert k = p.getVert k
  | _, _, .nil, _, _ | _, _, .cons _ _, _, 0 => rfl
  | _, _, .cons _ q, hp, k + 1 =>
    getVert_transfer_eq q (fun e he ↦ hp e (List.mem_cons_of_mem _ he)) k

/-! ### Part 1: Spanning-cycle subgraph `cycleSubgraph` -/

section CycleSubgraph
variable {V : Type*} {H : SimpleGraph V} {u v : V}

/-- The subgraph of `H` spanned by the undirected edges traversed by a walk `p`. -/
def cycleSubgraph (p : H.Walk u v) : SimpleGraph V := fromEdgeSet {e : Sym2 V | e ∈ p.edges}
theorem cycleSubgraph_def (p : H.Walk u v) :
    cycleSubgraph p = fromEdgeSet {e : Sym2 V | e ∈ p.edges} := by rfl
/-- Decidability of adjacency in `cycleSubgraph p` over a decidable vertex type. -/
instance instDecidableRelCycleSubgraphAdj [DecidableEq V] (p : H.Walk u v) :
    DecidableRel (cycleSubgraph p).Adj := by rw [cycleSubgraph_def]; infer_instance
@[simp] theorem cycleSubgraph_le (p : H.Walk u v) : cycleSubgraph p ≤ H := by
  rw [cycleSubgraph_def, fromEdgeSet_le]; exact fun _ he ↦ p.edges_subset_edgeSet he.1
@[simp, grind =] theorem adj_cycleSubgraph_iff (p : H.Walk u v) {x y : V} :
    (cycleSubgraph p).Adj x y ↔ s(x, y) ∈ p.edges := by
  rw [cycleSubgraph_def, fromEdgeSet_adj, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  exact fun hmem ↦ H.ne_of_adj (p.edges_subset_edgeSet hmem)
@[simp, grind =] theorem mem_edgeSet_cycleSubgraph_iff (p : H.Walk u v) {e : Sym2 V} :
    e ∈ (cycleSubgraph p).edgeSet ↔ e ∈ p.edges := by
  induction e using Sym2.ind with | _ x y => simp
@[grind =] theorem adj_sdiff_cycleSubgraph_iff (p : H.Walk u v) {x y : V} :
    (H \ cycleSubgraph p).Adj x y ↔ H.Adj x y ∧ s(x, y) ∉ p.edges := by simp
@[grind =] theorem mem_edgeSet_sdiff_cycleSubgraph_iff (p : H.Walk u v) {e : Sym2 V} :
    e ∈ (H \ cycleSubgraph p).edgeSet ↔ e ∈ H.edgeSet ∧ e ∉ p.edges := by simp
@[simp, grind =] theorem cycleSubgraph_copy {u' v' : V} (p : H.Walk u v) (hu : u = u')
    (hv : v = v') : cycleSubgraph (p.copy hu hv) = cycleSubgraph p := by ext x y; simp
@[simp, grind =] theorem cycleSubgraph_reverse (p : H.Walk u v) :
    cycleSubgraph p.reverse = cycleSubgraph p := by ext x y; simp
@[simp, grind =] theorem cycleSubgraph_transfer {H' : SimpleGraph V} (p : H.Walk u v)
    (hp : ∀ e ∈ p.edges, e ∈ H'.edgeSet) :
    cycleSubgraph (p.transfer H' hp) = cycleSubgraph p := by ext x y; simp
@[simp, grind =] theorem edgeFinset_cycleSubgraph [Fintype V] [DecidableEq V] (p : H.Walk u v) :
    (cycleSubgraph p).edgeFinset = p.edges.toFinset := by ext e; simp
@[grind =] theorem edgeFinset_sdiff_cycleSubgraph [Fintype V] [DecidableEq V] [Fintype H.edgeSet]
    (p : H.Walk u v) :
    (H \ cycleSubgraph p).edgeFinset = H.edgeFinset \ p.edges.toFinset := by ext e; simp
end CycleSubgraph

/-! ### Part 2: Unit-weight spanning cycles -/

section UnitWeightSpanningCycle
variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ}
  {u₀ : V} {c : H.Walk u₀ u₀}

/-- A closed walk `c` in `H` is a **unit-weight spanning cycle** with respect to `w` if `c` is a
Hamiltonian cycle, `w` is a positive symmetric edge weight on `H`, every edge of `c` has weight
`1`, and every edge of `H` has weight at least `1`. -/
def IsUnitWeightSpanningCycle (w : V → V → ℝ) {u₀ : V} (c : H.Walk u₀ u₀) : Prop :=
  c.IsHamiltonianCycle ∧ H.IsPosEdgeWeight w ∧
    (∀ e ∈ c.edges, sym2EdgeWeight w e = 1) ∧ (∀ ⦃x y : V⦄, H.Adj x y → 1 ≤ w x y)
theorem isUnitWeightSpanningCycle_def (w : V → V → ℝ) (c : H.Walk u₀ u₀) :
    IsUnitWeightSpanningCycle w c = (c.IsHamiltonianCycle ∧ H.IsPosEdgeWeight w ∧
      (∀ e ∈ c.edges, sym2EdgeWeight w e = 1) ∧ (∀ ⦃x y : V⦄, H.Adj x y → 1 ≤ w x y)) := by rfl
@[simp, grind =] theorem isUnitWeightSpanningCycle_iff : IsUnitWeightSpanningCycle w c ↔
    c.IsHamiltonianCycle ∧ H.IsPosEdgeWeight w ∧ (∀ e ∈ c.edges, sym2EdgeWeight w e = 1) ∧
      (∀ ⦃x y : V⦄, H.Adj x y → 1 ≤ w x y) := by exact Iff.rfl

private lemma isSpanningTree_toFinset_edges_tail (hc : c.IsHamiltonianCycle) :
    H.IsSpanningTree (c.tail.edges.toFinset : Set (Sym2 V)) := by
  let _ : Fintype V := hc.isHamiltonian_tail.fintype
  have hfg : fromEdgeSet (c.tail.edges.toFinset : Set (Sym2 V)) = cycleSubgraph c.tail := by
    ext x y; rw [fromEdgeSet_adj, adj_cycleSubgraph_iff, Finset.mem_coe, List.mem_toFinset,
      and_iff_left_iff_imp]; exact fun h ↦ H.ne_of_adj (c.tail.edges_subset_edgeSet h)
  refine ⟨fun _ he ↦ c.tail.edges_subset_edgeSet (List.mem_toFinset.mp he), ?_⟩
  rw [hfg, isTree_iff_connected_and_card]
  have htr : ∀ e ∈ c.tail.edges, e ∈ (cycleSubgraph c.tail).edgeSet := fun _ he ↦
    (mem_edgeSet_cycleSubgraph_iff c.tail).mpr he
  refine ⟨(hc.isHamiltonian_tail.transfer htr).connected, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    edgeFinset_cycleSubgraph c.tail,
    List.toFinset_card_of_nodup hc.isHamiltonian_tail.isPath.isTrail.edges_nodup,
    c.tail.length_edges, hc.isHamiltonian_tail.length_eq]
  have h3 := hc.three_le_length; rw [hc.length_eq] at h3; omega

namespace IsUnitWeightSpanningCycle
theorem isHamiltonianCycle (hc : IsUnitWeightSpanningCycle w c) : c.IsHamiltonianCycle := by
  exact hc.1
theorem isCycle (hc : IsUnitWeightSpanningCycle w c) : c.IsCycle := by exact hc.1.isCycle
theorem isPosEdgeWeight (hc : IsUnitWeightSpanningCycle w c) : H.IsPosEdgeWeight w := by
  exact hc.2.1
theorem connected (hc : IsUnitWeightSpanningCycle w c) : H.Connected :=
  hc.isHamiltonianCycle.connected
theorem sym2EdgeWeight_eq_one (hc : IsUnitWeightSpanningCycle w c) {e : Sym2 V}
    (he : e ∈ c.edges) : sym2EdgeWeight w e = 1 := by exact hc.2.2.1 e he
theorem one_le_weight (hc : IsUnitWeightSpanningCycle w c) {x y : V} (hadj : H.Adj x y) :
    1 ≤ w x y := by exact hc.2.2.2 hadj
theorem one_le_sym2EdgeWeight (hc : IsUnitWeightSpanningCycle w c) {e : Sym2 V}
    (he : e ∈ H.edgeSet) : 1 ≤ sym2EdgeWeight w e := by
  induction e using Sym2.ind with
  | _ x y => rw [hc.isPosEdgeWeight.sym2EdgeWeight_mk]; exact hc.one_le_weight he
theorem weight_eq_one_of_mem_edges (hc : IsUnitWeightSpanningCycle w c) {x y : V}
    (he : s(x, y) ∈ c.edges) : w x y = 1 := by
  rw [← hc.isPosEdgeWeight.sym2EdgeWeight_mk]; exact hc.sym2EdgeWeight_eq_one he
theorem transfer {H' : SimpleGraph V} (hc : IsUnitWeightSpanningCycle w c) (hH' : H' ≤ H)
    (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) :
    IsUnitWeightSpanningCycle w (c.transfer H' hcH') := by
  exact ⟨hc.isHamiltonianCycle.transfer hcH', hc.isPosEdgeWeight.anti hH',
    fun _ he ↦ hc.sym2EdgeWeight_eq_one (by simpa using he),
    fun _ _ hadj ↦ hc.one_le_weight (hH' hadj)⟩
theorem reverse (hc : IsUnitWeightSpanningCycle w c) : IsUnitWeightSpanningCycle w c.reverse := by
  exact ⟨hc.isHamiltonianCycle.reverse, hc.isPosEdgeWeight,
    fun _ he ↦ hc.sym2EdgeWeight_eq_one (by simpa using he), hc.2.2.2⟩
theorem rotate (hc : IsUnitWeightSpanningCycle w c) {v : V} (hv : v ∈ c.support) :
    IsUnitWeightSpanningCycle w (c.rotate v hv) := by
  exact ⟨hc.isHamiltonianCycle.rotate hv, hc.isPosEdgeWeight,
    fun _ he ↦ hc.sym2EdgeWeight_eq_one ((c.rotate_edges v hv).perm.subset he), hc.2.2.2⟩
theorem weight_eq_length_of_edges_subset (hc : IsUnitWeightSpanningCycle w c) {x y : V}
    {p : H.Walk x y} (hp : ∀ e ∈ p.edges, e ∈ c.edges) : p.weight w = p.length := by
  rw [← Walk.sum_map_edges_sym2EdgeWeight hc.isPosEdgeWeight.symm p]
  have hmap : p.edges.map (sym2EdgeWeight w) = List.replicate p.edges.length (1 : ℝ) :=
    List.eq_replicate_iff.mpr ⟨by simp, fun _ hr ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr; exact hc.sym2EdgeWeight_eq_one (hp e he)⟩
  rw [hmap, List.sum_replicate, p.length_edges, nsmul_eq_mul, mul_one]
theorem maxEdgeWeight_le_one_of_edges_subset (hc : IsUnitWeightSpanningCycle w c) {x y : V}
    {p : H.Walk x y} (hp : ∀ e ∈ p.edges, e ∈ c.edges) : Walk.maxEdgeWeight w p ≤ 1 := by
  by_cases hnil : p.Nil
  · cases hnil; simp
  · obtain ⟨e, he, heq⟩ := Walk.exists_mem_edges_eq_maxEdgeWeight hc.isPosEdgeWeight.symm
      (fun _ _ h ↦ hc.isPosEdgeWeight.nonneg h) hnil
    rw [← heq, hc.sym2EdgeWeight_eq_one (hp e he)]
theorem maxEdgeWeight_eq_one (hc : IsUnitWeightSpanningCycle w c) :
    Walk.maxEdgeWeight w c = 1 := by
  obtain ⟨e, he, heq⟩ := Walk.exists_mem_edges_eq_maxEdgeWeight hc.isPosEdgeWeight.symm
    (fun _ _ h ↦ hc.isPosEdgeWeight.nonneg h) hc.isCycle.not_nil
  rw [← heq, hc.sym2EdgeWeight_eq_one he]

section Fintype
variable [Fintype V]
theorem three_le_card (hc : IsUnitWeightSpanningCycle w c) : 3 ≤ Fintype.card V := by
  rw [← hc.isHamiltonianCycle.length_eq]; exact hc.isCycle.three_le_length
theorem card_pos (hc : IsUnitWeightSpanningCycle w c) : 0 < Fintype.card V :=
  Nat.zero_lt_of_lt hc.three_le_card
theorem weight_eq_card (hc : IsUnitWeightSpanningCycle w c) : c.weight w = Fintype.card V := by
  rw [hc.weight_eq_length_of_edges_subset (fun _ h ↦ h), hc.isHamiltonianCycle.length_eq]
theorem normalizedWeight_eq_card (hc : IsUnitWeightSpanningCycle w c) :
    Walk.normalizedWeight w c = Fintype.card V := by
  rw [Walk.normalizedWeight_def, hc.weight_eq_card, hc.maxEdgeWeight_eq_one, div_one]
theorem lt_card_of_lt_weightedGirth (hc : IsUnitWeightSpanningCycle w c) {t : ℝ}
    (ht : (t : EReal) < H.weightedGirth w) : t < (Fintype.card V : ℝ) := by
  have h := (H.coe_lt_weightedGirth_iff w t).mp ht u₀ c hc.isCycle
  rwa [hc.normalizedWeight_eq_card] at h
theorem totalEdgeWeight_cycleSubgraph (hc : IsUnitWeightSpanningCycle w c) :
    (cycleSubgraph c).sumEdgeWeights w = Fintype.card V := by
  rw [(cycleSubgraph c).sumEdgeWeights_eq_sum_edgeFinset, edgeFinset_cycleSubgraph c,
    Finset.sum_congr rfl fun e he ↦ hc.sym2EdgeWeight_eq_one (List.mem_toFinset.mp he)]
  simp [List.toFinset_card_of_nodup hc.isCycle.isTrail.edges_nodup,
    hc.isHamiltonianCycle.length_eq]
theorem totalEdgeWeight_sdiff_add (hc : IsUnitWeightSpanningCycle w c) :
    (H \ cycleSubgraph c).sumEdgeWeights w + Fintype.card V = H.sumEdgeWeights w := by
  rw [← hc.totalEdgeWeight_cycleSubgraph]
  exact SimpleGraph.sumEdgeWeights_sdiff_add (cycleSubgraph_le c) w
theorem mstWeight_eq (hc : IsUnitWeightSpanningCycle w c) :
    H.mstWeight w = (Fintype.card V : ℝ) - 1 := by
  have h3 := hc.three_le_card; refine le_antisymm ?_ ?_
  · have hT := isSpanningTree_toFinset_edges_tail hc.isHamiltonianCycle
    refine (hc.connected.mstWeight_le_of_isSpanningTree w hT).trans_eq ?_
    have h1 : ∀ e ∈ c.tail.edges.toFinset, sym2EdgeWeight w e = 1 := fun e he ↦
      hc.sym2EdgeWeight_eq_one (List.mem_of_mem_tail (by simpa using List.mem_toFinset.mp he))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      hT.card_eq, Nat.cast_sub (by omega), Nat.cast_one]
  · obtain ⟨T, hT, hsum⟩ := hc.connected.exists_isSpanningTree_sum_eq_mstWeight w
    rw [← hsum]
    simpa [hT.card_eq, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)] using
      (Finset.sum_le_sum fun e he ↦ hc.one_le_sym2EdgeWeight (hT.1 he))
theorem selfLightness_eq (hc : IsUnitWeightSpanningCycle w c) :
    H.selfLightness w = H.sumEdgeWeights w / ((Fintype.card V : ℝ) - 1) := by
  rw [H.selfLightness_def, hc.mstWeight_eq]
end Fintype
end IsUnitWeightSpanningCycle
end UnitWeightSpanningCycle

/-! ### Part 3: Forward/backward orientation and cyclic step-walk toolkit -/

section Orientation
variable {V : Type*} {H : SimpleGraph V} {u₀ : V}

/-- A dart `d : H.Dart` is oriented in the **forward** direction of `c` if `d ∈ c.darts`. -/
def IsForwardDart (c : H.Walk u₀ u₀) (d : H.Dart) : Prop := d ∈ c.darts
/-- A dart `d : H.Dart` is oriented in the **backward** direction of `c` if `d.symm ∈ c.darts`. -/
def IsBackwardDart (c : H.Walk u₀ u₀) (d : H.Dart) : Prop := d.symm ∈ c.darts

theorem isForwardDart_def (c : H.Walk u₀ u₀) (d : H.Dart) :
    IsForwardDart c d = (d ∈ c.darts) := by rfl
theorem isBackwardDart_def (c : H.Walk u₀ u₀) (d : H.Dart) :
    IsBackwardDart c d = (d.symm ∈ c.darts) := by rfl
theorem isForwardDart_iff_mem_darts {c : H.Walk u₀ u₀} {d : H.Dart} :
    IsForwardDart c d ↔ d ∈ c.darts := by exact Iff.rfl
theorem isBackwardDart_iff_symm_mem_darts {c : H.Walk u₀ u₀} {d : H.Dart} :
    IsBackwardDart c d ↔ d.symm ∈ c.darts := by exact Iff.rfl
@[simp, grind =] theorem isForwardDart_symm_iff {c : H.Walk u₀ u₀} {d : H.Dart} :
    IsForwardDart c d.symm ↔ IsBackwardDart c d := by exact Iff.rfl
@[simp, grind =] theorem isBackwardDart_symm_iff {c : H.Walk u₀ u₀} {d : H.Dart} :
    IsBackwardDart c d.symm ↔ IsForwardDart c d := by simp [IsBackwardDart, IsForwardDart]
@[simp] theorem mem_edges_of_isForwardDart {c : H.Walk u₀ u₀} {d : H.Dart}
    (hd : IsForwardDart c d) : d.edge ∈ c.edges := by exact List.mem_map_of_mem hd
@[simp] theorem mem_edges_of_isBackwardDart {c : H.Walk u₀ u₀} {d : H.Dart}
    (hd : IsBackwardDart c d) : d.edge ∈ c.edges := by
  rw [← d.edge_symm]; exact List.mem_map_of_mem hd
theorem isForwardDart_or_isBackwardDart_of_mem_edges (c : H.Walk u₀ u₀) {d : H.Dart}
    (hd : d.edge ∈ c.edges) : IsForwardDart c d ∨ IsBackwardDart c d := by
  obtain ⟨d', hd', heq⟩ := List.mem_map.mp hd
  rcases (dart_edge_eq_iff d' d).mp heq with rfl | rfl
  · exact Or.inl hd'
  · exact Or.inr hd'
@[simp, grind =] theorem isForwardDart_reverse_iff {c : H.Walk u₀ u₀} {d : H.Dart} :
    IsForwardDart c.reverse d ↔ IsBackwardDart c d := by
  rw [isForwardDart_def, isBackwardDart_def, Walk.darts_reverse, List.mem_reverse, List.mem_map]
  exact ⟨fun ⟨_, hd', heq⟩ ↦ by rwa [← heq, Dart.symm_symm], fun h ↦ ⟨d.symm, h, d.symm_symm⟩⟩
@[simp, grind =] theorem isBackwardDart_reverse_iff {c : H.Walk u₀ u₀} {d : H.Dart} :
    IsBackwardDart c.reverse d ↔ IsForwardDart c d := by
  rw [← isForwardDart_symm_iff, isForwardDart_reverse_iff, isBackwardDart_symm_iff]

private lemma not_mem_and_symm_mem_of_nodup_edges :
    ∀ {l : List H.Dart} {d : H.Dart}, (l.map Dart.edge).Nodup → d ∈ l → d.symm ∈ l → False
  | [], _, _, hd, _ => by simp at hd
  | _ :: l, d, hnodup, hd, hbs => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hd with rfl | hd' <;> rcases List.mem_cons.mp hbs with heq | hbs'
    · exact d.symm_ne heq
    · exact hnodup.1 (d.edge_symm ▸ List.mem_map_of_mem hbs')
    · exact hnodup.1 (heq ▸ d.edge_symm ▸ List.mem_map_of_mem hd')
    · exact not_mem_and_symm_mem_of_nodup_edges hnodup.2 hd' hbs'

theorem not_isForwardDart_and_isBackwardDart {c : H.Walk u₀ u₀} (hc : c.IsCycle) (d : H.Dart) :
    ¬ (IsForwardDart c d ∧ IsBackwardDart c d) := by
  exact fun ⟨hf, hb⟩ ↦ not_mem_and_symm_mem_of_nodup_edges hc.isTrail.edges_nodup hf hb
theorem isBackwardDart_iff_not_isForwardDart {c : H.Walk u₀ u₀} (hc : c.IsCycle) {d : H.Dart}
    (hd : d.edge ∈ c.edges) : IsBackwardDart c d ↔ ¬ IsForwardDart c d :=
  ⟨fun hb hf ↦ not_isForwardDart_and_isBackwardDart hc d ⟨hf, hb⟩,
    fun hnf ↦ (isForwardDart_or_isBackwardDart_of_mem_edges c hd).resolve_left hnf⟩
theorem isForwardDart_iff_not_isBackwardDart {c : H.Walk u₀ u₀} (hc : c.IsCycle) {d : H.Dart}
    (hd : d.edge ∈ c.edges) : IsForwardDart c d ↔ ¬ IsBackwardDart c d :=
  ⟨fun hf hb ↦ not_isForwardDart_and_isBackwardDart hc d ⟨hf, hb⟩,
    fun hnb ↦ (isForwardDart_or_isBackwardDart_of_mem_edges c hd).resolve_right hnb⟩
theorem isChain_darts_of_forall_isForwardDart {c : H.Walk u₀ u₀} (hc : c.IsCycle) {x y : V}
    {p : H.Walk x y} (hp : ∀ d ∈ p.darts, IsForwardDart c d) :
    p.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) := by
  refine List.isChain_iff_getElem.mpr fun i hi hsymm ↦ ?_
  have hd₂ := hp _ (List.getElem_mem hi); rw [hsymm, isForwardDart_symm_iff] at hd₂
  exact not_isForwardDart_and_isBackwardDart hc _
    ⟨hp _ (List.getElem_mem (n := i) (by omega)), hd₂⟩
theorem isChain_darts_of_forall_isBackwardDart {c : H.Walk u₀ u₀} (hc : c.IsCycle) {x y : V}
    {p : H.Walk x y} (hp : ∀ d ∈ p.darts, IsBackwardDart c d) :
    p.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) :=
  isChain_darts_of_forall_isForwardDart hc.reverse fun _ hd ↦
    isForwardDart_reverse_iff.mpr (hp _ hd)
end Orientation

section CyclicToolkit
variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {u₀ : V} {c : H.Walk u₀ u₀}

section Fintype
variable [Fintype V]

theorem three_le_card_of_isHamiltonianCycle (hc : c.IsHamiltonianCycle) : 3 ≤ Fintype.card V := by
  rw [← hc.length_eq]; exact hc.isCycle.three_le_length
theorem card_pos_of_isHamiltonianCycle (hc : c.IsHamiltonianCycle) : 0 < Fintype.card V :=
  Nat.zero_lt_of_lt (three_le_card_of_isHamiltonianCycle hc)

/-- Canonical cyclic bijection `Fin (Fintype.card V) ≃ V` sending `i` to `c.getVert i.val`. -/
def cycEquiv (hc : c.IsHamiltonianCycle) : Fin (Fintype.card V) ≃ V :=
  (finCongr hc.isHamiltonian_dropLast.length_support.symm).trans
    hc.isHamiltonian_dropLast.getVertEquiv
theorem cycEquiv_def (hc : c.IsHamiltonianCycle) :
    cycEquiv hc = (finCongr hc.isHamiltonian_dropLast.length_support.symm).trans
      hc.isHamiltonian_dropLast.getVertEquiv := by rfl
@[simp, grind =] theorem cycEquiv_apply (hc : c.IsHamiltonianCycle) (i : Fin (Fintype.card V)) :
    cycEquiv hc i = c.getVert i.val := by
  dsimp only [cycEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    Walk.IsHamiltonian.getVertEquiv_apply, Function.comp_apply]
  exact c.getVert_dropLast (by rw [hc.length_eq]; exact i.isLt)
theorem cycEquiv_zero (hc : c.IsHamiltonianCycle) :
    cycEquiv hc ⟨0, card_pos_of_isHamiltonianCycle hc⟩ = u₀ := by simp

/-- One-step forward permutation `V ≃ V` along `c`, with backward step `(cycFwdEquiv hc).symm`. -/
def cycFwdEquiv (hc : c.IsHamiltonianCycle) : V ≃ V :=
  (cycEquiv hc).symm.trans ((finRotate (Fintype.card V)).trans (cycEquiv hc))
theorem cycFwdEquiv_def (hc : c.IsHamiltonianCycle) :
    cycFwdEquiv hc =
      (cycEquiv hc).symm.trans ((finRotate (Fintype.card V)).trans (cycEquiv hc)) := by rfl
@[grind =] theorem cycFwdEquiv_cycEquiv (hc : c.IsHamiltonianCycle) (i : Fin (Fintype.card V)) :
    cycFwdEquiv hc (cycEquiv hc i) = cycEquiv hc (finRotate (Fintype.card V) i) := by
  dsimp only [cycFwdEquiv]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
@[grind =] theorem cycFwdEquiv_symm_cycEquiv (hc : c.IsHamiltonianCycle)
    (i : Fin (Fintype.card V)) :
    (cycFwdEquiv hc).symm (cycEquiv hc i) =
      cycEquiv hc ((finRotate (Fintype.card V)).symm i) := by
  dsimp only [cycFwdEquiv]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

private lemma cycFwdEquiv_cycEquiv_eq_getVert_succ (hc : c.IsHamiltonianCycle)
    (i : Fin (Fintype.card V)) :
    cycFwdEquiv hc (cycEquiv hc i) = c.getVert (i.val + 1) := by
  rw [cycFwdEquiv_cycEquiv, cycEquiv_apply, val_finRotate]; split_ifs with hlast
  · rw [show i.val + 1 = c.length by rw [hc.length_eq]; exact hlast, c.getVert_zero,
      c.getVert_length]
  · rfl

private lemma darts_getElem_eq_cycFwd (hc : c.IsHamiltonianCycle) (i : Fin (Fintype.card V)) :
    c.darts[i.val]'(by rw [c.length_darts, hc.length_eq]; exact i.isLt) =
      ⟨(cycEquiv hc i, cycFwdEquiv hc (cycEquiv hc i)), by
        have hadj := c.adj_getVert_succ (by rw [hc.length_eq]; exact i.isLt)
        rwa [← cycEquiv_apply, ← cycFwdEquiv_cycEquiv_eq_getVert_succ] at hadj⟩ := by
  rw [c.darts_getElem_eq_getVert]; ext
  · exact (cycEquiv_apply hc i).symm
  · exact (cycFwdEquiv_cycEquiv_eq_getVert_succ hc i).symm

theorem adj_cycFwd (hc : c.IsHamiltonianCycle) (x : V) : H.Adj x (cycFwdEquiv hc x) := by
  let i := (cycEquiv hc).symm x
  have h := c.adj_getVert_succ (i := i.val) (by rw [hc.length_eq]; exact i.isLt)
  rwa [← cycEquiv_apply, ← cycFwdEquiv_cycEquiv_eq_getVert_succ,
    (cycEquiv hc).apply_symm_apply x] at h
theorem isForwardDart_cycFwd (hc : c.IsHamiltonianCycle) (x : V) :
    IsForwardDart c ⟨(x, cycFwdEquiv hc x), adj_cycFwd hc x⟩ := by
  let i := (cycEquiv hc).symm x; have hx : cycEquiv hc i = x := (cycEquiv hc).apply_symm_apply x
  have hmem := List.getElem_mem (l := c.darts) (n := i.val)
    (by rw [c.length_darts, hc.length_eq]; exact i.isLt)
  rw [darts_getElem_eq_cycFwd hc i] at hmem
  rw [isForwardDart_def]; convert hmem using 2; ext <;> simp [hx]
theorem adj_cycBwd (hc : c.IsHamiltonianCycle) (x : V) : H.Adj x ((cycFwdEquiv hc).symm x) := by
  have h := (adj_cycFwd hc ((cycFwdEquiv hc).symm x)).symm
  rwa [(cycFwdEquiv hc).apply_symm_apply] at h

@[grind =] theorem isForwardDart_iff (hc : c.IsHamiltonianCycle) {d : H.Dart} :
    IsForwardDart c d ↔ d.snd = cycFwdEquiv hc d.fst := by
  refine ⟨fun hd ↦ ?_, fun hsnd ↦ ?_⟩
  · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hd
    let i : Fin (Fintype.card V) := ⟨k, by rw [c.length_darts, hc.length_eq] at hk; exact hk⟩
    have hdk : d = c.darts[i.val]'(by rw [c.length_darts, hc.length_eq]; exact i.isLt) :=
      hget.symm
    rw [darts_getElem_eq_cycFwd hc i] at hdk
    rw [congrArg (fun x : H.Dart ↦ x.snd) hdk, congrArg (fun x : H.Dart ↦ x.fst) hdk]
  · convert isForwardDart_cycFwd hc d.fst using 1; ext <;> simp [hsnd]
@[grind =] theorem isBackwardDart_iff (hc : c.IsHamiltonianCycle) {d : H.Dart} :
    IsBackwardDart c d ↔ d.snd = (cycFwdEquiv hc).symm d.fst := by
  rw [← isForwardDart_symm_iff, isForwardDart_iff hc]
  change d.fst = cycFwdEquiv hc d.snd ↔ d.snd = (cycFwdEquiv hc).symm d.fst
  rw [(cycFwdEquiv hc).eq_symm_apply, eq_comm]
theorem isBackwardDart_cycBwd (hc : c.IsHamiltonianCycle) (x : V) :
    IsBackwardDart c ⟨(x, (cycFwdEquiv hc).symm x), adj_cycBwd hc x⟩ :=
  (isBackwardDart_iff hc).mpr rfl

private lemma cycFwdEquiv_iterate_cycEquiv (hc : c.IsHamiltonianCycle)
    (i : Fin (Fintype.card V)) (s : ℕ) :
    ((cycFwdEquiv hc)^[s]) (cycEquiv hc i) =
      cycEquiv hc (((finRotate (Fintype.card V))^[s]) i) := by
  induction s generalizing i with
  | zero => rfl | succ _ ih => rw [Function.iterate_succ_apply, cycFwdEquiv_cycEquiv, ih]; rfl

@[simp, grind =] theorem cycBwd_iterate_cycFwd_iterate (hc : c.IsHamiltonianCycle) (s : ℕ)
    (x : V) : ((cycFwdEquiv hc).symm^[s]) (((cycFwdEquiv hc)^[s]) x) = x :=
  Function.LeftInverse.iterate (cycFwdEquiv hc).left_inv s x
@[simp, grind =] theorem cycFwd_iterate_cycBwd_iterate (hc : c.IsHamiltonianCycle) (s : ℕ)
    (x : V) : ((cycFwdEquiv hc)^[s]) (((cycFwdEquiv hc).symm^[s]) x) = x :=
  Function.LeftInverse.iterate (cycFwdEquiv hc).right_inv s x
@[simp, grind =] theorem cycFwdEquiv_iterate_card (hc : c.IsHamiltonianCycle) (x : V) :
    ((cycFwdEquiv hc)^[Fintype.card V]) x = x := by
  let i := (cycEquiv hc).symm x
  rw [← (cycEquiv hc).apply_symm_apply x, cycFwdEquiv_iterate_cycEquiv]
  congr 1; ext; rw [val_finRotate_iterate, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
@[simp, grind =] theorem cycBwdEquiv_iterate_card (hc : c.IsHamiltonianCycle) (x : V) :
    ((cycFwdEquiv hc).symm^[Fintype.card V]) x = x := by
  have h := congrArg ((cycFwdEquiv hc).symm^[Fintype.card V]) (cycFwdEquiv_iterate_card hc x)
  rw [cycBwd_iterate_cycFwd_iterate] at h; exact h.symm

theorem cycFwdEquiv_iterate_injOn (hc : c.IsHamiltonianCycle) (x : V) {s s' : ℕ}
    (hs : s < Fintype.card V) (hs' : s' < Fintype.card V)
    (heq : ((cycFwdEquiv hc)^[s]) x = ((cycFwdEquiv hc)^[s']) x) : s = s' := by
  let i := (cycEquiv hc).symm x; have hi := i.isLt
  rw [← (cycEquiv hc).apply_symm_apply x, cycFwdEquiv_iterate_cycEquiv,
    cycFwdEquiv_iterate_cycEquiv] at heq
  have hval := congrArg Fin.val ((cycEquiv hc).injective heq)
  rw [val_finRotate_iterate, val_finRotate_iterate] at hval
  have hmod : ∀ t < Fintype.card V, (i.val + t) % Fintype.card V =
      if i.val + t < Fintype.card V then i.val + t else i.val + t - Fintype.card V :=
    fun t ht ↦ by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · conv_lhs => rw [show i.val + t = (i.val + t - Fintype.card V) + Fintype.card V by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod s hs, hmod s' hs'] at hval; split_ifs at hval <;> omega
theorem cycBwdEquiv_iterate_injOn (hc : c.IsHamiltonianCycle) (x : V) {s s' : ℕ}
    (hs : s < Fintype.card V) (hs' : s' < Fintype.card V)
    (heq : ((cycFwdEquiv hc).symm^[s]) x = ((cycFwdEquiv hc).symm^[s']) x) : s = s' := by
  have h := congrArg ((cycFwdEquiv hc)^[s']) (congrArg ((cycFwdEquiv hc)^[s]) heq)
  rw [cycFwd_iterate_cycBwd_iterate, ← Function.iterate_add_apply, Nat.add_comm,
    Function.iterate_add_apply, cycFwd_iterate_cycBwd_iterate] at h
  exact cycFwdEquiv_iterate_injOn hc x hs hs' h.symm
@[simp, grind =] theorem cycEquiv_transfer {H' : SimpleGraph V} (hc : c.IsHamiltonianCycle)
    (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) : cycEquiv (hc.transfer hcH') = cycEquiv hc := by
  ext i; rw [cycEquiv_apply, cycEquiv_apply]; exact getVert_transfer_eq c hcH' i.val
@[simp, grind =] theorem cycFwdEquiv_transfer {H' : SimpleGraph V} (hc : c.IsHamiltonianCycle)
    (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) : cycFwdEquiv (hc.transfer hcH') = cycFwdEquiv hc := by
  rw [cycFwdEquiv_def, cycFwdEquiv_def, cycEquiv_transfer hc hcH']

/-- The canonical walk of `s` forward steps along `c` starting from `x`. -/
def cycFwdWalk (hc : c.IsHamiltonianCycle) :
    ∀ (x : V) (s : ℕ), H.Walk x (((cycFwdEquiv hc)^[s]) x)
  | _, 0 => .nil | x, s + 1 => .cons (adj_cycFwd hc x) (cycFwdWalk hc (cycFwdEquiv hc x) s)
/-- The canonical walk of `s` backward steps along `c` starting from `x`. -/
def cycBwdWalk (hc : c.IsHamiltonianCycle) :
    ∀ (x : V) (s : ℕ), H.Walk x (((cycFwdEquiv hc).symm^[s]) x)
  | _, 0 => .nil
  | x, s + 1 => .cons (adj_cycBwd hc x) (cycBwdWalk hc ((cycFwdEquiv hc).symm x) s)
@[simp, grind =] theorem cycFwdWalk_zero (hc : c.IsHamiltonianCycle) (x : V) :
    cycFwdWalk hc x 0 = .nil := by rfl
@[simp, grind =] theorem cycFwdWalk_succ (hc : c.IsHamiltonianCycle) (x : V) (s : ℕ) :
    cycFwdWalk hc x (s + 1) =
      .cons (adj_cycFwd hc x) (cycFwdWalk hc (cycFwdEquiv hc x) s) := by rfl
@[simp, grind =] theorem cycBwdWalk_zero (hc : c.IsHamiltonianCycle) (x : V) :
    cycBwdWalk hc x 0 = .nil := by rfl
@[simp, grind =] theorem cycBwdWalk_succ (hc : c.IsHamiltonianCycle) (x : V) (s : ℕ) :
    cycBwdWalk hc x (s + 1) =
      .cons (adj_cycBwd hc x) (cycBwdWalk hc ((cycFwdEquiv hc).symm x) s) := by rfl
@[simp, grind =] theorem length_cycFwdWalk (hc : c.IsHamiltonianCycle) (x : V) (s : ℕ) :
    (cycFwdWalk hc x s).length = s := by
  induction s generalizing x with | zero => rfl | succ _ ih => simp [ih]
@[simp, grind =] theorem length_cycBwdWalk (hc : c.IsHamiltonianCycle) (x : V) (s : ℕ) :
    (cycBwdWalk hc x s).length = s := by
  induction s generalizing x with | zero => rfl | succ _ ih => simp [ih]
theorem getVert_cycFwdWalk (hc : c.IsHamiltonianCycle) (x : V) {s k : ℕ} (hk : k ≤ s) :
    (cycFwdWalk hc x s).getVert k = ((cycFwdEquiv hc)^[k]) x := by
  induction s generalizing x k with
  | zero => simp [Nat.le_zero.mp hk]
  | succ _ ih => cases k with
    | zero => rfl | succ k => exact ih (cycFwdEquiv hc x) (Nat.le_of_succ_le_succ hk)
theorem getVert_cycBwdWalk (hc : c.IsHamiltonianCycle) (x : V) {s k : ℕ} (hk : k ≤ s) :
    (cycBwdWalk hc x s).getVert k = ((cycFwdEquiv hc).symm^[k]) x := by
  induction s generalizing x k with
  | zero => simp [Nat.le_zero.mp hk]
  | succ _ ih => cases k with
    | zero => rfl | succ k => exact ih ((cycFwdEquiv hc).symm x) (Nat.le_of_succ_le_succ hk)
theorem isForwardDart_of_mem_darts_cycFwdWalk (hc : c.IsHamiltonianCycle) (x : V) (s : ℕ)
    {d : H.Dart} (hd : d ∈ (cycFwdWalk hc x s).darts) : IsForwardDart c d := by
  induction s generalizing x with
  | zero => simp at hd
  | succ _ ih =>
    dsimp only [cycFwdWalk, Function.iterate_succ_apply] at hd
    exact (List.mem_cons.mp hd).elim (fun h ↦ h ▸ isForwardDart_cycFwd hc x)
      (ih (cycFwdEquiv hc x))
theorem isBackwardDart_of_mem_darts_cycBwdWalk (hc : c.IsHamiltonianCycle) (x : V) (s : ℕ)
    {d : H.Dart} (hd : d ∈ (cycBwdWalk hc x s).darts) : IsBackwardDart c d := by
  induction s generalizing x with
  | zero => simp at hd
  | succ _ ih =>
    dsimp only [cycBwdWalk, Function.iterate_succ_apply] at hd
    exact (List.mem_cons.mp hd).elim (fun h ↦ h ▸ isBackwardDart_cycBwd hc x)
      (ih ((cycFwdEquiv hc).symm x))
theorem edges_cycFwdWalk_subset (hc : c.IsHamiltonianCycle) (x : V) (s : ℕ) :
    (cycFwdWalk hc x s).edges ⊆ c.edges := fun _ he ↦ by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact mem_edges_of_isForwardDart (isForwardDart_of_mem_darts_cycFwdWalk hc x s hd)
theorem edges_cycBwdWalk_subset (hc : c.IsHamiltonianCycle) (x : V) (s : ℕ) :
    (cycBwdWalk hc x s).edges ⊆ c.edges := fun _ he ↦ by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact mem_edges_of_isBackwardDart (isBackwardDart_of_mem_darts_cycBwdWalk hc x s hd)
theorem isChain_darts_cycFwdWalk (hc : c.IsHamiltonianCycle) (x : V) (s : ℕ) :
    (cycFwdWalk hc x s).darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) :=
  isChain_darts_of_forall_isForwardDart hc.isCycle
    fun _ ↦ isForwardDart_of_mem_darts_cycFwdWalk hc x s
theorem isChain_darts_cycBwdWalk (hc : c.IsHamiltonianCycle) (x : V) (s : ℕ) :
    (cycBwdWalk hc x s).darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm) :=
  isChain_darts_of_forall_isBackwardDart hc.isCycle
    fun _ ↦ isBackwardDart_of_mem_darts_cycBwdWalk hc x s
theorem isPath_cycFwdWalk (hc : c.IsHamiltonianCycle) (x : V) {s : ℕ} (hs : s < Fintype.card V) :
    (cycFwdWalk hc x s).IsPath := by
  rw [← Walk.IsPath.getVert_injOn_iff]; intro k₁ hk₁ k₂ hk₂ heq
  rw [Set.mem_ofPred_eq, length_cycFwdWalk] at hk₁ hk₂
  rw [getVert_cycFwdWalk hc x hk₁, getVert_cycFwdWalk hc x hk₂] at heq
  exact cycFwdEquiv_iterate_injOn hc x (by omega) (by omega) heq
theorem isPath_cycBwdWalk (hc : c.IsHamiltonianCycle) (x : V) {s : ℕ} (hs : s < Fintype.card V) :
    (cycBwdWalk hc x s).IsPath := by
  rw [← Walk.IsPath.getVert_injOn_iff]; intro k₁ hk₁ k₂ hk₂ heq
  rw [Set.mem_ofPred_eq, length_cycBwdWalk] at hk₁ hk₂
  rw [getVert_cycBwdWalk hc x hk₁, getVert_cycBwdWalk hc x hk₂] at heq
  exact cycBwdEquiv_iterate_injOn hc x (by omega) (by omega) heq
theorem end_eq_cycFwdEquiv_iterate_of_forall_isForwardDart (hc : c.IsHamiltonianCycle)
    {x y : V} {p : H.Walk x y} (hp : ∀ d ∈ p.darts, IsForwardDart c d) :
    y = ((cycFwdEquiv hc)^[p.length]) x := by
  induction p with
  | nil => rfl | @cons x z _ _ _ ih =>
    obtain rfl : z = cycFwdEquiv hc x := (isForwardDart_iff hc).mp (hp _ List.mem_cons_self)
    exact ih fun d hd ↦ hp d (List.mem_cons_of_mem _ hd)
theorem eq_cycFwdWalk_of_forall_isForwardDart (hc : c.IsHamiltonianCycle) {x y : V}
    {p : H.Walk x y} (hp : ∀ d ∈ p.darts, IsForwardDart c d) :
    p = (cycFwdWalk hc x p.length).copy rfl
      (end_eq_cycFwdEquiv_iterate_of_forall_isForwardDart hc hp).symm := by
  induction p with
  | nil => rfl | @cons x z _ _ _ ih =>
    obtain rfl : z = cycFwdEquiv hc x := (isForwardDart_iff hc).mp (hp _ List.mem_cons_self)
    (conv_lhs => rw [ih fun d hd ↦ hp d (List.mem_cons_of_mem _ hd)]); simp
theorem eq_cycFwdWalk_copy_of_forall_isForwardDart (hc : c.IsHamiltonianCycle) {x y : V}
    {p : H.Walk x y} (hp : ∀ d ∈ p.darts, IsForwardDart c d) {s : ℕ} (hl : p.length = s)
    (hy : ((cycFwdEquiv hc)^[s]) x = y) : p = (cycFwdWalk hc x s).copy rfl hy := by
  subst hl; exact eq_cycFwdWalk_of_forall_isForwardDart hc hp
theorem end_eq_cycBwdEquiv_iterate_of_forall_isBackwardDart (hc : c.IsHamiltonianCycle)
    {x y : V} {p : H.Walk x y} (hp : ∀ d ∈ p.darts, IsBackwardDart c d) :
    y = ((cycFwdEquiv hc).symm^[p.length]) x := by
  induction p with
  | nil => rfl | @cons x z _ _ _ ih =>
    obtain rfl : z = (cycFwdEquiv hc).symm x := (isBackwardDart_iff hc).mp (hp _ (.head _))
    exact ih fun d hd ↦ hp d (List.mem_cons_of_mem _ hd)
theorem eq_cycBwdWalk_of_forall_isBackwardDart (hc : c.IsHamiltonianCycle) {x y : V}
    {p : H.Walk x y} (hp : ∀ d ∈ p.darts, IsBackwardDart c d) :
    p = (cycBwdWalk hc x p.length).copy rfl
      (end_eq_cycBwdEquiv_iterate_of_forall_isBackwardDart hc hp).symm := by
  induction p with
  | nil => rfl | @cons x z _ _ _ ih =>
    obtain rfl : z = (cycFwdEquiv hc).symm x := (isBackwardDart_iff hc).mp (hp _ (.head _))
    (conv_lhs => rw [ih fun d hd ↦ hp d (List.mem_cons_of_mem _ hd)]); simp
theorem eq_cycBwdWalk_copy_of_forall_isBackwardDart (hc : c.IsHamiltonianCycle) {x y : V}
    {p : H.Walk x y} (hp : ∀ d ∈ p.darts, IsBackwardDart c d) {s : ℕ} (hl : p.length = s)
    (hy : ((cycFwdEquiv hc).symm^[s]) x = y) : p = (cycBwdWalk hc x s).copy rfl hy := by
  subst hl; exact eq_cycBwdWalk_of_forall_isBackwardDart hc hp
theorem reverse_cycFwdWalk (hc : c.IsHamiltonianCycle) (x : V) (s : ℕ) :
    (cycFwdWalk hc x s).reverse = (cycBwdWalk hc (((cycFwdEquiv hc)^[s]) x) s).copy rfl
      (cycBwd_iterate_cycFwd_iterate hc s x) := by
  refine eq_cycBwdWalk_copy_of_forall_isBackwardDart hc (fun d hd ↦ ?_) (by simp) _
  obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (Walk.darts_reverse _ ▸ hd))
  exact isForwardDart_symm_iff.mp (isForwardDart_of_mem_darts_cycFwdWalk hc x s hd')
theorem reverse_cycBwdWalk (hc : c.IsHamiltonianCycle) (x : V) (s : ℕ) :
    (cycBwdWalk hc x s).reverse = (cycFwdWalk hc (((cycFwdEquiv hc).symm^[s]) x) s).copy rfl
      (cycFwd_iterate_cycBwd_iterate hc s x) := by
  refine eq_cycFwdWalk_copy_of_forall_isForwardDart hc (fun d hd ↦ ?_) (by simp) _
  obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (Walk.darts_reverse _ ▸ hd))
  exact isBackwardDart_symm_iff.mp (isBackwardDart_of_mem_darts_cycBwdWalk hc x s hd')
theorem cycFwdWalk_add (hc : c.IsHamiltonianCycle) (x : V) (s₁ s₂ : ℕ) :
    cycFwdWalk hc x (s₁ + s₂) = ((cycFwdWalk hc x s₁).append
      (cycFwdWalk hc (((cycFwdEquiv hc)^[s₁]) x) s₂)).copy rfl
      (by rw [Nat.add_comm, Function.iterate_add_apply]) := by
  refine (eq_cycFwdWalk_copy_of_forall_isForwardDart hc (fun d hd ↦ ?_) (by simp) rfl).symm
  rw [Walk.darts_copy, Walk.darts_append, List.mem_append] at hd
  exact hd.elim (isForwardDart_of_mem_darts_cycFwdWalk hc x s₁)
    (isForwardDart_of_mem_darts_cycFwdWalk hc _ s₂)
theorem cycBwdWalk_add (hc : c.IsHamiltonianCycle) (x : V) (s₁ s₂ : ℕ) :
    cycBwdWalk hc x (s₁ + s₂) = ((cycBwdWalk hc x s₁).append
      (cycBwdWalk hc (((cycFwdEquiv hc).symm^[s₁]) x) s₂)).copy rfl
      (by rw [Nat.add_comm, Function.iterate_add_apply]) := by
  refine (eq_cycBwdWalk_copy_of_forall_isBackwardDart hc (fun d hd ↦ ?_) (by simp) rfl).symm
  rw [Walk.darts_copy, Walk.darts_append, List.mem_append] at hd
  exact hd.elim (isBackwardDart_of_mem_darts_cycBwdWalk hc x s₁)
    (isBackwardDart_of_mem_darts_cycBwdWalk hc _ s₂)
theorem mapLe_cycFwdWalk_transfer {H' : SimpleGraph V} (hc : c.IsHamiltonianCycle) (hH' : H' ≤ H)
    (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) (x : V) (s : ℕ) :
    (cycFwdWalk (hc.transfer hcH') x s).mapLe hH' =
      (cycFwdWalk hc x s).copy rfl (by rw [cycFwdEquiv_transfer hc hcH']) := by
  refine eq_cycFwdWalk_copy_of_forall_isForwardDart hc (fun d hd ↦ ?_) (by simp [Walk.mapLe]) _
  rw [isForwardDart_iff hc]; obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (Walk.darts_map _ _ ▸ hd)
  have h' := (isForwardDart_iff (hc.transfer hcH')).mp
    (isForwardDart_of_mem_darts_cycFwdWalk (hc.transfer hcH') x s hd')
  rwa [cycFwdEquiv_transfer hc hcH'] at h'
theorem mapLe_cycBwdWalk_transfer {H' : SimpleGraph V} (hc : c.IsHamiltonianCycle) (hH' : H' ≤ H)
    (hcH' : ∀ e ∈ c.edges, e ∈ H'.edgeSet) (x : V) (s : ℕ) :
    (cycBwdWalk (hc.transfer hcH') x s).mapLe hH' =
      (cycBwdWalk hc x s).copy rfl (by rw [cycFwdEquiv_transfer hc hcH']) := by
  refine eq_cycBwdWalk_copy_of_forall_isBackwardDart hc (fun d hd ↦ ?_) (by simp [Walk.mapLe]) _
  rw [isBackwardDart_iff hc]; obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (Walk.darts_map _ _ ▸ hd)
  have h' := (isBackwardDart_iff (hc.transfer hcH')).mp
    (isBackwardDart_of_mem_darts_cycBwdWalk (hc.transfer hcH') x s hd')
  rwa [cycFwdEquiv_transfer hc hcH'] at h'
theorem cycFwd_dist_spec (hc : c.IsHamiltonianCycle) (u v : V) :
    let n := Fintype.card V
    let s := (((cycEquiv hc).symm v).val + n - ((cycEquiv hc).symm u).val) % n
    s < n ∧ ((cycFwdEquiv hc)^[s]) u = v := by
  intro n s; refine ⟨Nat.mod_lt _ (card_pos_of_isHamiltonianCycle hc), ?_⟩
  let iu := (cycEquiv hc).symm u; let iv := (cycEquiv hc).symm v; have hiv := iv.isLt
  rw [← (cycEquiv hc).apply_symm_apply u, ← (cycEquiv hc).apply_symm_apply v,
    cycFwdEquiv_iterate_cycEquiv]; congr 1; ext; rw [val_finRotate_iterate]; have hiu := iu.isLt
  have hmod : (iu.val + s) % n = (iu.val + (iv.val + n - iu.val)) % n := by
    dsimp only [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rwa [show iu.val + (iv.val + n - iu.val) = iv.val + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hiv] at hmod
theorem cycBwd_sub_spec (hc : c.IsHamiltonianCycle) (u v : V) {s : ℕ}
    (hs_le : s ≤ Fintype.card V) (hsu : ((cycFwdEquiv hc)^[s]) u = v) :
    ((cycFwdEquiv hc).symm^[Fintype.card V - s]) u = v := by
  have h1 : ((cycFwdEquiv hc)^[Fintype.card V - s]) v = u := by
    rw [← hsu, ← Function.iterate_add_apply,
      show Fintype.card V - s + s = Fintype.card V by omega, cycFwdEquiv_iterate_card]
  have h2 := congrArg ((cycFwdEquiv hc).symm^[Fintype.card V - s]) h1
  rw [cycBwd_iterate_cycFwd_iterate] at h2; exact h2.symm
/-- Shorter simple path between `u` and `v` along `c`, of length at most `|V| / 2`. -/
def shortCycPath (hc : c.IsHamiltonianCycle) (u v : V) : H.Walk u v :=
  let n := Fintype.card V
  let s := (((cycEquiv hc).symm v).val + n - ((cycEquiv hc).symm u).val) % n
  if 2 * s ≤ n then (cycFwdWalk hc u s).copy rfl (cycFwd_dist_spec hc u v).2
  else (cycBwdWalk hc u (n - s)).copy rfl
    (cycBwd_sub_spec hc u v (cycFwd_dist_spec hc u v).1.le (cycFwd_dist_spec hc u v).2)
theorem shortCycPath_def (hc : c.IsHamiltonianCycle) (u v : V) : shortCycPath hc u v =
    (let n := Fintype.card V
     let s := (((cycEquiv hc).symm v).val + n - ((cycEquiv hc).symm u).val) % n
     if 2 * s ≤ n then (cycFwdWalk hc u s).copy rfl (cycFwd_dist_spec hc u v).2
     else (cycBwdWalk hc u (n - s)).copy rfl (cycBwd_sub_spec hc u v
       (cycFwd_dist_spec hc u v).1.le (cycFwd_dist_spec hc u v).2)) := by rfl
theorem isPath_shortCycPath (hc : c.IsHamiltonianCycle) (u v : V) :
    (shortCycPath hc u v).IsPath := by
  dsimp only [shortCycPath]; have hs := (cycFwd_dist_spec hc u v).1; split_ifs with hle
  · exact (Walk.isPath_copy ..).mpr (isPath_cycFwdWalk hc u hs)
  · exact (Walk.isPath_copy ..).mpr (isPath_cycBwdWalk hc u (by omega))
theorem edges_shortCycPath_subset (hc : c.IsHamiltonianCycle) (u v : V) :
    ∀ e ∈ (shortCycPath hc u v).edges, e ∈ c.edges := by
  dsimp only [shortCycPath]; split_ifs <;> intro e he <;> rw [Walk.edges_copy] at he
  · exact edges_cycFwdWalk_subset hc u _ he
  · exact edges_cycBwdWalk_subset hc u _ he
theorem two_mul_length_shortCycPath_le_card (hc : c.IsHamiltonianCycle) (u v : V) :
    2 * (shortCycPath hc u v).length ≤ Fintype.card V := by
  dsimp only [shortCycPath]; have hs := (cycFwd_dist_spec hc u v).1
  split_ifs <;> simp only [Walk.length_copy, length_cycFwdWalk, length_cycBwdWalk] <;> omega
namespace IsUnitWeightSpanningCycle
/-- Canonical cyclic vertex bijection along a unit-weight spanning cycle. -/
abbrev cycEquiv {w : V → V → ℝ} (hc : IsUnitWeightSpanningCycle w c) :
    Fin (Fintype.card V) ≃ V := Papers.arxiv_2305_18647.cycEquiv hc.isHamiltonianCycle
/-- One-step forward permutation along a unit-weight spanning cycle. -/
abbrev cycFwdEquiv {w : V → V → ℝ} (hc : IsUnitWeightSpanningCycle w c) : V ≃ V :=
  Papers.arxiv_2305_18647.cycFwdEquiv hc.isHamiltonianCycle
/-- Canonical `s`-step forward walk along a unit-weight spanning cycle. -/
abbrev cycFwdWalk {w : V → V → ℝ} (hc : IsUnitWeightSpanningCycle w c) (x : V) (s : ℕ) :=
  Papers.arxiv_2305_18647.cycFwdWalk hc.isHamiltonianCycle x s
/-- Canonical `s`-step backward walk along a unit-weight spanning cycle. -/
abbrev cycBwdWalk {w : V → V → ℝ} (hc : IsUnitWeightSpanningCycle w c) (x : V) (s : ℕ) :=
  Papers.arxiv_2305_18647.cycBwdWalk hc.isHamiltonianCycle x s
/-- Shorter simple path between `u` and `v` along a unit-weight spanning cycle. -/
abbrev shortCycPath {w : V → V → ℝ} (hc : IsUnitWeightSpanningCycle w c) (u v : V) :
    H.Walk u v := Papers.arxiv_2305_18647.shortCycPath hc.isHamiltonianCycle u v
end IsUnitWeightSpanningCycle
end Fintype
theorem forall_isForwardDart_or_forall_isBackwardDart_of_isChain (hc : c.IsHamiltonianCycle)
    {x y : V} {p : H.Walk x y} (hchain : p.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm))
    (hedges : ∀ e ∈ p.edges, e ∈ c.edges) :
    (∀ d ∈ p.darts, IsForwardDart c d) ∨ (∀ d ∈ p.darts, IsBackwardDart c d) := by
  let _ : Fintype V := hc.isHamiltonian_tail.fintype
  induction p with
  | nil => exact Or.inl (by simp)
  | @cons x z y hxz q ih => cases q with
    | nil =>
      exact (isForwardDart_or_isBackwardDart_of_mem_edges c (hedges _ List.mem_cons_self)).imp
        (fun hf ↦ by simpa using hf) (fun hb ↦ by simpa using hb)
    | @cons z w y hzw r =>
      rw [Walk.darts_cons, Walk.darts_cons, List.isChain_cons_cons] at hchain
      let d₁ : H.Dart := ⟨(x, z), hxz⟩; let d₂ : H.Dart := ⟨(z, w), hzw⟩
      have hd₁_edge : d₁.edge ∈ c.edges := hedges _ List.mem_cons_self
      rcases ih hchain.2 (fun e he ↦ hedges e (List.mem_cons_of_mem _ he)) with hfwd | hbwd
      · have hd₁ : IsForwardDart c d₁ :=
          (isForwardDart_or_isBackwardDart_of_mem_edges c hd₁_edge).resolve_right fun hb ↦ by
            have hz : z = (cycFwdEquiv hc).symm x := (isBackwardDart_iff hc).mp hb
            have hw : w = cycFwdEquiv hc z :=
              (isForwardDart_iff hc).mp (hfwd d₂ List.mem_cons_self)
            rw [hz, (cycFwdEquiv hc).apply_symm_apply] at hw
            exact hchain.1 (by ext <;> simp [hw])
        exact Or.inl fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hd₁) (hfwd d)
      · have hd₁ : IsBackwardDart c d₁ :=
          (isForwardDart_or_isBackwardDart_of_mem_edges c hd₁_edge).resolve_left fun hf ↦ by
            have hz : z = cycFwdEquiv hc x := (isForwardDart_iff hc).mp hf
            have hw : w = (cycFwdEquiv hc).symm z :=
              (isBackwardDart_iff hc).mp (hbwd d₂ List.mem_cons_self)
            rw [hz, (cycFwdEquiv hc).symm_apply_apply] at hw
            exact hchain.1 (by ext <;> simp [hw])
        exact Or.inr fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hd₁) (hbwd d)
theorem eq_of_isChain_of_edges_subset_of_length_add_lt [Fintype V] (hc : c.IsHamiltonianCycle)
    {x y : V} {p q : H.Walk x y} (hp_chain : p.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm))
    (hq_chain : q.darts.IsChain (fun d₁ d₂ ↦ d₂ ≠ d₁.symm))
    (hp_edges : ∀ e ∈ p.edges, e ∈ c.edges) (hq_edges : ∀ e ∈ q.edges, e ∈ c.edges)
    (hlen : p.length + q.length < Fintype.card V) : p = q := by
  have hopp : ∀ {r s : H.Walk x y}, (∀ d ∈ r.darts, IsForwardDart c d) →
      (∀ d ∈ s.darts, IsBackwardDart c d) → r.length + s.length < Fintype.card V → r = s := by
    intro r s hrf hsb hls
    have hy₁ := end_eq_cycFwdEquiv_iterate_of_forall_isForwardDart hc hrf
    have hy₂ := end_eq_cycBwdEquiv_iterate_of_forall_isBackwardDart hc hsb
    have hsum : ((cycFwdEquiv hc)^[s.length + r.length]) x = ((cycFwdEquiv hc)^[0]) x := by
      have h := congrArg ((cycFwdEquiv hc)^[s.length]) (hy₁.symm.trans hy₂)
      rwa [← Function.iterate_add_apply, cycFwd_iterate_cycBwd_iterate] at h
    have hzero :=
      cycFwdEquiv_iterate_injOn hc x (by omega) (card_pos_of_isHamiltonianCycle hc) hsum
    cases r with
    | nil => cases s with | nil => rfl | cons _ _ => simp at hzero
    | cons _ _ => simp at hzero
  rcases forall_isForwardDart_or_forall_isBackwardDart_of_isChain hc hp_chain hp_edges with
      hpf | hpb <;>
    rcases forall_isForwardDart_or_forall_isBackwardDart_of_isChain hc hq_chain hq_edges with
      hqf | hqb
  · have hy₁ := end_eq_cycFwdEquiv_iterate_of_forall_isForwardDart hc hpf
    have hy₂ := end_eq_cycFwdEquiv_iterate_of_forall_isForwardDart hc hqf
    have hl := cycFwdEquiv_iterate_injOn hc x (by omega) (by omega) (hy₁.symm.trans hy₂)
    exact (eq_cycFwdWalk_of_forall_isForwardDart hc hpf).trans
      (eq_cycFwdWalk_copy_of_forall_isForwardDart hc hqf hl.symm hy₁.symm).symm
  · exact hopp hpf hqb hlen
  · exact (hopp hqf hpb (by omega)).symm
  · have hy₁ := end_eq_cycBwdEquiv_iterate_of_forall_isBackwardDart hc hpb
    have hy₂ := end_eq_cycBwdEquiv_iterate_of_forall_isBackwardDart hc hqb
    have hl := cycBwdEquiv_iterate_injOn hc x (by omega) (by omega) (hy₁.symm.trans hy₂)
    exact (eq_cycBwdWalk_of_forall_isBackwardDart hc hpb).trans
      (eq_cycBwdWalk_copy_of_forall_isBackwardDart hc hqb hl.symm hy₁.symm).symm
end CyclicToolkit
end Papers.arxiv_2305_18647
