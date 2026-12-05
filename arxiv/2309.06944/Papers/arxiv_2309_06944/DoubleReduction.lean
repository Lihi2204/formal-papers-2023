module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Kardoš, Edita Máčajová, Jean Paul
   Zerafa, "Three-Cuts are a Charm: Acyclicity in 3-Connected Cubic Graphs", arXiv:2309.06944,
   https://arxiv.org/abs/2309.06944, DOI: https://doi.org/10.1007/s00493-024-00126-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06944.KleeAlternative

/-!
# Double Edge-Reduction and Final Contradiction

This module formalizes the double edge-reduction (`doubleEdgeReduce`) and the concluding
contradiction of Section 3 of `arXiv:2309.06944` (*Three-cuts are a charm: acyclicity in
3-connected cubic graphs*):

1. **Double edge-reduction** (`doubleEdgeReduce`, `doubleEdgeReduce_def`, `doubleEdgeReduce_adj`,
   `doubleEdgeReduce_card`, `doubleEdgeReduce_ten_distinct_and_nonadj`, `doubleEdgeReduce_isCubic`,
   `doubleEdgeReduceExtendPM`, `doubleEdgeReduce_extend_pm`,
   `doubleEdgeReduce_hit_of_hasCircuitHitting`): deleting `{u, v, β, y}` and inserting
   `{αx, wz, γδ}`, establishing pairwise distinctness of all ten vertices, cubicity when
   `¬ G.Adj α x`, and perfect-matching extension hitting `C_v` and `𝒞 \ {C_v}`.
2. **Non-Klee property** (`doubleEdgeReduce_not_isKleeGraph`): the double reduction is never a
   Klee-graph (handling both `|V(G')| = 6` and `|V(G')| ≥ 8`).
3. **Cyclic 3-edge-connectivity** (`doubleEdgeReduce_isCyclicallyEdgeConnected_three_of_not_adj`):
   whenever `¬ G.Adj α x`, the double reduction is cyclically 3-edge-connected.
4. **Final contradiction** (`doubleEdgeReduce_adj_alpha_x`, `final_contradiction_of_adj_x_and_x'`,
   `doubleEdgeReduce_final_contradiction`): deducing `G.Adj α x`, `G.Adj α x'`, `x = x'`, and a
   perfect matching containing `e` hitting every circuit in `𝒞`.

## Main declarations
- `doubleEdgeReduce`, `doubleEdgeReduce_def`, `doubleEdgeReduce_adj`, `doubleEdgeReduce_card`
- `doubleEdgeReduce_ten_distinct_and_nonadj`, `doubleEdgeReduce_isCubic`
- `doubleEdgeReduceExtendPM`, `doubleEdgeReduce_extend_pm`,
  `doubleEdgeReduce_hit_of_hasCircuitHitting`
- `doubleEdgeReduce_not_isKleeGraph`
- `doubleEdgeReduce_isCyclicallyEdgeConnected_three_of_not_adj`
- `doubleEdgeReduce_adj_alpha_x`, `final_contradiction_of_adj_x_and_x'`,
  `doubleEdgeReduce_final_contradiction`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (lines 496–510): `doubleEdgeReduce`, `doubleEdgeReduce_ten_distinct_and_nonadj`,
  `doubleEdgeReduce_isCubic`, `doubleEdgeReduce_extend_pm`,
  `doubleEdgeReduce_hit_of_hasCircuitHitting`.
- Section 3 (lines 512–518): `doubleEdgeReduce_not_isKleeGraph`.
- Section 3 (lines 523–550): `doubleEdgeReduce_isCyclicallyEdgeConnected_three_of_not_adj`.
- Section 3 (lines 551–554): `doubleEdgeReduce_adj_alpha_x`,
  `final_contradiction_of_adj_x_and_x'`, `doubleEdgeReduce_final_contradiction`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Local Neighborhood, Cycle, and Distance Helpers -/

section LocalHelpers

variable {V : Type*}

private lemma three_ne_of_neighborSet {G : SimpleGraph V} (hG : IsCubic G) {u a b c : V}
    (hN : G.neighborSet u = {a, b, c}) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hnc := hG.ncard_neighborSet u; rw [hN] at hnc
  have h2 : ∀ x y : V, ({x, y} : Set V).ncard ≤ 2 := fun x y ↦
    (Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton])
  refine ⟨fun hab ↦ ?_, fun hac ↦ ?_, fun hbc ↦ ?_⟩
  · subst hab; have := h2 a c
    rw [show ({a, a, c} : Set V) = {a, c} by ext z; simp] at hnc; omega
  · subst hac; have := h2 a b
    rw [show ({a, b, a} : Set V) = {a, b} by ext z; simp [or_comm]] at hnc; omega
  · subst hbc; have := h2 a b
    rw [show ({a, b, b} : Set V) = {a, b} by ext z; simp] at hnc; omega

private lemma triple_swap_23 {α : Type*} (a b c : α) : ({a, b, c} : Set α) = {a, c, b} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact or_congr_right or_comm

private lemma triple_swap_12 {α : Type*} (a b c : α) : ({a, b, c} : Set α) = {b, a, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact or_left_comm

private lemma triple_rot {α : Type*} (a b c : α) : ({a, b, c} : Set α) = {c, a, b} := by
  rw [triple_swap_23, triple_swap_12]

private lemma exists_third_neighbor {G : SimpleGraph V} (hG : IsCubic G) {u a b : V}
    (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) :
    ∃ c : V, G.Adj u c ∧ a ≠ c ∧ b ≠ c ∧ G.neighborSet u = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hN⟩ := hG.exists_three_neighbors u
  have ha : a ∈ ({x, y, z} : Set V) := by rw [← hN]; exact hua
  have hb : b ∈ ({x, y, z} : Set V) := by rw [← hN]; exact hub
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact ⟨z, by rw [← mem_neighborSet, hN]; simp, hxz, hyz, hN⟩
  · exact ⟨y, by rw [← mem_neighborSet, hN]; simp, hxy, hyz.symm, hN.trans (triple_swap_23 _ _ _)⟩
  · exact ⟨z, by rw [← mem_neighborSet, hN]; simp, hyz, hxz, hN.trans (triple_swap_12 _ _ _)⟩
  · exact (hab rfl).elim
  · exact ⟨x, by rw [← mem_neighborSet, hN]; simp, hxy.symm, hxz.symm,
      hN.trans ((triple_rot _ _ _).trans (triple_rot _ _ _))⟩
  · exact ⟨y, by rw [← mem_neighborSet, hN]; simp, hyz.symm, hxy, hN.trans (triple_rot _ _ _)⟩
  · exact ⟨x, by rw [← mem_neighborSet, hN]; simp, hxz.symm, hxy.symm,
      hN.trans ((triple_rot _ _ _).trans (triple_swap_23 _ _ _))⟩
  · exact (hab rfl).elim

private lemma neighborSet_eq_triple_of_adj {G : SimpleGraph V} (hG : IsCubic G) {u a b c : V}
    (hua : G.Adj u a) (hub : G.Adj u b) (huc : G.Adj u c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : G.neighborSet u = {a, b, c} := by
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (hG.neighborSet_finite u)).symm
  · rintro t (rfl | rfl | rfl) <;> assumption
  · rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc, hG.ncard_neighborSet]

private lemma exists_fiveCycle_of_adj {G : SimpleGraph V} {a₁ a₂ a₃ a₄ a₅ : V}
    (h12 : G.Adj a₁ a₂) (h23 : G.Adj a₂ a₃) (h34 : G.Adj a₃ a₄)
    (h45 : G.Adj a₄ a₅) (h51 : G.Adj a₅ a₁) (hnd : [a₁, a₂, a₃, a₄, a₅].Nodup) :
    ∃ C : SimpleCycle G, C.length = 5 ∧ s(a₁, a₂) ∈ C.edges ∧ s(a₅, a₁) ∈ C.edges := by
  let w : G.Walk a₁ a₁ :=
    Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h45 (Walk.cons h51 Walk.nil))))
  have htail : w.support.tail.Nodup := by
    simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd ⊢
    exact ⟨⟨hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2, Ne.symm hnd.1.1⟩,
      ⟨hnd.2.2.1.1, hnd.2.2.1.2, Ne.symm hnd.1.2.1⟩,
      ⟨hnd.2.2.2, Ne.symm hnd.1.2.2.1⟩, Ne.symm hnd.1.2.2.2⟩
  have hw : w.IsCycle := isCycle_of_tail_nodup_three_le htail (by simp [w])
  exact ⟨SimpleCycle.ofWalk w hw, by simp [w],
    (SimpleCycle.mem_edges_ofWalk_iff w hw _).mpr (by simp [w]),
    (SimpleCycle.mem_edges_ofWalk_iff w hw _).mpr (by simp [w])⟩

private lemma fourCycle_contains_edge_mp {G : SimpleGraph V} {a b : V}
    (h : ∃ C : SimpleCycle G, C.length = 4 ∧ s(a, b) ∈ C.edges) :
    ∃ s t : V, a ≠ s ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b s ∧ G.Adj s t ∧ G.Adj t a := by
  obtain ⟨C, hC4, hab⟩ := h
  obtain ⟨c, hc, hab_adj, rest, hc_eq, hCc⟩ := walk_cycle_orient_first_edge hab
  have hlen : c.length = 4 := by
    have := SimpleCycle.length_ofWalk c hc; rw [hCc, hC4] at this; exact this.symm
  match rest with
  | .cons (v := s) hbs (.cons (v := t) hst (.cons hta .nil)) =>
    have hnd := hc.support_nodup; rw [hc_eq] at hnd
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
    exact ⟨s, t, Ne.symm hnd.2.1.2, hnd.1.2.1, hab_adj, hbs, hst, hta⟩
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil)
  | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp [hc_eq] at hlen

private lemma not_mem_and_not_adj_e_of_mem_cycleVerts {G : SimpleGraph V} {α α' : V}
    (he : G.Adj α α') {𝒞 : Set (SimpleCycle G)}
    (hnoLe2 : ∀ f (hf : f ∈ G.edgeSet),
      G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hf⟩ ≤ 2 → ∀ C ∈ 𝒞, f ∉ C.edges)
    {C : SimpleCycle G} (hC : C ∈ 𝒞) {p : V} (hp : p ∈ cycleVerts C) :
    p ≠ α ∧ p ≠ α' ∧ ¬ G.Adj α p ∧ ¬ G.Adj α' p := by
  obtain ⟨f, hfC, hpf⟩ := hp; have hfE := C.edges_subset_edgeSet hfC
  refine ⟨?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rintro rfl; exact hnoLe2 f hfE (lineGraph_edist_le_two_of_adj_shared he hfE he p p
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) hpf) C hC hfC
  · rintro rfl; exact hnoLe2 f hfE (lineGraph_edist_le_two_of_adj_shared he hfE he p p
      (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) hpf) C hC hfC
  · exact hnoLe2 f hfE (lineGraph_edist_le_two_of_adj_shared he hfE h α p
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) hpf) C hC hfC
  · exact hnoLe2 f hfE (lineGraph_edist_le_two_of_adj_shared he hfE h α' p
      (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) hpf) C hC hfC

private lemma edist_eq_two_uv [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {α α' u v : V}
    (he : G.Adj α α') (hα'_ne_u : α' ≠ u) (hαu : G.Adj α u) (huv : G.Adj u v) (hvα : v ≠ α) :
    G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨s(u, v), huv⟩ = 2 := by
  have hvα' : v ≠ α' := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 hαu huv (h ▸ he)
  have hdisj : ¬ ∃ p : V, p ∈ s(α, α') ∧ p ∈ s(u, v) := by
    rintro ⟨p, hp1, hp2⟩
    rcases Sym2.mem_iff.mp hp1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hp2 with h | h
    exacts [hαu.ne h, hvα h.symm, hα'_ne_u h, hvα' h.symm]
  have hne : (⟨s(α, α'), he⟩ : G.edgeSet) ≠ ⟨s(u, v), huv⟩ := fun h ↦ by
    have hval : s(α, α') = s(u, v) := congrArg Subtype.val h
    exact hdisj ⟨α, Sym2.mem_mk_left _ _, hval ▸ Sym2.mem_mk_left _ _⟩
  exact (lineGraph_edist_eq_two_iff _ _).mpr
    ⟨hne, hdisj, ⟨s(α, u), hαu⟩, ⟨α, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩,
      ⟨u, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩⟩

private lemma cycle_step_from_edge {G : SimpleGraph V} (hG : IsCubic G) {C : SimpleCycle G}
    {a b : V} (habC : s(a, b) ∈ C.edges) :
    ∃ c d : V, s(b, c) ∈ C.edges ∧ s(b, d) ∉ C.edges ∧ G.neighborSet b = {a, c, d} := by
  obtain ⟨p, q, r, _, _, _, hN⟩ := hG.exists_three_neighbors b
  have hba : a ∈ ({p, q, r} : Set V) := by rw [← hN]; exact (C.edges_subset_edgeSet habC).symm
  have hbC : b ∈ cycleVerts C := ⟨s(a, b), habC, Sym2.mem_mk_right _ _⟩
  have hstep : ∀ {x y : V}, G.neighborSet b = {a, x, y} →
      ∃ c d : V, s(b, c) ∈ C.edges ∧ s(b, d) ∉ C.edges ∧ G.neighborSet b = {a, c, d} := by
    intro x y hN'
    rcases incident_cycle_edges_two_of_cubic hG hN' hbC with ⟨_, hx, hy⟩ | ⟨_, hy, hx⟩ | ⟨_, _, ha⟩
    · exact ⟨x, y, hx, hy, hN'⟩
    · exact ⟨y, x, hy, hx, hN'.trans (triple_swap_23 _ _ _)⟩
    · exact (ha (Sym2.eq_swap ▸ habC)).elim
  rcases hba with rfl | rfl | rfl
  · exact hstep hN
  · exact hstep (hN.trans (triple_swap_12 _ _ _))
  · exact hstep (hN.trans (triple_rot _ _ _))

end LocalHelpers

/-! ### 2. Double Edge-Reduction: Definition, Distinctness, Cubicity, and Matching Extension -/

section DoubleReductionCore

variable {V : Type*}

/-- The double edge-reduction obtained from `G` by deleting `{u, v, β, y}` and inserting the three
new edges `αx`, `wz`, and `γδ` (with distinct endpoints). -/
def doubleEdgeReduce (G : SimpleGraph V) (u v β y α γ δ w x z : V) :
    SimpleGraph {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y} where
  Adj p q := G.Adj p.1 q.1 ∨ (p.1 ≠ q.1 ∧
    ((p.1 = α ∧ q.1 = x) ∨ (p.1 = x ∧ q.1 = α) ∨
     (p.1 = w ∧ q.1 = z) ∨ (p.1 = z ∧ q.1 = w) ∨
     (p.1 = γ ∧ q.1 = δ) ∨ (p.1 = δ ∧ q.1 = γ)))
  symm := ⟨fun p q h ↦ h.elim (fun hG ↦ Or.inl hG.symm) fun ⟨hne, h⟩ ↦ Or.inr ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2]⟩⟩
  loopless := ⟨fun p h ↦ h.elim (G.loopless.irrefl p.1) fun ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of adjacency in `doubleEdgeReduce`. -/
lemma doubleEdgeReduce_def (G : SimpleGraph V) (u v β y α γ δ w x z : V)
    (p q : {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}) :
    (doubleEdgeReduce G u v β y α γ δ w x z).Adj p q =
      (G.Adj p.1 q.1 ∨ (p.1 ≠ q.1 ∧
        ((p.1 = α ∧ q.1 = x) ∨ (p.1 = x ∧ q.1 = α) ∨
         (p.1 = w ∧ q.1 = z) ∨ (p.1 = z ∧ q.1 = w) ∨
         (p.1 = γ ∧ q.1 = δ) ∨ (p.1 = δ ∧ q.1 = γ)))) := by
  unfold doubleEdgeReduce; rfl

/-- Adjacency characterization for `doubleEdgeReduce`. -/
@[simp, grind =] lemma doubleEdgeReduce_adj (G : SimpleGraph V) (u v β y α γ δ w x z : V)
    (p q : {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}) :
    (doubleEdgeReduce G u v β y α γ δ w x z).Adj p q ↔
      G.Adj p.1 q.1 ∨ (p.1 ≠ q.1 ∧
        ((p.1 = α ∧ q.1 = x) ∨ (p.1 = x ∧ q.1 = α) ∨
         (p.1 = w ∧ q.1 = z) ∨ (p.1 = z ∧ q.1 = w) ∨
         (p.1 = γ ∧ q.1 = δ) ∨ (p.1 = δ ∧ q.1 = γ))) := by
  rw [doubleEdgeReduce_def]

/-- Deleting four pairwise distinct vertices drops the vertex cardinality by 4. -/
lemma doubleEdgeReduce_card [Fintype V] [DecidableEq V] {u v β y : V}
    (hnd : [u, v, β, y].Nodup) :
    Fintype.card {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y} + 4 = Fintype.card V := by
  let s : Finset V := {u, v, β, y}
  have hs : s.card = 4 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnd
    simp [s, hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2]
  have heqv : {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y} ≃ {p : V // p ∉ s} :=
    Equiv.subtypeEquivRight fun p ↦ by simp [s, not_or]
  have h1 := Fintype.card_subtype_compl (fun p : V ↦ p ∈ s)
  have h2 := Fintype.card_le_of_injective _ (Subtype.val_injective (p := (· ∈ s)))
  rw [Fintype.card_coe, hs] at h1 h2
  rw [Fintype.card_congr heqv]; omega

private lemma doubleEdgeReduce_adj_iff_of_eq {G : SimpleGraph V} {u v β y α γ δ w x z : V}
    (hnd6 : [α, x, w, z, γ, δ].Nodup) {a b : V}
    (hpair : (a = α ∧ b = x) ∨ (a = x ∧ b = α) ∨ (a = w ∧ b = z) ∨ (a = z ∧ b = w) ∨
      (a = γ ∧ b = δ) ∨ (a = δ ∧ b = γ))
    {p q : {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}} (hp : p.1 = a) :
    (doubleEdgeReduce G u v β y α γ δ w x z).Adj p q ↔ G.Adj p.1 q.1 ∨ q.1 = b := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnd6
  obtain ⟨⟨hαx, hαw, hαz, hαγ, hαδ⟩, ⟨hxw, hxz, hxγ, hxδ⟩, ⟨hwz, hwγ, hwδ⟩, ⟨hzγ, hzδ⟩, hγδ⟩ :=
    hnd6
  rw [doubleEdgeReduce_adj]
  refine ⟨fun h ↦ h.elim Or.inl fun ⟨_, h'⟩ ↦ Or.inr ?_, fun h ↦ h.elim Or.inl fun hq ↦ Or.inr ?_⟩
  · rw [hp] at h'
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact h2 | exact absurd h1 (by assumption) | exact absurd h1.symm (by assumption)
  · rw [hp, hq]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hαx, by simp⟩
    · exact ⟨hαx.symm, by simp⟩
    · exact ⟨hwz, by simp⟩
    · exact ⟨hwz.symm, by simp⟩
    · exact ⟨hγδ, by simp⟩
    · exact ⟨hγδ.symm, by simp⟩

/-- Under the double-reduction configuration on a finite cubic cyclically 5-edge-connected graph
with no circuit edge at distance at most 2 from `e = s(α, α')` and no 5-cycle containing an edge
at distance 2 from `e`, all ten vertices `u, v, β, y, α, γ, δ, w, x, z` are pairwise distinct,
`γδ` and `wz` are non-edges of `G`, and `α'` is distinct from all nine vertices other than `x`. -/
theorem doubleEdgeReduce_ten_distinct_and_nonadj [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {α α' u v β γ δ y z w x : V}
    (he : G.Adj α α') (hα'_ne_u : α' ≠ u) (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    {𝒞 : Set (SimpleCycle G)}
    (hnoLe2 : ∀ f (hf : f ∈ G.edgeSet),
      G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hf⟩ ≤ 2 → ∀ C ∈ 𝒞, f ∉ C.edges)
    (hno5d2 : ∀ C₅ : SimpleCycle G, C₅.length = 5 → s(u, v) ∈ C₅.edges → s(u, γ) ∈ C₅.edges →
      False)
    {C_v : SimpleCycle G} (hC_v : C_v ∈ 𝒞)
    (hδvC : s(δ, v) ∈ C_v.edges) (hvβC : s(v, β) ∈ C_v.edges)
    (hβyC : s(β, y) ∈ C_v.edges) (hyzC : s(y, z) ∈ C_v.edges)
    (hNβ : G.neighborSet β = {v, y, w}) (hNy : G.neighborSet y = {β, z, x}) :
    [u, v, β, y, α, γ, δ, w, x, z].Nodup ∧ ¬ G.Adj γ δ ∧ ¬ G.Adj w z ∧
      α' ∉ ([u, v, β, y, α, γ, δ, w, z] : List V) := by
  obtain ⟨⟨huv_ne, huα, huβ, huγ, huδ, hvα, hvβ, hvγ, hvδ, hαβ, hαγ, hαδ, hβγ, hβδ, hγδ⟩,
    ⟨hna_αβ, _, _, hna_βγ, hna_βδ, hna_γδ⟩⟩ :=
    hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have huα_adj : G.Adj u α := by rw [← mem_neighborSet, hNu]; simp
  have huγ_adj : G.Adj u γ := by rw [← mem_neighborSet, hNu]; simp
  have hvβ_adj : G.Adj v β := by rw [← mem_neighborSet, hNv]; simp
  have hvδ_adj : G.Adj v δ := by rw [← mem_neighborSet, hNv]; simp
  have hβy_adj : G.Adj β y := by rw [← mem_neighborSet, hNβ]; simp
  have hβw_adj : G.Adj β w := by rw [← mem_neighborSet, hNβ]; simp
  have hyz_adj : G.Adj y z := by rw [← mem_neighborSet, hNy]; simp
  have hyx_adj : G.Adj y x := by rw [← mem_neighborSet, hNy]; simp
  obtain ⟨hvy, hvw, hyw⟩ := three_ne_of_neighborSet hG hNβ
  obtain ⟨hβz, hβx, hzx⟩ := three_ne_of_neighborSet hG hNy
  have hnot_e := fun {p} hp ↦ not_mem_and_not_adj_e_of_mem_cycleVerts he hnoLe2 hC_v (p := p) hp
  obtain ⟨_, hvα', _, _⟩ := hnot_e ⟨s(v, β), hvβC, Sym2.mem_mk_left _ _⟩
  obtain ⟨_, hβα', _, hna_α'β⟩ := hnot_e ⟨s(v, β), hvβC, Sym2.mem_mk_right _ _⟩
  obtain ⟨_, hδα', _, _⟩ := hnot_e ⟨s(δ, v), hδvC, Sym2.mem_mk_left _ _⟩
  obtain ⟨hyα, hyα', hna_αy, _⟩ := hnot_e ⟨s(β, y), hβyC, Sym2.mem_mk_right _ _⟩
  obtain ⟨hzα, hzα', hna_αz, _⟩ := hnot_e ⟨s(y, z), hyzC, Sym2.mem_mk_right _ _⟩
  have huy : u ≠ y := fun h ↦ hna_αy (h ▸ huα_adj.symm)
  have hyγ : y ≠ γ := fun h ↦ hna_βγ (h ▸ hβy_adj)
  have hyδ : y ≠ δ := fun h ↦ hna_βδ (h ▸ hβy_adj)
  have hna_yγ : ¬ G.Adj y γ := fun h ↦ by
    have hnd5 : [u, v, β, y, γ].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
      exact ⟨⟨huv_ne, huβ, huy, huγ⟩, ⟨hvβ, hvy, hvγ⟩, ⟨hβy_adj.ne, hβγ⟩, hyγ⟩
    obtain ⟨C₅, hC₅, huv5, huγ5⟩ := exists_fiveCycle_of_adj huv hvβ_adj hβy_adj h huγ_adj.symm hnd5
    exact hno5d2 C₅ hC₅ huv5 (Sym2.eq_swap ▸ huγ5)
  have huz : u ≠ z := fun h ↦ hna_αz (h ▸ huα_adj.symm)
  have hvz : v ≠ z := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 hvβ_adj hβy_adj (h ▸ hyz_adj.symm)
  have hγz : γ ≠ z := fun h ↦ hna_yγ (h ▸ hyz_adj)
  have hδz : δ ≠ z := fun h ↦
    (hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hvβ_adj hβy_adj (h ▸ hyz_adj) hvδ_adj.symm).elim
      hvy hβδ
  have huw : u ≠ w := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 huv hvβ_adj (h ▸ hβw_adj.symm)
  have hαw : α ≠ w := fun h ↦ hna_αβ (h ▸ hβw_adj).symm
  have hγw : γ ≠ w := fun h ↦ hna_βγ (h ▸ hβw_adj)
  have hδw : δ ≠ w := fun h ↦ hna_βδ (h ▸ hβw_adj)
  have hwz : w ≠ z := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 hβy_adj hyz_adj (h ▸ hβw_adj)
  have hux : u ≠ x := fun h ↦ by
    have hm : y ∈ ({v, α, γ} : Set V) := by rw [← hNu]; exact h ▸ hyx_adj.symm
    rcases hm with h' | h' | h'; exacts [hvy h'.symm, hyα h', hyγ h']
  have hvx : v ≠ x := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 hvβ_adj hβy_adj (h ▸ hyx_adj.symm)
  have hαx : α ≠ x := fun h ↦ hna_αy (h ▸ hyx_adj.symm)
  have hγx : γ ≠ x := fun h ↦ hna_yγ (h ▸ hyx_adj)
  have hδx : δ ≠ x := fun h ↦
    (hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hvβ_adj hβy_adj (h ▸ hyx_adj) hvδ_adj.symm).elim
      hvy hβδ
  have hwx : w ≠ x := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 hβy_adj hyx_adj (h ▸ hβw_adj)
  have hna_wz : ¬ G.Adj w z := fun h ↦
    (hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hβy_adj hyz_adj h.symm hβw_adj.symm).elim hβz hyw
  have hα'γ : α' ≠ γ := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 huα_adj.symm huγ_adj (h ▸ he)
  have hα'w : α' ≠ w := fun h ↦ hna_α'β (h ▸ hβw_adj.symm)
  refine ⟨?_, hna_γδ, hna_wz, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
    exact ⟨⟨huv_ne, huβ, huy, huα, huγ, huδ, huw, hux, huz⟩,
      ⟨hvβ, hvy, hvα, hvγ, hvδ, hvw, hvx, hvz⟩,
      ⟨hβy_adj.ne, hαβ.symm, hβγ, hβδ, hβw_adj.ne, hβx, hβz⟩,
      ⟨hyα, hyγ, hyδ, hyw, hyx_adj.ne, hyz_adj.ne⟩,
      ⟨hαγ, hαδ, hαw, hαx, hzα.symm⟩,
      ⟨hγδ, hγw, hγx, hγz⟩, ⟨hδw, hδx, hδz⟩, ⟨hwx, hwz⟩, hzx.symm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq]
    exact ⟨hα'_ne_u, hvα'.symm, hβα'.symm, hyα'.symm, he.ne.symm, hα'γ, hδα'.symm, hα'w, hzα'.symm⟩

private lemma encard_three_replace_double {G : SimpleGraph V} (hG : IsCubic G) {P : V → Prop}
    {H : SimpleGraph {p : V // P p}} (p : {p : V // P p}) {del ins : V}
    (hdel : ¬ P del) (hins : P ins) (hdel_adj : G.Adj p.1 del) (hins_na : ¬ G.Adj p.1 ins)
    (hiff : ∀ q : {p : V // P p}, H.Adj p q ↔ G.Adj p.1 q.1 ∨ q.1 = ins)
    (hkeep : ∀ q : V, G.Adj p.1 q → q ≠ del → P q) : (H.neighborSet p).encard = 3 := by
  have hfin := hG.neighborSet_finite p.1; have hnc := hG.ncard_neighborSet p.1
  have h1 : (G.neighborSet p.1 \ {del}).ncard + 1 = 3 := by
    rw [← hnc]; exact Set.ncard_sdiff_singleton_add_one hdel_adj hfin
  have hnot : ins ∉ G.neighborSet p.1 \ {del} := fun h ↦ hins_na h.1
  have h2 : (insert ins (G.neighborSet p.1 \ {del})).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hnot (hfin.subset Set.sdiff_subset)]; omega
  have ht3 : (insert ins (G.neighborSet p.1 \ {del})).encard = 3 := by
    rw [← ((hfin.subset Set.sdiff_subset).insert ins).cast_ncard_eq, h2]; rfl
  have himg : Subtype.val '' H.neighborSet p = insert ins (G.neighborSet p.1 \ {del}) := by
    ext q; simp only [Set.mem_image, mem_neighborSet, hiff, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hrP, hg | hri, rfl⟩
      · exact Or.inr ⟨hg, fun hrd ↦ hdel (hrd ▸ hrP)⟩
      · exact Or.inl hri
    · rintro (hqi | ⟨hg, hne⟩)
      · exact ⟨ins, hins, Or.inr rfl, hqi.symm⟩
      · exact ⟨q, hkeep q hg hne, Or.inl hg, rfl⟩
  rw [← Subtype.val_injective.encard_image, himg]; exact ht3

/-- Whenever `α` and `x` are non-adjacent in `G`, the double reduction
`doubleEdgeReduce G u v β y α γ δ w x z` is cubic. -/
theorem doubleEdgeReduce_isCubic {G : SimpleGraph V} (hG : IsCubic G)
    {u v β y α γ δ w x z : V}
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    (hNβ : G.neighborSet β = {v, y, w}) (hNy : G.neighborSet y = {β, z, x})
    (hnd : [u, v, β, y, α, γ, δ, w, x, z].Nodup)
    (hna_αx : ¬ G.Adj α x) (hna_γδ : ¬ G.Adj γ δ) (hna_wz : ¬ G.Adj w z) :
    IsCubic (doubleEdgeReduce G u v β y α γ δ w x z) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnd
  obtain ⟨⟨_, _, _, huα, huγ, huδ, huw, hux, huz⟩,
    ⟨_, _, hvα, hvγ, hvδ, hvw, hvx, hvz⟩,
    ⟨_, hβα, hβγ, hβδ, hβw, hβx, hβz⟩,
    ⟨hyα, hyγ, hyδ, hyw, hyx, hyz⟩,
    ⟨hαγ, hαδ, hαw, hαx, hαz⟩,
    ⟨hγδ, hγw, hγx, hγz⟩, ⟨hδw, hδx, hδz⟩, ⟨hwx, hwz⟩, hxz⟩ := hnd
  have hnd6 : [α, x, w, z, γ, δ].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
    exact ⟨⟨hαx, hαw, hαz, hαγ, hαδ⟩, ⟨hwx.symm, hxz, hγx.symm, hδx.symm⟩,
      ⟨hwz, hγw.symm, hδw.symm⟩, ⟨hγz.symm, hδz.symm⟩, hγδ⟩
  have huα_adj : G.Adj u α := by rw [← mem_neighborSet, hNu]; simp
  have huγ_adj : G.Adj u γ := by rw [← mem_neighborSet, hNu]; simp
  have hvδ_adj : G.Adj v δ := by rw [← mem_neighborSet, hNv]; simp
  have hβw_adj : G.Adj β w := by rw [← mem_neighborSet, hNβ]; simp
  have hyz_adj : G.Adj y z := by rw [← mem_neighborSet, hNy]; simp
  have hyx_adj : G.Adj y x := by rw [← mem_neighborSet, hNy]; simp
  have hdel_of_adj : ∀ {p q : V}, p ≠ u → p ≠ v → p ≠ β → p ≠ y → G.Adj p q →
      (q = u → p = α ∨ p = γ) ∧ (q = v → p = δ) ∧ (q = β → p = w) ∧
      (q = y → p = z ∨ p = x) := fun {p q} hpu hpv hpβ hpy hpq ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hm : p ∈ ({v, α, γ} : Set V) := by rw [← hNu]; exact h ▸ hpq.symm
      rcases hm with h' | h' | h'; exacts [(hpv h').elim, Or.inl h', Or.inr h']
    · have hm : p ∈ ({u, β, δ} : Set V) := by rw [← hNv]; exact h ▸ hpq.symm
      rcases hm with h' | h' | h'; exacts [(hpu h').elim, (hpβ h').elim, h']
    · have hm : p ∈ ({v, y, w} : Set V) := by rw [← hNβ]; exact h ▸ hpq.symm
      rcases hm with h' | h' | h'; exacts [(hpv h').elim, (hpy h').elim, h']
    · have hm : p ∈ ({β, z, x} : Set V) := by rw [← hNy]; exact h ▸ hpq.symm
      rcases hm with h' | h' | h'; exacts [(hpβ h').elim, Or.inl h', Or.inr h']
  have hkeep_all : ∀ {a del : V},
      ((a = α ∧ del = u) ∨ (a = x ∧ del = y) ∨ (a = w ∧ del = β) ∨
       (a = z ∧ del = y) ∨ (a = γ ∧ del = u) ∨ (a = δ ∧ del = v)) →
      ∀ {p : {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}}, p.1 = a → ∀ q : V, G.Adj p.1 q →
        q ≠ del → q ≠ u ∧ q ≠ v ∧ q ≠ β ∧ q ≠ y := by
    rintro a del hcase p hp q hq hne
    obtain ⟨hu, hv, hβ, hy⟩ := hdel_of_adj p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hq
    rw [hp] at hu hv hβ hy
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, fun h ↦ hαδ (hv h), fun h ↦ hαw (hβ h), fun h ↦ (hy h).elim hαz hαx⟩
    · exact ⟨fun h ↦ (hu h).elim hαx.symm hγx.symm, fun h ↦ hδx (hv h).symm,
        fun h ↦ hwx (hβ h).symm, hne⟩
    · exact ⟨fun h ↦ (hu h).elim hαw.symm hγw.symm, fun h ↦ hδw (hv h).symm, hne,
        fun h ↦ (hy h).elim hwz hwx⟩
    · exact ⟨fun h ↦ (hu h).elim hαz.symm hγz.symm, fun h ↦ hδz (hv h).symm,
        fun h ↦ hwz (hβ h).symm, hne⟩
    · exact ⟨hne, fun h ↦ hγδ (hv h), fun h ↦ hγw (hβ h), fun h ↦ (hy h).elim hγz hγx⟩
    · exact ⟨fun h ↦ (hu h).elim hαδ.symm hγδ.symm, hne, fun h ↦ hδw (hβ h),
        fun h ↦ (hy h).elim hδz hδx⟩
  intro p
  by_cases hpα : p.1 = α
  · exact encard_three_replace_double hG p (del := u) (ins := x) (fun h ↦ h.1 rfl)
      ⟨hux.symm, hvx.symm, hβx.symm, hyx.symm⟩ (hpα ▸ huα_adj.symm) (hpα ▸ hna_αx)
      (fun _ ↦ doubleEdgeReduce_adj_iff_of_eq hnd6 (by simp) hpα) (hkeep_all (by simp) hpα)
  · by_cases hpx : p.1 = x
    · exact encard_three_replace_double hG p (del := y) (ins := α) (fun h ↦ h.2.2.2 rfl)
        ⟨huα.symm, hvα.symm, hβα.symm, hyα.symm⟩ (hpx ▸ hyx_adj.symm)
        (hpx ▸ fun h ↦ hna_αx h.symm)
        (fun _ ↦ doubleEdgeReduce_adj_iff_of_eq hnd6 (by simp) hpx) (hkeep_all (by simp) hpx)
    · by_cases hpw : p.1 = w
      · exact encard_three_replace_double hG p (del := β) (ins := z) (fun h ↦ h.2.2.1 rfl)
          ⟨huz.symm, hvz.symm, hβz.symm, hyz.symm⟩ (hpw ▸ hβw_adj.symm) (hpw ▸ hna_wz)
          (fun _ ↦ doubleEdgeReduce_adj_iff_of_eq hnd6 (by simp) hpw) (hkeep_all (by simp) hpw)
      · by_cases hpz : p.1 = z
        · exact encard_three_replace_double hG p (del := y) (ins := w) (fun h ↦ h.2.2.2 rfl)
            ⟨huw.symm, hvw.symm, hβw.symm, hyw.symm⟩ (hpz ▸ hyz_adj.symm)
            (hpz ▸ fun h ↦ hna_wz h.symm)
            (fun _ ↦ doubleEdgeReduce_adj_iff_of_eq hnd6 (by simp) hpz) (hkeep_all (by simp) hpz)
        · by_cases hpγ : p.1 = γ
          · exact encard_three_replace_double hG p (del := u) (ins := δ) (fun h ↦ h.1 rfl)
              ⟨huδ.symm, hvδ.symm, hβδ.symm, hyδ.symm⟩ (hpγ ▸ huγ_adj.symm) (hpγ ▸ hna_γδ)
              (fun _ ↦ doubleEdgeReduce_adj_iff_of_eq hnd6 (by simp) hpγ) (hkeep_all (by simp) hpγ)
          · by_cases hpδ : p.1 = δ
            · exact encard_three_replace_double hG p (del := v) (ins := γ) (fun h ↦ h.2.1 rfl)
                ⟨huγ.symm, hvγ.symm, hβγ.symm, hyγ.symm⟩ (hpδ ▸ hvδ_adj.symm)
                (hpδ ▸ fun h ↦ hna_γδ h.symm)
                (fun _ ↦ doubleEdgeReduce_adj_iff_of_eq hnd6 (by simp) hpδ)
                (hkeep_all (by simp) hpδ)
            · have himg : Subtype.val '' (doubleEdgeReduce G u v β y α γ δ w x z).neighborSet p =
                  G.neighborSet p.1 := by
                ext q; simp only [Set.mem_image, mem_neighborSet, doubleEdgeReduce_adj,
                  Subtype.exists]
                refine ⟨?_, fun hq ↦ ?_⟩
                · rintro ⟨r, _, hG1 | ⟨_, h'⟩, rfl⟩
                  · exact hG1
                  · rcases h' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                    exacts [(hpα h).elim, (hpx h).elim, (hpw h).elim, (hpz h).elim,
                      (hpγ h).elim, (hpδ h).elim]
                · obtain ⟨hu, hv, hβ, hy⟩ := hdel_of_adj p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hq
                  exact ⟨q, ⟨fun h ↦ (hu h).elim hpα hpγ, fun h ↦ hpδ (hv h),
                    fun h ↦ hpw (hβ h), fun h ↦ (hy h).elim hpz hpx⟩, Or.inl hq, rfl⟩
              rw [← Subtype.val_injective.encard_image, himg, hG p.1]

/-- Extend a perfect matching `M'` of `doubleEdgeReduce G u v β y α γ δ w x z` (containing
`s(α, α')` so avoiding `αx`) back to `G` by independently expanding `γδ` (into `uγ, vδ`, or else
adding `uv`) and `wz` (into `βw, yz`, or else adding `βy`). -/
noncomputable def doubleEdgeReduceExtendPM (u v β y γ δ w z : V)
    (hγ : γ ≠ u ∧ γ ≠ v ∧ γ ≠ β ∧ γ ≠ y) (hδ : δ ≠ u ∧ δ ≠ v ∧ δ ≠ β ∧ δ ≠ y)
    (hw : w ≠ u ∧ w ≠ v ∧ w ≠ β ∧ w ≠ y) (hz : z ≠ u ∧ z ≠ v ∧ z ≠ β ∧ z ≠ y)
    (M' : Set (Sym2 {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y})) : Set (Sym2 V) := by
  classical
  let R₁ : Set (Sym2 {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}) :=
    if s((⟨γ, hγ⟩ : {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}), ⟨δ, hδ⟩) ∈ M' then
      {s(⟨γ, hγ⟩, ⟨δ, hδ⟩)} else ∅
  let R₂ : Set (Sym2 {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}) :=
    if s((⟨w, hw⟩ : {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}), ⟨z, hz⟩) ∈ M' then
      {s(⟨w, hw⟩, ⟨z, hz⟩)} else ∅
  let A₁ : Set (Sym2 V) :=
    if s((⟨γ, hγ⟩ : {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}), ⟨δ, hδ⟩) ∈ M' then
      {s(u, γ), s(v, δ)} else {s(u, v)}
  let A₂ : Set (Sym2 V) :=
    if s((⟨w, hw⟩ : {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}), ⟨z, hz⟩) ∈ M' then
      {s(β, w), s(y, z)} else {s(β, y)}
  exact (Sym2.map Subtype.val '' (M' \ (R₁ ∪ R₂))) ∪ (A₁ ∪ A₂)

private lemma pair_surgery_gadget {G : SimpleGraph V} {P : V → Prop}
    {M' : Set (Sym2 {p : V // P p})} {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbd : G.Adj b d)
    (hnd : [a, b, c, d].Nodup) (ha : ¬ P a) (hb : ¬ P b) (hc : P c) (hd : P d) :
    let ecd : Sym2 {p : V // P p} := s(⟨c, hc⟩, ⟨d, hd⟩)
    let R : Set (Sym2 {p : V // P p}) := by classical exact if ecd ∈ M' then {ecd} else ∅
    let A : Set (Sym2 V) := by classical exact if ecd ∈ M' then {s(a, c), s(b, d)} else {s(a, b)}
    let B : Set V := by classical exact if ecd ∈ M' then {a, b, c, d} else {a, b}
    B ⊆ {a, b, c, d} ∧ a ∈ B ∧ b ∈ B ∧ R ⊆ M' ∧
    (∀ p : {p : V // P p}, p.1 ∈ B ↔ ∃ q, s(p, q) ∈ R) ∧
    A ⊆ G.edgeSet ∧ (∀ e ∈ A, ∀ t ∈ e, t ∈ B) ∧
    (∀ t ∈ B, ∃! q : V, s(t, q) ∈ A) ∧
    (s(a, b) ∈ A ∨ s(b, d) ∈ A) ∧ (∀ f, f ≠ ecd → f ∉ R) := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnd
  obtain ⟨⟨hab_ne, hac_ne, had_ne⟩, ⟨hbc_ne, hbd_ne⟩, hcd_ne⟩ := hnd
  have hne_pair : ∀ {x y z q : V}, x ≠ y → x ≠ z → s(x, q) ≠ s(y, z) := fun h1 h2 h ↦
    (Sym2.eq_iff.mp h).elim (fun h' ↦ h1 h'.1) (fun h' ↦ h2 h'.1)
  have hl : ∀ {x y q : V}, x ≠ y → s(x, q) = s(x, y) → q = y := fun hne h ↦
    (Sym2.eq_iff.mp h).elim And.right fun h' ↦ (hne h'.1).elim
  have hr : ∀ {x y q : V}, x ≠ y → s(y, q) = s(x, y) → q = x := fun hne h ↦
    (Sym2.eq_iff.mp h).elim (fun h' ↦ (hne h'.1.symm).elim) And.right
  by_cases hmem : s((⟨c, hc⟩ : {p : V // P p}), ⟨d, hd⟩) ∈ M'
  · dsimp only; simp only [hmem, ↓reduceIte]
    refine ⟨Set.Subset.rfl, by simp, by simp, Set.singleton_subset_iff.mpr hmem, fun p ↦ ?_,
      fun e he ↦ he.elim (· ▸ hac) (· ▸ hbd), fun e he t ht ↦ by
        rcases he with rfl | rfl <;> rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp,
      fun t ht ↦ ?_, Or.inr (Or.inr rfl), fun f hf h ↦ hf h⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · rcases h with h | h | h | h
        · exact (ha (h ▸ p.2)).elim
        · exact (hb (h ▸ p.2)).elim
        · exact ⟨⟨d, hd⟩, by rw [show p = ⟨c, hc⟩ from Subtype.ext h]⟩
        · exact ⟨⟨c, hc⟩, by rw [show p = ⟨d, hd⟩ from Subtype.ext h, Sym2.eq_swap]⟩
      · rcases Sym2.eq_iff.mp hq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h1)))
        · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h1)))
    · rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨c, Or.inl rfl, fun _ hq ↦
          hq.elim (hl hac_ne) fun h ↦ (hne_pair hab_ne had_ne h).elim⟩
      · exact ⟨d, Or.inr rfl, fun _ hq ↦
          hq.elim (fun h ↦ (hne_pair hab_ne.symm hbc_ne h).elim) (hl hbd_ne)⟩
      · exact ⟨a, Or.inl Sym2.eq_swap, fun _ hq ↦
          hq.elim (hr hac_ne) fun h ↦ (hne_pair hbc_ne.symm hcd_ne h).elim⟩
      · exact ⟨b, Or.inr Sym2.eq_swap, fun _ hq ↦
          hq.elim (fun h ↦ (hne_pair had_ne.symm hcd_ne.symm h).elim) (hr hbd_ne)⟩
  · dsimp only; simp only [hmem, ↓reduceIte]
    refine ⟨fun t ht ↦ by rcases ht with rfl | rfl <;> simp, by simp, by simp,
      Set.empty_subset _, fun p ↦ ?_, Set.singleton_subset_iff.mpr hab,
      fun e he t ht ↦ by
        rw [Set.mem_singleton_iff] at he; subst he
        rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp,
      fun t ht ↦ ?_, Or.inl rfl, fun _ _ h ↦ h⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        exists_false, iff_false, not_or]
      exact ⟨fun h ↦ ha (h ▸ p.2), fun h ↦ hb (h ▸ p.2)⟩
    · rcases ht with rfl | rfl
      · exact ⟨b, rfl, fun _ ↦ hl hab_ne⟩
      · exact ⟨a, Sym2.eq_swap, fun _ ↦ hr hab_ne⟩

/-- Extending a perfect matching `M'` of `doubleEdgeReduce G u v β y α γ δ w x z` containing
`s(α, α')` yields a perfect matching `M` of `G` containing `s(α, α')`, every edge of `M'` other
than `γδ` and `wz`, and at least one of `βy` or `yz`. -/
theorem doubleEdgeReduce_extend_pm {G : SimpleGraph V} {u v β y α γ δ w x z α' : V}
    (huv : G.Adj u v) (huγ : G.Adj u γ) (hvδ : G.Adj v δ)
    (hβy : G.Adj β y) (hβw : G.Adj β w) (hyz : G.Adj y z)
    (hnd : [u, v, β, y, α, γ, δ, w, x, z].Nodup)
    (hα' : α' ≠ u ∧ α' ≠ v ∧ α' ≠ β ∧ α' ≠ y) (hα'_ne_x : α' ≠ x)
    {M' : Set (Sym2 {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y})}
    (hM' : IsPerfectMatchingSet (doubleEdgeReduce G u v β y α γ δ w x z) M')
    (hα : α ≠ u ∧ α ≠ v ∧ α ≠ β ∧ α ≠ y) (hγ : γ ≠ u ∧ γ ≠ v ∧ γ ≠ β ∧ γ ≠ y)
    (hδ : δ ≠ u ∧ δ ≠ v ∧ δ ≠ β ∧ δ ≠ y) (hw : w ≠ u ∧ w ≠ v ∧ w ≠ β ∧ w ≠ y)
    (hz : z ≠ u ∧ z ≠ v ∧ z ≠ β ∧ z ≠ y)
    (heM' : s((⟨α, hα⟩ : {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}), ⟨α', hα'⟩) ∈ M') :
    let M := doubleEdgeReduceExtendPM u v β y γ δ w z hγ hδ hw hz M'
    IsPerfectMatchingSet G M ∧ s(α, α') ∈ M ∧
      (∀ f ∈ M', f ≠ s((⟨γ, hγ⟩ : {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}), ⟨δ, hδ⟩) →
        f ≠ s((⟨w, hw⟩ : {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}), ⟨z, hz⟩) →
        Sym2.map Subtype.val f ∈ M) ∧
      (s(β, y) ∈ M ∨ s(y, z) ∈ M) := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnd
  obtain ⟨⟨huv_ne, huβ, huy, huα, huγ_ne, huδ, huw, hux, huz⟩,
    ⟨hvβ, hvy, hvα, hvγ, hvδ_ne, hvw, hvx, hvz⟩,
    ⟨hβy_ne, hβα, hβγ, hβδ, hβw_ne, hβx, hβz⟩,
    ⟨hyα, hyγ, hyδ, hyw, hyx, hyz_ne⟩,
    ⟨hαγ, hαδ, hαw, _, hαz⟩,
    ⟨hγδ, hγw, _, hγz⟩, ⟨hδw, _, hδz⟩, ⟨_, hwz⟩, _⟩ := hnd
  let V' := {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}
  let αs : V' := ⟨α, hα⟩; let xs : V' := ⟨x, hux.symm, hvx.symm, hβx.symm, hyx.symm⟩
  let γs : V' := ⟨γ, hγ⟩; let δs : V' := ⟨δ, hδ⟩
  let ws : V' := ⟨w, hw⟩; let zs : V' := ⟨z, hz⟩; let α's : V' := ⟨α', hα'⟩
  have hnd1 : [u, v, γ, δ].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
    exact ⟨⟨huv_ne, huγ_ne, huδ⟩, ⟨hvγ, hvδ_ne⟩, hγδ⟩
  have hnd2 : [β, y, w, z].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
    exact ⟨⟨hβy_ne, hβw_ne, hβz⟩, ⟨hyw, hyz_ne⟩, hwz⟩
  obtain ⟨hB1_sub, huB1, hvB1, hR1M, hR1cov, hA1G, hA1dom, hA1pm, _, hR1not⟩ :=
    pair_surgery_gadget (M' := M') huv huγ hvδ hnd1 (fun h ↦ h.1 rfl) (fun h ↦ h.2.1 rfl) hγ hδ
  obtain ⟨hB2_sub, hβB2, hyB2, hR2M, hR2cov, hA2G, hA2dom, hA2pm, hA2hit, hR2not⟩ :=
    pair_surgery_gadget (M' := M') hβy hβw hyz hnd2
      (fun h ↦ h.2.2.1 rfl) (fun h ↦ h.2.2.2 rfl) hw hz
  have hdisjB : Disjoint ({u, v, γ, δ} : Set V) {β, y, w, z} := by
    rw [Set.disjoint_left]; rintro t (rfl | rfl | rfl | rfl) (h | h | h | h)
    exacts [huβ h, huy h, huw h, huz h, hvβ h, hvy h, hvw h, hvz h,
      hβγ h.symm, hyγ h.symm, hγw h, hγz h, hβδ h.symm, hyδ h.symm, hδw h, hδz h]
  have hαx_notM' : s(αs, xs) ∉ M' := fun h ↦
    hα'_ne_x (congrArg Subtype.val (hM'.eq_of_mem_left heM' h))
  have hM'_in_G : ∀ f ∈ M', f ≠ s(γs, δs) → f ≠ s(ws, zs) →
      Sym2.map Subtype.val f ∈ G.edgeSet := fun f hf hne1 hne2 ↦ by
    induction f using Sym2.inductionOn with
    | _ p q =>
      rcases (doubleEdgeReduce_adj ..).mp (hM'.mem_edgeSet hf) with hg | ⟨_, h⟩
      · exact hg
      · exfalso
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hαx_notM' ((show s(p, q) = s(αs, xs) from
            Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)) ▸ hf)
        · exact hαx_notM' ((show s(p, q) = s(αs, xs) from
            Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)) ▸ hf)
        · exact hne2 (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩))
        · exact hne2 (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
        · exact hne1 (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩))
        · exact hne1 (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
  let R₁ := if s(γs, δs) ∈ M' then ({s(γs, δs)} : Set _) else ∅
  let R₂ := if s(ws, zs) ∈ M' then ({s(ws, zs)} : Set _) else ∅
  let A₁ : Set (Sym2 V) := if s(γs, δs) ∈ M' then {s(u, γ), s(v, δ)} else {s(u, v)}
  let A₂ : Set (Sym2 V) := if s(ws, zs) ∈ M' then {s(β, w), s(y, z)} else {s(β, y)}
  let B₁ : Set V := if s(γs, δs) ∈ M' then {u, v, γ, δ} else {u, v}
  let B₂ : Set V := if s(ws, zs) ∈ M' then {β, y, w, z} else {β, y}
  have hPM : IsPerfectMatchingSet G ((Sym2.map Subtype.val '' (M' \ (R₁ ∪ R₂))) ∪ (A₁ ∪ A₂)) := by
    refine isPerfectMatchingSet_surgery hM' (B₁ ∪ B₂) (fun t ht ↦ ?_) (R₁ ∪ R₂)
      (Set.union_subset hR1M hR2M)
      (fun p ↦ (Set.mem_union ..).trans ((or_congr (hR1cov p) (hR2cov p)).trans exists_or.symm))
      (fun f ⟨hfM, hfnot⟩ ↦ hM'_in_G f hfM
        (fun h ↦ hfnot (Or.inl (by simp [R₁, h ▸ hfM, h])))
        (fun h ↦ hfnot (Or.inr (by simp [R₂, h ▸ hfM, h]))))
      (A₁ ∪ A₂) (Set.union_subset hA1G hA2G)
      (fun e he t ht ↦ he.elim (fun h ↦ Or.inl (hA1dom e h t ht))
        (fun h ↦ Or.inr (hA2dom e h t ht)))
      (fun t ht ↦ ?_)
    · by_cases h1 : t = u; · exact Or.inl (h1 ▸ huB1)
      by_cases h2 : t = v; · exact Or.inl (h2 ▸ hvB1)
      by_cases h3 : t = β; · exact Or.inr (h3 ▸ hβB2)
      by_cases h4 : t = y; · exact Or.inr (h4 ▸ hyB2)
      exact (ht ⟨h1, h2, h3, h4⟩).elim
    · rcases ht with ht1 | ht2
      · obtain ⟨q, hqA, hqu⟩ := hA1pm t ht1
        refine ⟨q, Or.inl hqA, fun q' hq' ↦ hq'.elim (hqu q') fun h2 ↦
          (Set.disjoint_left.mp hdisjB (hB1_sub ht1)
            (hB2_sub (hA2dom _ h2 t (Sym2.mem_mk_left _ _)))).elim⟩
      · obtain ⟨q, hqA, hqu⟩ := hA2pm t ht2
        refine ⟨q, Or.inr hqA, fun q' hq' ↦ hq'.elim (fun h1 ↦
          (Set.disjoint_left.mp hdisjB (hB1_sub (hA1dom _ h1 t (Sym2.mem_mk_left _ _)))
            (hB2_sub ht2)).elim) (hqu q')⟩
  have hkeep : ∀ f ∈ M', f ≠ s(γs, δs) → f ≠ s(ws, zs) →
      Sym2.map Subtype.val f ∈ doubleEdgeReduceExtendPM u v β y γ δ w z hγ hδ hw hz M' :=
    fun f hf h1 h2 ↦ Or.inl ⟨f, ⟨hf, fun h ↦ h.elim (hR1not f h1) (hR2not f h2)⟩, rfl⟩
  have he_ne1 : s(αs, α's) ≠ s(γs, δs) := fun h ↦
    (Sym2.eq_iff.mp h).elim (fun h' ↦ hαγ (congrArg Subtype.val h'.1))
      (fun h' ↦ hαδ (congrArg Subtype.val h'.1))
  have he_ne2 : s(αs, α's) ≠ s(ws, zs) := fun h ↦
    (Sym2.eq_iff.mp h).elim (fun h' ↦ hαw (congrArg Subtype.val h'.1))
      (fun h' ↦ hαz (congrArg Subtype.val h'.1))
  exact ⟨hPM, hkeep _ heM' he_ne1 he_ne2, hkeep,
    hA2hit.elim (fun h ↦ Or.inl (Or.inr (Or.inr h))) (fun h ↦ Or.inr (Or.inr (Or.inr h)))⟩

/-- If `doubleEdgeReduce G u v β y α γ δ w x z` satisfies `HasCircuitHitting`, then `G` admits a
perfect matching containing `e = s(α, α')` that hits every circuit in `𝒞`. -/
theorem doubleEdgeReduce_hit_of_hasCircuitHitting [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {α α' u v β γ δ y z w x : V}
    (he : G.Adj α α') (hα'_ne_u : α' ≠ u) (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    (hnoLe2 : ∀ f (hf : f ∈ G.edgeSet),
      G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hf⟩ ≤ 2 → ∀ C ∈ 𝒞, f ∉ C.edges)
    (hno5d2 : ∀ C₅ : SimpleCycle G, C₅.length = 5 → s(u, v) ∈ C₅.edges → s(u, γ) ∈ C₅.edges →
      False)
    {C_v : SimpleCycle G} (hC_v : C_v ∈ 𝒞)
    (hδvC : s(δ, v) ∈ C_v.edges) (hvβC : s(v, β) ∈ C_v.edges)
    (hβyC : s(β, y) ∈ C_v.edges) (hyzC : s(y, z) ∈ C_v.edges)
    (hNβ : G.neighborSet β = {v, y, w}) (hNy : G.neighborSet y = {β, z, x})
    (hnotαx : ¬ G.Adj α x)
    (hHit : HasCircuitHitting (doubleEdgeReduce G u v β y α γ δ w x z)) :
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(α, α') ∈ M ∧
      ∀ C ∈ 𝒞, ∃ g ∈ M, g ∈ C.edges := by
  classical
  obtain ⟨hnd, hna_γδ, hna_wz, hα'_not⟩ := doubleEdgeReduce_ten_distinct_and_nonadj hG h5 he
    hα'_ne_u huv hNu hNv hnoLe2 hno5d2 hC_v hδvC hvβC hβyC hyzC hNβ hNy
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnd'
  obtain ⟨⟨_, _, _, huα, huγ, huδ, huw, _, huz⟩, ⟨_, _, hvα, hvγ, hvδ, hvw, _, hvz⟩,
    ⟨_, hβα, hβγ, hβδ, hβw, _, hβz⟩, ⟨hyα, hyγ, hyδ, hyw, _, hyz⟩, _⟩ := hnd'
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hα'_not
  have hα : α ≠ u ∧ α ≠ v ∧ α ≠ β ∧ α ≠ y := ⟨huα.symm, hvα.symm, hβα.symm, hyα.symm⟩
  have hγ : γ ≠ u ∧ γ ≠ v ∧ γ ≠ β ∧ γ ≠ y := ⟨huγ.symm, hvγ.symm, hβγ.symm, hyγ.symm⟩
  have hδ : δ ≠ u ∧ δ ≠ v ∧ δ ≠ β ∧ δ ≠ y := ⟨huδ.symm, hvδ.symm, hβδ.symm, hyδ.symm⟩
  have hw : w ≠ u ∧ w ≠ v ∧ w ≠ β ∧ w ≠ y := ⟨huw.symm, hvw.symm, hβw.symm, hyw.symm⟩
  have hz : z ≠ u ∧ z ≠ v ∧ z ≠ β ∧ z ≠ y := ⟨huz.symm, hvz.symm, hβz.symm, hyz.symm⟩
  have hα' : α' ≠ u ∧ α' ≠ v ∧ α' ≠ β ∧ α' ≠ y :=
    ⟨hα'_not.1, hα'_not.2.1, hα'_not.2.2.1, hα'_not.2.2.2.1⟩
  have hα'_ne_x : α' ≠ x := fun h ↦ hnotαx (h ▸ he)
  have huα_adj : G.Adj u α := by rw [← mem_neighborSet, hNu]; simp
  have huγ_adj : G.Adj u γ := by rw [← mem_neighborSet, hNu]; simp
  have hvδ_adj : G.Adj v δ := by rw [← mem_neighborSet, hNv]; simp
  have hβy_adj : G.Adj β y := by rw [← mem_neighborSet, hNβ]; simp
  have hβw_adj : G.Adj β w := by rw [← mem_neighborSet, hNβ]; simp
  have hyz_adj : G.Adj y z := by rw [← mem_neighborSet, hNy]; simp
  have h𝒞_diff : IsDisjointCircuitCollection G (𝒞 \ {C_v}) := fun _ h₁ _ h₂ hne ↦
    h𝒞 h₁.1 h₂.1 hne
  have havoid : ∀ C ∈ 𝒞 \ {C_v}, ∀ p ∈ cycleVerts C, p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y :=
    fun C ⟨hC, hne⟩ p hp ↦ by
      have hdisj := h𝒞 hC hC_v hne
      refine ⟨fun h ↦ (not_mem_and_not_adj_e_of_mem_cycleVerts he hnoLe2 hC hp).2.2.1
          (h ▸ huα_adj.symm),
        fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hp) ⟨s(v, β), hvβC, Sym2.mem_mk_left _ _⟩,
        fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hp) ⟨s(v, β), hvβC, Sym2.mem_mk_right _ _⟩,
        fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hp) ⟨s(β, y), hβyC, Sym2.mem_mk_right _ _⟩⟩
  let H := doubleEdgeReduce G u v β y α γ δ w x z
  obtain ⟨liftC, h𝒞', hlift_e, _⟩ :=
    disjointCircuitCollection_lift_subtype (H := H) (fun _ _ h ↦ Or.inl h) h𝒞_diff havoid
  let e' : Sym2 {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y} := s(⟨α, hα⟩, ⟨α', hα'⟩)
  obtain ⟨M', hM', he'M', hhit'⟩ := hHit e' ((doubleEdgeReduce_adj ..).mpr (Or.inl he)) _ h𝒞'
  obtain ⟨hPM, heM, hkeep, hCv_hit⟩ := doubleEdgeReduce_extend_pm huv huγ_adj hvδ_adj hβy_adj
    hβw_adj hyz_adj hnd hα' hα'_ne_x hM' hα hγ hδ hw hz he'M'
  refine ⟨doubleEdgeReduceExtendPM u v β y γ δ w z hγ hδ hw hz M', hPM, heM, fun C hC ↦ ?_⟩
  by_cases hCv : C = C_v
  · subst C
    exact hCv_hit.elim (fun h ↦ ⟨s(β, y), h, hβyC⟩) (fun h ↦ ⟨s(y, z), h, hyzC⟩)
  · have hCdiff : C ∈ 𝒞 \ {C_v} := ⟨hC, hCv⟩
    obtain ⟨g, hgM', hgC'⟩ := hhit' (liftC C hCdiff) ⟨C, hCdiff, rfl⟩
    obtain ⟨f, hfC, hgf⟩ := (hlift_e C hCdiff g).mp hgC'
    have hg1 : g ≠ s(⟨γ, hγ⟩, ⟨δ, hδ⟩) := fun h ↦
      hna_γδ (show Sym2.map Subtype.val s(⟨γ, hγ⟩, ⟨δ, hδ⟩) ∈ G.edgeSet from
        (hgf.symm.trans (congrArg (Sym2.map Subtype.val) h)) ▸ C.edges_subset_edgeSet hfC)
    have hg2 : g ≠ s(⟨w, hw⟩, ⟨z, hz⟩) := fun h ↦
      hna_wz (show Sym2.map Subtype.val s(⟨w, hw⟩, ⟨z, hz⟩) ∈ G.edgeSet from
        (hgf.symm.trans (congrArg (Sym2.map Subtype.val) h)) ▸ C.edges_subset_edgeSet hfC)
    exact ⟨f, hgf ▸ hkeep g hgM' hg1 hg2, hfC⟩
end DoubleReductionCore
/-! ### 3. Non-Klee Property of the Double Reduction -/
section DoubleReductionNotKlee
variable {V : Type*}

/-- Under the double-reduction configuration with `¬ G.Adj α x`, the reduced graph
`doubleEdgeReduce G u v β y α γ δ w x z` is not a Klee-graph (covering both `|V(G')| = 6` and
`|V(G')| ≥ 8`). -/
theorem doubleEdgeReduce_not_isKleeGraph [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5) {α α' u v β γ δ y z w x : V}
    (he : G.Adj α α') (hα'_ne_u : α' ≠ u) (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    (hnoLe2 : ∀ f (hf : f ∈ G.edgeSet),
      G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hf⟩ ≤ 2 → ∀ C ∈ 𝒞, f ∉ C.edges)
    (htrav : ∀ a p q : V, a ∈ s(α, α') → G.Adj a p → G.Adj p q →
      p ∉ s(α, α') → q ∉ s(α, α') → ∃ C ∈ 𝒞, q ∈ cycleVerts C)
    (hno5d2 : ∀ C₅ : SimpleCycle G, C₅.length = 5 → s(u, v) ∈ C₅.edges → s(u, γ) ∈ C₅.edges →
      False)
    {C_v : SimpleCycle G} (hC_v : C_v ∈ 𝒞)
    (hδvC : s(δ, v) ∈ C_v.edges) (hvβC : s(v, β) ∈ C_v.edges)
    (hβyC : s(β, y) ∈ C_v.edges) (hyzC : s(y, z) ∈ C_v.edges)
    (hNβ : G.neighborSet β = {v, y, w}) (hNy : G.neighborSet y = {β, z, x})
    (hnotαx : ¬ G.Adj α x) :
    ¬ IsKleeGraph (doubleEdgeReduce G u v β y α γ δ w x z) := by
  classical
  intro hK
  let H := doubleEdgeReduce G u v β y α γ δ w x z
  let V' := {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}
  obtain ⟨hnd, hna_γδ, hna_wz, hα'_not⟩ := doubleEdgeReduce_ten_distinct_and_nonadj hG h5 he
    hα'_ne_u huv hNu hNv hnoLe2 hno5d2 hC_v hδvC hvβC hβyC hyzC hNβ hNy
  have hH_cub : IsCubic H :=
    doubleEdgeReduce_isCubic hG hNu hNv hNβ hNy hnd hnotαx hna_γδ hna_wz
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnd'
  obtain ⟨⟨huv_ne, huβ, huy, huα, huγ, huδ, huw, hux, huz⟩,
    ⟨hvβ, hvy, hvα, hvγ, hvδ, hvw, hvx, hvz⟩,
    ⟨hβy, hβα, hβγ, hβδ, hβw, hβx, hβz⟩,
    ⟨hyα, hyγ, hyδ, hyw, hyx, hyz⟩,
    ⟨hαγ, hαδ, hαw, hαx, hαz⟩,
    ⟨hγδ, hγw, hγx, hγz⟩, ⟨hδw, hδx, hδz⟩, ⟨hwx, hwz⟩, hxz⟩ := hnd'
  have hnd4 : [u, v, β, y].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
    exact ⟨⟨huv_ne, huβ, huy⟩, ⟨hvβ, hvy⟩, hβy⟩
  have hnd6 : [α, x, w, z, γ, δ].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
    exact ⟨⟨hαx, hαw, hαz, hαγ, hαδ⟩, ⟨hwx.symm, hxz, hγx.symm, hδx.symm⟩,
      ⟨hwz, hγw.symm, hδw.symm⟩, ⟨hγz.symm, hδz.symm⟩, hγδ⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hα'_not
  obtain ⟨hα'u, hα'v, hα'β, hα'y, hα'α, hα'γ, hα'δ, hα'w, hα'z⟩ := hα'_not
  have hα'x : α' ≠ x := fun h ↦ hnotαx (h ▸ he)
  have huα_adj : G.Adj u α := by rw [← mem_neighborSet, hNu]; simp
  have huγ_adj : G.Adj u γ := by rw [← mem_neighborSet, hNu]; simp
  have hvβ_adj : G.Adj v β := by rw [← mem_neighborSet, hNv]; simp
  have hvδ_adj : G.Adj v δ := by rw [← mem_neighborSet, hNv]; simp
  have hβy_adj : G.Adj β y := by rw [← mem_neighborSet, hNβ]; simp
  have hβw_adj : G.Adj β w := by rw [← mem_neighborSet, hNβ]; simp
  have hyz_adj : G.Adj y z := by rw [← mem_neighborSet, hNy]; simp
  have hyx_adj : G.Adj y x := by rw [← mem_neighborSet, hNy]; simp
  let αs : V' := ⟨α, huα.symm, hvα.symm, hβα.symm, hyα.symm⟩
  let xs : V' := ⟨x, hux.symm, hvx.symm, hβx.symm, hyx.symm⟩
  let ws : V' := ⟨w, huw.symm, hvw.symm, hβw.symm, hyw.symm⟩
  let zs : V' := ⟨z, huz.symm, hvz.symm, hβz.symm, hyz.symm⟩
  let α's : V' := ⟨α', hα'u, hα'v, hα'β, hα'y⟩
  have hnot_e := fun {p} hp ↦ not_mem_and_not_adj_e_of_mem_cycleVerts he hnoLe2 hC_v (p := p) hp
  obtain ⟨_, _, hna_αδ, hna_α'δ⟩ := hnot_e ⟨s(δ, v), hδvC, Sym2.mem_mk_left _ _⟩
  obtain ⟨_, _, hna_αz, hna_α'z⟩ := hnot_e ⟨s(y, z), hyzC, Sym2.mem_mk_right _ _⟩
  have hG_of_not6 : ∀ {p q : V'}, p.1 ≠ α → p.1 ≠ x → p.1 ≠ w → p.1 ≠ z → p.1 ≠ γ → p.1 ≠ δ →
      H.Adj p q → G.Adj p.1 q.1 := fun {p q} h1 h2 h3 h4 h5' h6 h ↦ by
    rcases (doubleEdgeReduce_adj ..).mp h with hg | ⟨_, h'⟩
    · exact hg
    · rcases h' with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      exacts [(h1 h').elim, (h2 h').elim, (h3 h').elim, (h4 h').elim, (h5' h').elim, (h6 h').elim]
  have htri_char : ∀ {T : SimpleCycle H}, T.length = 3 →
      (∃ t : V', G.Adj α t.1 ∧ G.Adj x t.1 ∧ cycleVerts T = {t, αs, xs}) ∨
      (∃ t : V', G.Adj w t.1 ∧ G.Adj z t.1 ∧ cycleVerts T = {t, ws, zs}) := by
    intro T hT3
    obtain ⟨p, q, r, hpq, hqr, hrp, _, hTv⟩ := cycle_exists_three_vertices_of_length_three hT3
    have hstep : ∀ (a b c : V'), H.Adj a b → H.Adj b c → H.Adj c a → cycleVerts T = {a, b, c} →
        ((a.1 = α ∧ b.1 = x) ∨ (a.1 = x ∧ b.1 = α) ∨ (a.1 = w ∧ b.1 = z) ∨
         (a.1 = z ∧ b.1 = w) ∨ (a.1 = γ ∧ b.1 = δ) ∨ (a.1 = δ ∧ b.1 = γ)) →
        (∃ t : V', G.Adj α t.1 ∧ G.Adj x t.1 ∧ cycleVerts T = {t, αs, xs}) ∨
        (∃ t : V', G.Adj w t.1 ∧ G.Adj z t.1 ∧ cycleVerts T = {t, ws, zs}) := by
      intro a b c hab hbc hca hTv' hnew
      have hca_ne : c.1 ≠ a.1 := fun h ↦ hca.ne (Subtype.ext h)
      have hcb_ne : c.1 ≠ b.1 := fun h ↦ hbc.ne (Subtype.ext h.symm)
      have hno_γδ : G.Adj γ c.1 → G.Adj δ c.1 → False := fun h1 h2 ↦ by
        have hnd5 : [u, v, δ, c.1, γ].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
          exact ⟨⟨huv_ne, huδ, c.2.1.symm, huγ⟩, ⟨hvδ, c.2.2.1.symm, hvγ⟩,
            ⟨h2.ne, hγδ.symm⟩, h1.ne.symm⟩
        obtain ⟨C₅, hC₅, huv5, huγ5⟩ :=
          exists_fiveCycle_of_adj huv hvδ_adj h2 h1.symm huγ_adj.symm hnd5
        exact hno5d2 C₅ hC₅ huv5 (Sym2.eq_swap ▸ huγ5)
      have hboth : ∀ {s₁ s₂ : V}, a.1 = s₁ → b.1 = s₂ →
          ((s₁ = α ∧ s₂ = x) ∨ (s₁ = x ∧ s₂ = α) ∨ (s₁ = w ∧ s₂ = z) ∨
           (s₁ = z ∧ s₂ = w) ∨ (s₁ = γ ∧ s₂ = δ) ∨ (s₁ = δ ∧ s₂ = γ)) →
          G.Adj s₁ c.1 ∧ G.Adj s₂ c.1 := fun {s₁ s₂} ha hb hpair ↦ by
        have hpair' : (s₂ = α ∧ s₁ = x) ∨ (s₂ = x ∧ s₁ = α) ∨ (s₂ = w ∧ s₁ = z) ∨
            (s₂ = z ∧ s₁ = w) ∨ (s₂ = γ ∧ s₁ = δ) ∨ (s₂ = δ ∧ s₁ = γ) := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        exact ⟨((doubleEdgeReduce_adj_iff_of_eq hnd6 hpair ha).mp hca.symm).elim (ha ▸ ·)
            (fun h ↦ (hcb_ne (h.trans hb.symm)).elim),
          ((doubleEdgeReduce_adj_iff_of_eq hnd6 hpair' hb).mp hbc).elim (hb ▸ ·)
            (fun h ↦ (hca_ne (h.trans ha.symm)).elim)⟩
      rcases hnew with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨h1, h2⟩ := hboth ha hb (by simp)
        exact Or.inl ⟨c, h1, h2, hTv'.trans (by
          rw [show a = αs from Subtype.ext ha, show b = xs from Subtype.ext hb]
          exact triple_rot _ _ _)⟩
      · obtain ⟨h1, h2⟩ := hboth ha hb (by simp)
        exact Or.inl ⟨c, h2, h1, hTv'.trans (by
          rw [show a = xs from Subtype.ext ha, show b = αs from Subtype.ext hb]
          exact (triple_rot _ _ _).trans (triple_swap_23 _ _ _))⟩
      · obtain ⟨h1, h2⟩ := hboth ha hb (by simp)
        exact Or.inr ⟨c, h1, h2, hTv'.trans (by
          rw [show a = ws from Subtype.ext ha, show b = zs from Subtype.ext hb]
          exact triple_rot _ _ _)⟩
      · obtain ⟨h1, h2⟩ := hboth ha hb (by simp)
        exact Or.inr ⟨c, h2, h1, hTv'.trans (by
          rw [show a = zs from Subtype.ext ha, show b = ws from Subtype.ext hb]
          exact (triple_rot _ _ _).trans (triple_swap_23 _ _ _))⟩
      · obtain ⟨h1, h2⟩ := hboth ha hb (by simp); exact (hno_γδ h1 h2).elim
      · obtain ⟨h1, h2⟩ := hboth ha hb (by simp); exact (hno_γδ h2 h1).elim
    rcases (doubleEdgeReduce_adj ..).mp hpq with hpqG | ⟨_, hnew⟩
    · rcases (doubleEdgeReduce_adj ..).mp hqr with hqrG | ⟨_, hnew⟩
      · rcases (doubleEdgeReduce_adj ..).mp hrp with hrpG | ⟨_, hnew⟩
        · exact (hG.not_adj_of_adj_of_cyc5 h5 hpqG hqrG hrpG.symm).elim
        · exact hstep r p q hrp hpq hqr (hTv.trans (triple_rot _ _ _)) hnew
      · exact hstep q r p hqr hrp hpq (hTv.trans ((triple_rot _ _ _).trans (triple_rot _ _ _))) hnew
    · exact hstep p q r hpq hqr hrp hTv hnew
  have : Nonempty V := ⟨u⟩
  have hcard10 := hG.ten_le_card_of_isCyclicallyEdgeConnected_five h5
  have hcard_eq : Fintype.card V' + 4 = Fintype.card V := doubleEdgeReduce_card hnd4
  have hcard6 : 6 ≤ Fintype.card V' := by omega
  obtain ⟨h2le, hdisjT⟩ := hK.two_le_card_triangles_and_disjoint hcard6
  obtain ⟨Tₐ, T_b, hTₐ, hT_b, hne_ab⟩ :=
    (Set.one_lt_ncard_iff (s := {T : SimpleCycle H | T.length = 3}) (Set.toFinite _)).mp
      (Nat.lt_of_lt_of_le Nat.one_lt_two h2le)
  have heq_tri : ∀ {a b : V} {as bs : V'} {A B : SimpleCycle H}, a ≠ b → A.length = 3 →
      B.length = 3 → (∃ t : V', G.Adj a t.1 ∧ G.Adj b t.1 ∧ cycleVerts A = {t, as, bs}) →
      (∃ t : V', G.Adj a t.1 ∧ G.Adj b t.1 ∧ cycleVerts B = {t, as, bs}) → A = B := by
    rintro a b as bs A B hab hA hB ⟨t₁, h1a, h1b, hv1⟩ ⟨t₂, h2a, h2b, hv2⟩
    have ht : t₁ = t₂ := Subtype.ext (hG.common_neighbor_unique_of_cyc5 h5 hab h1a h1b h2a h2b)
    exact cycle_ext_of_verts_eq_of_length_three hA hB (hv1.trans (ht ▸ hv2.symm))
  have hex12 : ∃ (T₁ T₂ : SimpleCycle H) (t₁ t₂ : V'),
      T₁.length = 3 ∧ T₂.length = 3 ∧ T₁ ≠ T₂ ∧
      G.Adj α t₁.1 ∧ G.Adj x t₁.1 ∧ G.Adj w t₂.1 ∧ G.Adj z t₂.1 ∧
      cycleVerts T₁ = {t₁, αs, xs} ∧ cycleVerts T₂ = {t₂, ws, zs} := by
    rcases htri_char hTₐ with h1 | h1 <;> rcases htri_char hT_b with h2 | h2
    · exact (hne_ab (heq_tri hαx hTₐ hT_b h1 h2)).elim
    · obtain ⟨t₁, ha1, hb1, hv1⟩ := h1; obtain ⟨t₂, ha2, hb2, hv2⟩ := h2
      exact ⟨Tₐ, T_b, t₁, t₂, hTₐ, hT_b, hne_ab, ha1, hb1, ha2, hb2, hv1, hv2⟩
    · obtain ⟨t₂, ha2, hb2, hv2⟩ := h1; obtain ⟨t₁, ha1, hb1, hv1⟩ := h2
      exact ⟨T_b, Tₐ, t₁, t₂, hT_b, hTₐ, hne_ab.symm, ha1, hb1, ha2, hb2, hv1, hv2⟩
    · exact (hne_ab (heq_tri hwz hTₐ hT_b h1 h2)).elim
  obtain ⟨T₁, T₂, t₁, t₂, hT₁, hT₂, hne12, hαt₁, hxt₁, hwt₂, hzt₂, hT₁v, hT₂v⟩ := hex12
  obtain ⟨u', hαu', _, hα'u', hNα⟩ := exists_third_neighbor hG huα_adj.symm he hα'_ne_u.symm
  have ht₁_eq : t₁ = α's := by
    have hm : t₁.1 ∈ ({u, α', u'} : Set V) := by rw [← hNα]; exact hαt₁
    rcases hm with h | h | h
    · exact (t₁.2.1 h).elim
    · exact Subtype.ext h
    · exfalso
      have hu'_not : u' ∉ s(α, α') := by simp [Sym2.mem_iff, hαu'.ne.symm, hα'u'.symm]
      have hx_not : x ∉ s(α, α') := by simp [Sym2.mem_iff, hαx.symm, hα'x.symm]
      obtain ⟨C, hC, hxC⟩ := htrav α u' x (Sym2.mem_mk_left _ _) hαu' (h ▸ hxt₁.symm) hu'_not hx_not
      have hu'y : u' ≠ y := h ▸ t₁.2.2.2.2
      obtain ⟨x₃, _, _, _, hNx⟩ := exists_third_neighbor hG hyx_adj.symm (h ▸ hxt₁) hu'y.symm
      have hxu'_not : s(x, u') ∉ C.edges := fun hm' ↦
        hnoLe2 s(x, u') (h ▸ hxt₁) (lineGraph_edist_le_two_of_adj_shared he (h ▸ hxt₁) hαu' α u'
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
          (Sym2.mem_mk_right _ _)) C hC hm'
      have hxy_not : s(x, y) ∉ C.edges := fun hm' ↦ by
        by_cases hCCv : C = C_v
        · subst C
          rcases incident_cycle_edges_two_of_cubic hG hNy
              ⟨s(β, y), hβyC, Sym2.mem_mk_right _ _⟩ with ⟨_, _, hnx⟩ | ⟨_, _, hnz⟩ | ⟨_, _, hnβ⟩
          exacts [hnx (Sym2.eq_swap ▸ hm'), hnz hyzC, hnβ (Sym2.eq_swap ▸ hβyC)]
        · exact Set.disjoint_left.mp (h𝒞 hC hC_v hCCv) ⟨s(x, y), hm', Sym2.mem_mk_right _ _⟩
            ⟨s(β, y), hβyC, Sym2.mem_mk_right _ _⟩
      rcases incident_cycle_edges_two_of_cubic hG hNx hxC with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      exacts [hxy_not h1, hxy_not h1, hxu'_not h1]
  subst ht₁_eq
  have hcard_cases : Fintype.card V' = 6 ∨ 8 ≤ Fintype.card V' := by
    obtain ⟨m, hm⟩ := hG.even_card; omega
  rcases hcard_cases with hcard_eq6 | hcard8
  · have huniv : cycleVerts T₁ ∪ cycleVerts T₂ = Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard_eq6,
        Set.ncard_union_eq (hdisjT hT₁ hT₂ hne12) (Set.toFinite _) (Set.toFinite _),
        card_verts_eq_length, card_verts_eq_length, hT₁, hT₂]
    have hzwH : H.Adj zs ws := (doubleEdgeReduce_adj ..).mpr (Or.inr ⟨hwz.symm, by simp [zs, ws]⟩)
    have hzt₂H : H.Adj zs t₂ := (doubleEdgeReduce_adj ..).mpr (Or.inl hzt₂)
    have hwt₂_ne : ws ≠ t₂ := fun h ↦ G.loopless.irrefl t₂.1 ((congrArg Subtype.val h) ▸ hwt₂)
    obtain ⟨q, hzq, hqw, hqt₂, _⟩ := exists_third_neighbor hH_cub hzwH hzt₂H hwt₂_ne
    have hq_mem : q ∈ cycleVerts T₁ ∪ cycleVerts T₂ := huniv ▸ trivial
    rw [hT₁v, hT₂v] at hq_mem
    have hq_T1 : q = α's ∨ q = αs ∨ q = xs := by
      rcases hq_mem with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
        (hqt₂ rfl).elim, (hqw rfl).elim, (H.loopless.irrefl _ hzq).elim]
    have hzqG : G.Adj z q.1 :=
      ((doubleEdgeReduce_adj_iff_of_eq hnd6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        (p := zs) (q := q) rfl).mp hzq).elim id (fun h ↦ (hqw (Subtype.ext h).symm).elim)
    rcases hq_T1 with rfl | rfl | rfl
    · exact hna_α'z hzqG.symm
    · exact hna_αz hzqG.symm
    · exact hG.not_adj_of_adj_of_cyc5 h5 hyx_adj hzqG.symm hyz_adj
  · have h2eq : {T : SimpleCycle H | T.length = 3}.ncard = 2 := by
      have hset : {T : SimpleCycle H | T.length = 3} = {T₁, T₂} := by
        ext T; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hT ↦ ?_, fun h ↦ h.elim (· ▸ hT₁) (· ▸ hT₂)⟩
        rcases htri_char hT with h | h
        · exact Or.inl (heq_tri hαx hT hT₁ h ⟨α's, he, hxt₁, hT₁v⟩)
        · exact Or.inr (heq_tri hwz hT hT₂ h ⟨t₂, hwt₂, hzt₂, hT₂v⟩)
      rw [hset, Set.ncard_pair hne12]
    have hT₁_edges : ∀ e : Sym2 V', e ∈ T₁.edges ↔
        e = s(α's, αs) ∨ e = s(αs, xs) ∨ e = s(xs, α's) := by
      obtain ⟨T₁', hT₁'3, hT₁'e, hT₁'v⟩ := cycle_of_three_adj (G := H) (a := α's) (b := αs)
        (c := xs) ((doubleEdgeReduce_adj ..).mpr (Or.inl he.symm))
        ((doubleEdgeReduce_adj ..).mpr (Or.inr ⟨hαx, by simp [αs, xs]⟩))
        ((doubleEdgeReduce_adj ..).mpr (Or.inl hxt₁))
      rw [cycle_ext_of_verts_eq_of_length_three hT₁ hT₁'3 (hT₁v.trans hT₁'v.symm)]; exact hT₁'e
    have hu'_not5 : u' ≠ α ∧ u' ≠ x ∧ u' ≠ z ∧ u' ≠ γ ∧ u' ≠ δ :=
      ⟨hαu'.ne.symm, fun h ↦ hnotαx (h ▸ hαu'), fun h ↦ hna_αz (h ▸ hαu'),
        fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 huα_adj.symm huγ_adj (h ▸ hαu'),
        fun h ↦ hna_αδ (h ▸ hαu')⟩
    have hα'_adj : ∀ q : V', H.Adj α's q → G.Adj α' q.1 := fun _ ↦
      hG_of_not6 hα'α hα'x hα'w hα'z hα'γ hα'δ
    have hu'_adj_or_z : ∀ p q : V', p.1 = u' → H.Adj p q → G.Adj u' q.1 ∨ (u' = w ∧ q.1 = z) := by
      rintro ⟨p, _⟩ q rfl h
      rcases (doubleEdgeReduce_adj ..).mp h with hg | ⟨_, h'⟩
      · exact Or.inl hg
      · rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hu'_not5.1 h1).elim
        · exact (hu'_not5.2.1 h1).elim
        · exact Or.inr ⟨h1, h2⟩
        · exact (hu'_not5.2.2.1 h1).elim
        · exact (hu'_not5.2.2.2.1 h1).elim
        · exact (hu'_not5.2.2.2.2 h1).elim
    have hαs_nbr : ∀ q : V', H.Adj αs q → q = xs ∨ q = α's ∨ q.1 = u' := fun q hq ↦ by
      rcases (doubleEdgeReduce_adj_iff_of_eq hnd6 (Or.inl ⟨rfl, rfl⟩) (p := αs) (q := q)
        rfl).mp hq with hg | hq'
      · have hm : q.1 ∈ ({u, α', u'} : Set V) := by rw [← hNα]; exact hg
        rcases hm with h | h | h
        exacts [(q.2.1 h).elim, Or.inr (Or.inl (Subtype.ext h)), Or.inr (Or.inr h)]
      · exact Or.inl (Subtype.ext hq')
    obtain ⟨x₃, hxx₃, _, hα'x₃, hNx⟩ := exists_third_neighbor hG hyx_adj.symm hxt₁ hα'y.symm
    have hxs_nbr : ∀ q : V', H.Adj xs q → q = αs ∨ q = α's ∨ q.1 = x₃ := fun q hq ↦ by
      rcases (doubleEdgeReduce_adj_iff_of_eq hnd6 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (p := xs) (q := q)
        rfl).mp hq with hg | hq'
      · have hm : q.1 ∈ ({y, α', x₃} : Set V) := by rw [← hNx]; exact hg
        rcases hm with h | h | h
        exacts [(q.2.2.2.2 h).elim, Or.inr (Or.inl (Subtype.ext h)), Or.inr (Or.inr h)]
      · exact Or.inl (Subtype.ext hq')
    obtain ⟨e₀, ⟨he₀T, he₀4⟩, _⟩ := hK.existsUnique_fourCycle_edge_of_two_triangles hcard8 h2eq hT₁
    rcases (hT₁_edges e₀).mp he₀T with rfl | rfl | rfl
    · obtain ⟨s, t, hα's_ne, hαt_ne, _, hαs_s, hst, htα'⟩ := fourCycle_contains_edge_mp he₀4
      have hα'tG : G.Adj α' t.1 := hα'_adj t htα'.symm
      rcases hαs_nbr s hαs_s with hs | hs | hs
      · rw [hs] at hst
        have hxtG : G.Adj x t.1 :=
          ((doubleEdgeReduce_adj_iff_of_eq hnd6 (Or.inr (Or.inl ⟨rfl, rfl⟩))
            (p := xs) (q := t) rfl).mp hst).elim id (fun h ↦ (hαt_ne (Subtype.ext h).symm).elim)
        exact hG.not_adj_of_adj_of_cyc5 h5 hxt₁ hα'tG hxtG
      · exact hα's_ne hs.symm
      · rcases hu'_adj_or_z s t hs hst with hu'tG | ⟨_, htz⟩
        · rcases hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hαu' hu'tG hα'tG.symm he.symm with h1 | h2
          exacts [hαt_ne (Subtype.ext h1), hα'u' h2.symm]
        · exact hna_α'z (htz ▸ hα'tG)
    · obtain ⟨s, t, hαs_ne, hxt_ne, _, hxs_s, hst, htα⟩ := fourCycle_contains_edge_mp he₀4
      rcases hxs_nbr s hxs_s with hs | hs | hs
      · exact hαs_ne hs.symm
      · rcases hαs_nbr t htα.symm with ht | ht | ht
        · exact hxt_ne ht.symm
        · exact hst.ne (hs.trans ht.symm)
        · exact hG.not_adj_of_adj_of_cyc5 h5 he (hα'_adj t (hs ▸ hst)) (ht ▸ hαu')
      · rcases hαs_nbr t htα.symm with ht | ht | ht
        · exact hxt_ne ht.symm
        · exact hG.not_adj_of_adj_of_cyc5 h5 hxt₁ (hα'_adj s (ht ▸ hst.symm)) (hs ▸ hxx₃)
        · rcases hu'_adj_or_z t s ht hst.symm with hu'x₃ | ⟨_, hsz⟩
          · have hu'x₃' : G.Adj u' x₃ := hs ▸ hu'x₃
            have hx₃α : x₃ ≠ α := fun h ↦ hnotαx (h ▸ hxx₃.symm)
            have hnd5 : [α, α', x, x₃, u'].Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
              exact ⟨⟨he.ne, hαx, hx₃α.symm, hαu'.ne⟩, ⟨hα'x, hα'x₃, hα'u'⟩,
                ⟨hxx₃.ne, hu'_not5.2.1.symm⟩, hu'x₃'.ne.symm⟩
            obtain ⟨C₅, hC₅, he5, _⟩ :=
              exists_fiveCycle_of_adj he hxt₁.symm hxx₃ hu'x₃'.symm hαu'.symm hnd5
            exact claim6_no_fiveCycle_through_e hG he hnoLe2 htrav C₅ hC₅ he5
          · exact hG.not_adj_of_adj_of_cyc5 h5 hyx_adj ((hs.symm.trans hsz) ▸ hxx₃) hyz_adj
    · obtain ⟨s, t, hxs_ne, hα't_ne, _, hα's_s, hst, htx⟩ := fourCycle_contains_edge_mp he₀4
      have hα'sG : G.Adj α' s.1 := hα'_adj s hα's_s
      rcases hxs_nbr t htx.symm with ht | ht | ht
      · rw [ht] at hst
        have hαsG : G.Adj α s.1 :=
          ((doubleEdgeReduce_adj_iff_of_eq hnd6 (Or.inl ⟨rfl, rfl⟩)
            (p := αs) (q := s) rfl).mp hst.symm).elim id
            (fun h ↦ (hxs_ne (Subtype.ext h).symm).elim)
        exact hG.not_adj_of_adj_of_cyc5 h5 he hα'sG hαsG
      · exact hα't_ne ht.symm
      · have hstG : G.Adj s.1 x₃ := by
          rcases (doubleEdgeReduce_adj ..).mp hst with hg | ⟨_, h'⟩
          · exact ht ▸ hg
          · exfalso; rw [ht] at h'
            have hx₃α : x₃ ≠ α := fun h ↦ hnotαx (h ▸ hxx₃.symm)
            have hx₃w : x₃ ≠ w := fun h ↦
              (hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hβy_adj hyx_adj (h ▸ hxx₃) hβw_adj.symm).elim
                hβx hyw
            have hx₃z : x₃ ≠ z := fun h ↦
              hG.not_adj_of_adj_of_cyc5 h5 hyx_adj (h ▸ hxx₃) hyz_adj
            have hsγ : s.1 ≠ γ := fun h ↦
              (hG.eq_or_eq_of_four_cycle_of_cyc5 h5 huα_adj he (h ▸ hα'sG) huγ_adj.symm).elim
                hα'u.symm hαγ
            have hsδ : s.1 ≠ δ := fun h ↦ hna_α'δ (h ▸ hα'sG)
            rcases h' with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            exacts [hxx₃.ne h2.symm, hx₃α h2, hx₃z h2, hx₃w h2, hsγ h1, hsδ h1]
        rcases hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hxt₁ hα'sG hstG hxx₃.symm with h1 | h2
        exacts [hxs_ne (Subtype.ext h1), hα'x₃ h2]
end DoubleReductionNotKlee
/-! ### 4. Cyclic 3-Edge-Connectivity of the Double Reduction -/
section DoubleReductionConnectivity
variable {V : Type*}

private lemma three_le_ncard_of_not_isAcyclic_induce [Finite V] {G : SimpleGraph V} {S : Set V}
    (h : ¬ (G.induce S).IsAcyclic) : 3 ≤ S.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  simp only [IsAcyclic, not_forall, not_not] at h
  obtain ⟨v, c, hc⟩ := h
  have h3 := hc.three_le_length
  have hlen : c.support.tail.length = c.length := by rw [List.length_tail, c.length_support]; omega
  have hle : c.support.tail.toFinset.card ≤ Fintype.card S := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hc.support_nodup, hlen, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at hle
  omega

/-- Whenever `¬ G.Adj α x`, the double reduction `doubleEdgeReduce G u v β y α γ δ w x z` is
cyclically 3-edge-connected. -/
theorem doubleEdgeReduce_isCyclicallyEdgeConnected_three_of_not_adj [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5)
    {u v β y α γ δ w x z : V}
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    (hNβ : G.neighborSet β = {v, y, w}) (hNy : G.neighborSet y = {β, z, x})
    (hnd : [u, v, β, y, α, γ, δ, w, x, z].Nodup)
    (hna_αx : ¬ G.Adj α x) (hna_γδ : ¬ G.Adj γ δ) (hna_wz : ¬ G.Adj w z) :
    IsCyclicallyEdgeConnected (doubleEdgeReduce G u v β y α γ δ w x z) 3 := by
  classical
  let V' := {p : V // p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}
  let H := doubleEdgeReduce G u v β y α γ δ w x z
  have hH_cub : IsCubic H :=
    doubleEdgeReduce_isCubic hG hNu hNv hNβ hNy hnd hna_αx hna_γδ hna_wz
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnd
  obtain ⟨⟨_, _, _, huα, huγ, huδ, huw, hux, huz⟩,
    ⟨_, _, hvα, hvγ, hvδ, hvw, hvx, hvz⟩,
    ⟨_, hβα, hβγ, hβδ, hβw, hβx, hβz⟩,
    ⟨hyα, hyγ, hyδ, hyw, hyx, hyz⟩,
    ⟨hαγ, hαδ, hαw, hαx, hαz⟩,
    ⟨hγδ, hγw, hγx, hγz⟩, ⟨hδw, hδx, hδz⟩, ⟨hwx, hwz⟩, hxz⟩ := hnd
  let αs : V' := ⟨α, huα.symm, hvα.symm, hβα.symm, hyα.symm⟩
  let xs : V' := ⟨x, hux.symm, hvx.symm, hβx.symm, hyx.symm⟩
  let ws : V' := ⟨w, huw.symm, hvw.symm, hβw.symm, hyw.symm⟩
  let zs : V' := ⟨z, huz.symm, hvz.symm, hβz.symm, hyz.symm⟩
  let γs : V' := ⟨γ, huγ.symm, hvγ.symm, hβγ.symm, hyγ.symm⟩
  let δs : V' := ⟨δ, huδ.symm, hvδ.symm, hβδ.symm, hyδ.symm⟩
  have : Nonempty V' := ⟨αs⟩
  rw [hH_cub.isCyclicallyEdgeConnected_three_iff]
  intro T₀ hT₀
  by_contra! hlt
  let wt (T : Set V') : ℕ :=
    (if αs ∈ T then 1 else 0) + (if xs ∈ T then 1 else 0) +
    (if ws ∈ T then 1 else 0) + (if zs ∈ T then 1 else 0) +
    (if γs ∈ T then 1 else 0) + (if δs ∈ T then 1 else 0)
  have hcut_side : ∀ (T : Set V'), IsCyclicEdgeCut H T → (edgeCut H T).ncard ≤ 2 →
      wt T ≤ 3 → False := by
    intro T hT hcut2 hle3
    have hT3 : 3 ≤ T.ncard := three_le_ncard_of_not_isAcyclic_induce hT.1
    have hTc3 : 3 ≤ Tᶜ.ncard := three_le_ncard_of_not_isAcyclic_induce hT.2
    let A : Set V := Subtype.val '' T
    have hA3 : 3 ≤ A.ncard := by rwa [Set.ncard_image_of_injective _ Subtype.val_injective]
    have hAc3 : 3 ≤ Aᶜ.ncard := by
      have hle := Set.ncard_le_ncard (show Subtype.val '' Tᶜ ⊆ Aᶜ by
        rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩; exact hp ((Subtype.ext hqp) ▸ hq)) (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hle; exact hTc3.trans hle
    have hnot_del : ∀ p ∈ A, ¬ (p = u ∨ p = v ∨ p = β ∨ p = y) := by
      rintro _ ⟨q, _, rfl⟩ (hu | hv | hβ | hy)
      exacts [q.2.1 hu, q.2.2.1 hv, q.2.2.2.1 hβ, q.2.2.2.2 hy]
    let newE : Set (Sym2 V') := {s(αs, xs), s(ws, zs), s(γs, δs)}
    let oldH : Set (Sym2 V') := edgeCut H T \ newE
    let newH : Set (Sym2 V') := edgeCut H T ∩ newE
    have hH_split : oldH.ncard + newH.ncard = (edgeCut H T).ncard := by
      rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun _ (h1 : _ ∈ oldH) (h2 : _ ∈ newH) ↦
        h1.2 h2.2) (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_inter]
    let oldG : Set (Sym2 V) := {e ∈ edgeCut G A | ∀ p ∈ e, p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y}
    let brG : Set (Sym2 V) := {e ∈ edgeCut G A | ∃ p ∈ e, p = u ∨ p = v ∨ p = β ∨ p = y}
    have hG_split : oldG.ncard + brG.ncard = (edgeCut G A).ncard := by
      have hdisj : Disjoint oldG brG := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨p, hp, hdel⟩ := h2.2; have hP := h1.2 p hp
        rcases hdel with rfl | rfl | rfl | rfl
        exacts [hP.1 rfl, hP.2.1 rfl, hP.2.2.1 rfl, hP.2.2.2 rfl]
      have hun : oldG ∪ brG = edgeCut G A := by
        ext e; simp only [Set.mem_union, oldG, brG, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ h.elim And.left And.left, fun he ↦ ?_⟩
        by_cases hall : ∀ p ∈ e, p ≠ u ∧ p ≠ v ∧ p ≠ β ∧ p ≠ y
        · exact Or.inl ⟨he, hall⟩
        · push Not at hall; obtain ⟨p, hp, hnot⟩ := hall
          exact Or.inr ⟨he, p, hp, by tauto⟩
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hun]
    have hold_eq : oldG.ncard = oldH.ncard := by
      have himg : Sym2.map Subtype.val '' oldH = oldG := by
        ext e; induction e using Sym2.inductionOn with
        | _ a b =>
          refine ⟨?_, ?_⟩
          · rintro ⟨f, ⟨⟨hfH, hfcr⟩, hfnot⟩, hfe⟩
            induction f using Sym2.inductionOn with
            | _ p q =>
              have hpqG : G.Adj p.1 q.1 := by
                rcases (doubleEdgeReduce_adj ..).mp hfH with hg | ⟨_, h'⟩
                · exact hg
                · exfalso; apply hfnot
                  have mkE : ∀ {r s : V'}, p.1 = r.1 → q.1 = s.1 → s(p, q) = s(r, s) :=
                    fun h1 h2 ↦ Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
                  have mkE' : ∀ {r s : V'}, p.1 = s.1 → q.1 = r.1 → s(p, q) = s(r, s) :=
                    fun h1 h2 ↦ Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
                  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl (mkE h1 h2)
                  · exact Or.inl (mkE' h1 h2)
                  · exact Or.inr (Or.inl (mkE h1 h2))
                  · exact Or.inr (Or.inl (mkE' h1 h2))
                  · exact Or.inr (Or.inr (mkE h1 h2))
                  · exact Or.inr (Or.inr (mkE' h1 h2))
              rw [show Sym2.map Subtype.val s(p, q) = s(p.1, q.1) from rfl] at hfe; rw [← hfe]
              refine ⟨⟨hpqG, Sym2.crosses_mk_iff.mpr ?_⟩, fun t ht ↦ ?_⟩
              · rcases Sym2.crosses_mk_iff.mp hfcr with ⟨hpT, hqT⟩ | ⟨hqT, hpT⟩
                · exact Or.inl ⟨⟨p, hpT, rfl⟩, fun ⟨r, hr, hrq⟩ ↦ hqT ((Subtype.ext hrq) ▸ hr)⟩
                · exact Or.inr ⟨⟨q, hqT, rfl⟩, fun ⟨r, hr, hrp⟩ ↦ hpT ((Subtype.ext hrp) ▸ hr)⟩
              · rcases Sym2.mem_iff.mp ht with rfl | rfl; exacts [p.2, q.2]
          · rintro ⟨⟨hab, hcr⟩, hP⟩
            let pa : V' := ⟨a, hP a (Sym2.mem_mk_left _ _)⟩
            let pb : V' := ⟨b, hP b (Sym2.mem_mk_right _ _)⟩
            refine ⟨s(pa, pb), ⟨⟨(doubleEdgeReduce_adj ..).mpr (Or.inl hab),
              Sym2.crosses_mk_iff.mpr ?_⟩, ?_⟩, rfl⟩
            · rcases Sym2.crosses_mk_iff.mp hcr with ⟨haA, hbA⟩ | ⟨hbA, haA⟩
              · obtain ⟨r, hr, hra⟩ := haA
                exact Or.inl ⟨(show r = pa from Subtype.ext hra) ▸ hr, fun h ↦ hbA ⟨pb, h, rfl⟩⟩
              · obtain ⟨r, hr, hrb⟩ := hbA
                exact Or.inr ⟨(show r = pb from Subtype.ext hrb) ▸ hr, fun h ↦ haA ⟨pa, h, rfl⟩⟩
            · rintro (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hna_αx ((show a = α from congrArg Subtype.val h1) ▸
                  (show b = x from congrArg Subtype.val h2) ▸ hab)
              · exact hna_αx ((show a = x from congrArg Subtype.val h1) ▸
                  (show b = α from congrArg Subtype.val h2) ▸ hab.symm)
              · exact hna_wz ((show a = w from congrArg Subtype.val h1) ▸
                  (show b = z from congrArg Subtype.val h2) ▸ hab)
              · exact hna_wz ((show a = z from congrArg Subtype.val h1) ▸
                  (show b = w from congrArg Subtype.val h2) ▸ hab.symm)
              · exact hna_γδ ((show a = γ from congrArg Subtype.val h1) ▸
                  (show b = δ from congrArg Subtype.val h2) ▸ hab)
              · exact hna_γδ ((show a = δ from congrArg Subtype.val h1) ▸
                  (show b = γ from congrArg Subtype.val h2) ▸ hab.symm)
      rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    let br_of : V' → Sym2 V := fun p ↦
      if p.1 = α then s(u, α) else if p.1 = x then s(y, x) else if p.1 = w then s(β, w)
      else if p.1 = z then s(y, z) else if p.1 = γ then s(u, γ) else s(v, δ)
    let Ω : Set V' := {αs, xs, ws, zs, γs, δs}
    have hbr_sub : brG ⊆ br_of '' (T ∩ Ω) := by
      intro e he; induction e using Sym2.inductionOn with
      | _ a b =>
        have hstep : ∀ p q : V, G.Adj p q → p ∈ A →
            (q = u ∨ q = v ∨ q = β ∨ q = y) → s(p, q) ∈ br_of '' (T ∩ Ω) := by
          intro p q hpq ⟨p', hp'T, hp'eq⟩ hqdel
          subst hp'eq
          have hmem : ∀ (r : V') (hrΩ : r ∈ Ω) (hpeq : p' = r) (heq : br_of r = s(q, r.1)),
              s(p'.1, q) ∈ br_of '' (T ∩ Ω) := fun r hrΩ hpeq heq ↦
            ⟨r, ⟨hpeq ▸ hp'T, hrΩ⟩, by rw [heq, hpeq, Sym2.eq_swap]⟩
          rcases hqdel with rfl | rfl | rfl | rfl
          · rcases (by rw [← hNu]; exact hpq.symm : p'.1 ∈ ({v, α, γ} : Set V)) with h | h | h
            exacts [(p'.2.2.1 h).elim, hmem αs (by simp [Ω]) (Subtype.ext h) (by simp [br_of, αs]),
              hmem γs (by simp [Ω]) (Subtype.ext h)
                (by simp [br_of, γs, hαγ.symm, hγx, hγw, hγz])]
          · rcases (by rw [← hNv]; exact hpq.symm : p'.1 ∈ ({u, β, δ} : Set V)) with h | h | h
            exacts [(p'.2.1 h).elim, (p'.2.2.2.1 h).elim, hmem δs (by simp [Ω]) (Subtype.ext h)
              (by simp [br_of, δs, hαδ.symm, hδx, hδw, hδz, hγδ.symm])]
          · rcases (by rw [← hNβ]; exact hpq.symm : p'.1 ∈ ({v, y, w} : Set V)) with h | h | h
            exacts [(p'.2.2.1 h).elim, (p'.2.2.2.2 h).elim,
              hmem ws (by simp [Ω]) (Subtype.ext h) (by simp [br_of, ws, hαw.symm, hwx])]
          · rcases (by rw [← hNy]; exact hpq.symm : p'.1 ∈ ({β, z, x} : Set V)) with h | h | h
            exacts [(p'.2.2.2.1 h).elim, hmem zs (by simp [Ω]) (Subtype.ext h)
                (by simp [br_of, zs, hαz.symm, hxz.symm, hwz.symm]),
              hmem xs (by simp [Ω]) (Subtype.ext h) (by simp [br_of, xs, hαx.symm])]
        obtain ⟨p, hp, hdel⟩ := he.2
        rcases Sym2.crosses_mk_iff.mp he.1.2 with ⟨haA, _⟩ | ⟨hbA, _⟩
        · exact hstep a b he.1.1 haA ((Sym2.mem_iff.mp hp).elim
            (fun h ↦ (hnot_del a haA (h ▸ hdel)).elim) (· ▸ hdel))
        · exact Sym2.eq_swap ▸ hstep b a he.1.1.symm hbA ((Sym2.mem_iff.mp hp).elim
            (· ▸ hdel) (fun h ↦ (hnot_del b hbA (h ▸ hdel)).elim))
    have hbr_le : brG.ncard ≤ wt T := by
      have h1 := (Set.ncard_le_ncard hbr_sub (Set.toFinite _)).trans
        (Set.ncard_image_le (Set.toFinite _))
      let FΩ : Finset V' := {αs, xs, ws, zs, γs, δs}
      have h2 := (Set.ncard_le_ncard (show T ∩ Ω ⊆ ↑(FΩ.filter (· ∈ T)) from fun p ⟨hpT, hpΩ⟩ ↦
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨by simpa [FΩ, Ω] using hpΩ, hpT⟩))
        (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset])
      have hle_ins : ∀ (r : V') (s : Finset V'),
          ((insert r s).filter (· ∈ T)).card ≤ (if r ∈ T then 1 else 0) + (s.filter (· ∈ T)).card :=
        fun r s ↦ by rw [Finset.filter_insert]; split_ifs
                     · exact (Finset.card_insert_le _ _).trans (by omega)
                     · omega
      have h_1 := hle_ins αs {xs, ws, zs, γs, δs}; have h_2 := hle_ins xs {ws, zs, γs, δs}
      have h_3 := hle_ins ws {zs, γs, δs}; have h_4 := hle_ins zs {γs, δs}
      have h_5 := hle_ins γs {δs}; have h_6 := hle_ins δs ∅
      rw [← show ({δs} : Finset V') = insert δs ∅ from rfl] at h_6
      simp only [Finset.filter_empty, Finset.card_empty] at h_6; dsimp only [wt, FΩ] at *; omega
    let c1 : ℕ := if (αs ∈ T ↔ xs ∉ T) then 1 else 0
    let c2 : ℕ := if (ws ∈ T ↔ zs ∉ T) then 1 else 0
    let c3 : ℕ := if (γs ∈ T ↔ δs ∉ T) then 1 else 0
    have hnew_ge : c1 + c2 + c3 ≤ newH.ncard := by
      have hne_s : ∀ (a b c d : V'), a.1 ≠ c.1 → a.1 ≠ d.1 → s(a, b) ≠ s(c, d) :=
        fun a b c d h1 h2 h ↦ (Sym2.eq_iff.mp h).elim
          (fun h' ↦ h1 (congrArg Subtype.val h'.1)) (fun h' ↦ h2 (congrArg Subtype.val h'.1))
      have hmem_new : ∀ {a b : V'}, H.Adj a b → s(a, b) ∈ newE →
          (s(a, b) ∈ newH ↔ (a ∈ T ↔ b ∉ T)) := fun {a b} hab hne ↦ by
        simp only [newH, Set.mem_inter_iff, mem_edgeCut_iff, mem_edgeSet, Sym2.crosses_mk_iff,
          hne, and_true]
        exact ⟨fun ⟨_, hcr⟩ ↦ hcr.elim (fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h2, fun _ ↦ h1⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ (h2 h).elim, fun h ↦ (h h1).elim⟩), fun hiff ↦
          ⟨hab, (em (a ∈ T)).elim (fun h ↦ Or.inl ⟨h, hiff.mp h⟩)
            (fun h ↦ Or.inr ⟨not_not.mp (mt hiff.mpr h), h⟩)⟩⟩
      have hmem1 := hmem_new ((doubleEdgeReduce_adj G u v β y α γ δ w x z αs xs).mpr
        (Or.inr ⟨hαx, by simp [αs, xs]⟩)) (by simp [newE])
      have hmem2 := hmem_new ((doubleEdgeReduce_adj G u v β y α γ δ w x z ws zs).mpr
        (Or.inr ⟨hwz, by simp [ws, zs]⟩)) (by simp [newE])
      have hmem3 := hmem_new ((doubleEdgeReduce_adj G u v β y α γ δ w x z γs δs).mpr
        (Or.inr ⟨hγδ, by simp [γs, δs]⟩)) (by simp [newE])
      let F : Finset (Sym2 V') :=
        ({s(αs, xs), s(ws, zs), s(γs, δs)} : Finset (Sym2 V')).filter (· ∈ newH)
      have hF_le : F.card ≤ newH.ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun e he ↦ (Finset.mem_filter.mp he).2) (Set.toFinite _)
      rw [Finset.card_filter,
        Finset.sum_insert (by simp [hne_s αs xs ws zs hαw hαz, hne_s αs xs γs δs hαγ hαδ]),
        Finset.sum_insert (by simp [hne_s ws zs γs δs hγw.symm hδw.symm]), Finset.sum_singleton]
        at hF_le
      simp only [c1, c2, c3, hmem1, hmem2, hmem3] at hF_le ⊢; omega
    have hA_cut_le4 : (edgeCut G A).ncard ≤ 4 := by
      by_cases h1 : αs ∈ T <;> by_cases h2 : xs ∈ T <;> by_cases h3 : ws ∈ T <;>
        by_cases h4 : zs ∈ T <;> by_cases h5' : γs ∈ T <;> by_cases h6 : δs ∈ T <;>
        simp only [wt, c1, c2, c3, h1, h2, h3, h4, h5', h6, not_true_eq_false, not_false_eq_true,
          iff_self, iff_false, false_iff, ↓reduceIte] at hle3 hbr_le hnew_ge <;> omega
    by_cases hcut4 : (edgeCut G A).ncard = 4
    · obtain ⟨h2, _⟩ | ⟨h2, _⟩ := hG.card_eq_two_of_ncard_edgeCut_eq_four_of_cyc5 h5 hcut4 <;> omega
    · have hcut3 : (edgeCut G A).ncard ≤ 3 := by omega
      have h := h5.le_ncard_edgeCut_of_isCyclicEdgeCut
        ⟨hG.not_isAcyclic_induce_of_three_le_card_edgeCut_le_three hA3 hcut3,
         hG.not_isAcyclic_induce_of_three_le_card_edgeCut_le_three hAc3 (by rwa [edgeCut_compl])⟩
      omega
  by_cases hle3 : wt T₀ ≤ 3
  · exact hcut_side T₀ hT₀ (by omega) hle3
  · refine hcut_side T₀ᶜ ⟨hT₀.2, by rw [compl_compl]; exact hT₀.1⟩ (by rw [edgeCut_compl]; omega) ?_
    by_cases h1 : αs ∈ T₀ <;> by_cases h2 : xs ∈ T₀ <;> by_cases h3 : ws ∈ T₀ <;>
      by_cases h4 : zs ∈ T₀ <;> by_cases h5' : γs ∈ T₀ <;> by_cases h6 : δs ∈ T₀ <;>
      simp only [wt, Set.mem_compl_iff, h1, h2, h3, h4, h5', h6, not_true_eq_false,
        not_false_eq_true, ↓reduceIte] at hle3 ⊢ <;> omega
end DoubleReductionConnectivity
/-! ### 5. Adjacency Deduction and Final Contradiction -/
section FinalContradiction
universe u
variable {V : Type u}

/-- In a minimal counterexample to circuit-hitting at `e = s(α, α')`, applying the double
reduction along `u-v-β-y` forces `G.Adj α x`. -/
theorem doubleEdgeReduce_adj_alpha_x [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5) {α α' u v β γ δ y z w x : V}
    (he : G.Adj α α') (hα'_ne_u : α' ≠ u) (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    (hnoLe2 : ∀ f (hf : f ∈ G.edgeSet),
      G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hf⟩ ≤ 2 → ∀ C ∈ 𝒞, f ∉ C.edges)
    (htrav : ∀ a p q : V, a ∈ s(α, α') → G.Adj a p → G.Adj p q →
      p ∉ s(α, α') → q ∉ s(α, α') → ∃ C ∈ 𝒞, q ∈ cycleVerts C)
    (hno5d2 : ∀ C₅ : SimpleCycle G, C₅.length = 5 → s(u, v) ∈ C₅.edges → s(u, γ) ∈ C₅.edges →
      False)
    {C_v : SimpleCycle G} (hC_v : C_v ∈ 𝒞)
    (hδvC : s(δ, v) ∈ C_v.edges) (hvβC : s(v, β) ∈ C_v.edges)
    (hβyC : s(β, y) ∈ C_v.edges) (hyzC : s(y, z) ∈ C_v.edges)
    (hNβ : G.neighborSet β = {v, y, w}) (hNy : G.neighborSet y = {β, z, x})
    (hfail : ¬ ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(α, α') ∈ M ∧
      ∀ C ∈ 𝒞, ∃ g ∈ M, g ∈ C.edges)
    (hIH : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsCubic H → IsCyclicallyEdgeConnected H 3 →
      ¬ IsKleeGraph H → HasCircuitHitting H) :
    G.Adj α x := by
  classical
  by_contra hnotαx
  obtain ⟨hnd, hna_γδ, hna_wz, _⟩ := doubleEdgeReduce_ten_distinct_and_nonadj hG h5 he hα'_ne_u
    huv hNu hNv hnoLe2 hno5d2 hC_v hδvC hvβC hβyC hyzC hNβ hNy
  have hnd4 : [u, v, β, y].Nodup := hnd.sublist
    (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  exact hfail (doubleEdgeReduce_hit_of_hasCircuitHitting hG h5 he hα'_ne_u huv hNu hNv h𝒞 hnoLe2
    hno5d2 hC_v hδvC hvβC hβyC hyzC hNβ hNy hnotαx
    (hIH _ (doubleEdgeReduce G u v β y α γ δ w x z)
      ((doubleEdgeReduce_card hnd4).symm ▸ Nat.lt_add_of_pos_right (Nat.succ_pos 3))
      (doubleEdgeReduce_isCubic hG hNu hNv hNβ hNy hnd hnotαx hna_γδ hna_wz)
      (doubleEdgeReduce_isCyclicallyEdgeConnected_three_of_not_adj hG h5 hNu hNv hNβ hNy hnd
        hnotαx hna_γδ hna_wz)
      (doubleEdgeReduce_not_isKleeGraph hG h5 he hα'_ne_u huv hNu hNv h𝒞 hnoLe2 htrav hno5d2 hC_v
        hδvC hvβC hβyC hyzC hNβ hNy hnotαx)))

/-- If two distinct vertices `y ≠ y'` on `C_v` share the same off-cycle neighbor `x`, then no
perfect matching `M` of `G` can avoid all edges of `C_v`. -/
theorem final_contradiction_of_adj_x_and_x' {G : SimpleGraph V} {C_v : SimpleCycle G}
    {β y z δ y' z' x : V} (hyy' : y ≠ y')
    (hβyC : s(β, y) ∈ C_v.edges) (hyzC : s(y, z) ∈ C_v.edges)
    (hNy : G.neighborSet y = {β, z, x})
    (hδy'C : s(δ, y') ∈ C_v.edges) (hy'z'C : s(y', z') ∈ C_v.edges)
    (hNy' : G.neighborSet y' = {δ, z', x})
    {M : Set (Sym2 V)} (hM : IsPerfectMatchingSet G M) (hmiss : ∀ g ∈ M, g ∉ C_v.edges) :
    False := by
  have hmatch : ∀ {a b c : V}, s(a, b) ∈ C_v.edges → s(b, c) ∈ C_v.edges →
      G.neighborSet b = {a, c, x} → s(x, b) ∈ M := fun {a b c} hab hbc hNb ↦ by
    obtain ⟨q, hqM, _⟩ := hM.2 b
    have hqN : q ∈ ({a, c, x} : Set V) := by rw [← hNb]; exact hM.mem_edgeSet hqM
    rcases hqN with rfl | rfl | rfl
    · exact (hmiss _ hqM (Sym2.eq_swap ▸ hab)).elim
    · exact (hmiss _ hqM hbc).elim
    · exact Sym2.eq_swap ▸ hqM
  exact hyy' (hM.eq_of_mem_left (hmatch hβyC hyzC hNy) (hmatch hδy'C hy'z'C hNy'))

/-- Combining both symmetric double reductions at `v` with the Klee-alternative at `uv` yields a
perfect matching of `G` containing `e = s(α, α')` that hits every circuit in `𝒞`. -/
theorem doubleEdgeReduce_final_contradiction [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5)
    (hnotPet : ¬ Nonempty (G ≃g petersenGraph))
    {α α' u v β γ δ : V} (he : G.Adj α α') (hα'_ne_u : α' ≠ u) (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    (hno2 : ∀ f (hf : f ∈ G.edgeSet),
      G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hf⟩ = 2 → ∀ C ∈ 𝒞, f ∉ C.edges)
    (htrav : ∀ a p q : V, a ∈ s(α, α') → G.Adj a p → G.Adj p q →
      p ∉ s(α, α') → q ∉ s(α, α') → ∃ C ∈ 𝒞, q ∈ cycleVerts C)
    (hno5d2 : ∀ C₅ : SimpleCycle G, C₅.length = 5 → s(u, v) ∈ C₅.edges → s(u, γ) ∈ C₅.edges →
      False)
    {C_v : SimpleCycle G} (hC_v : C_v ∈ 𝒞)
    (hvβC : s(v, β) ∈ C_v.edges) (hvδC : s(v, δ) ∈ C_v.edges)
    (hIH : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → IsCubic H → IsCyclicallyEdgeConnected H 3 →
      ¬ IsKleeGraph H → HasCircuitHitting H) :
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(α, α') ∈ M ∧
      ∀ C ∈ 𝒞, ∃ g ∈ M, g ∈ C.edges := by
  classical
  by_contra hfail
  have hnoLe2 := hG.no_edge_dist_le_two_of_no_edge_dist_two h5 he hno2
  obtain ⟨y, w, hβyC, _, hNβ⟩ := cycle_step_from_edge hG hvβC
  obtain ⟨z, x, hyzC, _, hNy⟩ := cycle_step_from_edge hG hβyC
  obtain ⟨y', w', hδy'C, _, hNδ⟩ := cycle_step_from_edge hG hvδC
  obtain ⟨z', x', hy'z'C, _, hNy'⟩ := cycle_step_from_edge hG hδy'C
  have hNv' : G.neighborSet v = {u, δ, β} := hNv.trans (triple_swap_23 _ _ _)
  have hαx : G.Adj α x := doubleEdgeReduce_adj_alpha_x hG h5 he hα'_ne_u huv hNu hNv h𝒞 hnoLe2
    htrav hno5d2 hC_v (Sym2.eq_swap ▸ hvδC) hvβC hβyC hyzC hNβ hNy hfail hIH
  have hαx' : G.Adj α x' := doubleEdgeReduce_adj_alpha_x hG h5 he hα'_ne_u huv hNu hNv' h𝒞 hnoLe2
    htrav hno5d2 hC_v (Sym2.eq_swap ▸ hvβC) hvδC hδy'C hy'z'C hNδ hNy' hfail hIH
  obtain ⟨hnd₁, _, _, _⟩ := doubleEdgeReduce_ten_distinct_and_nonadj hG h5 he hα'_ne_u huv hNu hNv
    hnoLe2 hno5d2 hC_v (Sym2.eq_swap ▸ hvδC) hvβC hβyC hyzC hNβ hNy
  obtain ⟨hnd₂, _, _, _⟩ := doubleEdgeReduce_ten_distinct_and_nonadj hG h5 he hα'_ne_u huv hNu hNv'
    hnoLe2 hno5d2 hC_v (Sym2.eq_swap ▸ hvβC) hvδC hδy'C hy'z'C hNδ hNy'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnd₁ hnd₂
  have hadj_of : ∀ {a b c d : V}, G.neighborSet a = {b, c, d} →
      G.Adj a b ∧ G.Adj a c ∧ G.Adj a d := fun hN ↦
    ⟨by rw [← mem_neighborSet, hN]; simp, by rw [← mem_neighborSet, hN]; simp,
     by rw [← mem_neighborSet, hN]; simp⟩
  have hα'x : α' ≠ x := fun h ↦ (not_mem_and_not_adj_e_of_mem_cycleVerts he hnoLe2 hC_v
    ⟨s(β, y), hβyC, Sym2.mem_mk_right _ _⟩).2.2.2 (h ▸ (hadj_of hNy).2.2.symm)
  have hα'x' : α' ≠ x' := fun h ↦ (not_mem_and_not_adj_e_of_mem_cycleVerts he hnoLe2 hC_v
    ⟨s(δ, y'), hδy'C, Sym2.mem_mk_right _ _⟩).2.2.2 (h ▸ (hadj_of hNy').2.2.symm)
  have hNα : G.neighborSet α = {α', u, x} := neighborSet_eq_triple_of_adj hG he
    (hadj_of hNu).2.1.symm hαx hα'_ne_u hα'x hnd₁.1.2.2.2.2.2.2.2.1
  have hxx' : x' = x := by
    rcases (by rw [← hNα]; exact hαx' : x' ∈ ({α', u, x} : Set V)) with h | h | h
    exacts [(hα'x' h.symm).elim, (hnd₂.1.2.2.2.2.2.2.2.1 h.symm).elim, h]
  have hyy' : y ≠ y' := fun h ↦ (hG.eq_or_eq_of_four_cycle_of_cyc5 h5 (hadj_of hNv).2.1
    (hadj_of hNβ).2.1 (h ▸ (hadj_of hNδ).2.1.symm) (hadj_of hNv).2.2.symm).elim
    hnd₁.2.1.2.1 hnd₁.2.2.1.2.2.2.1
  have hlt2 : Fintype.card {p : V // p ≠ u ∧ p ≠ v} < Fintype.card V :=
    (edgeReduce_card huv.ne).symm ▸ Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨u⟩) Nat.zero_lt_two
  have hHitAlt : HasCircuitHitting (edgeReduce G u v α β γ δ) ∨
      HasCircuitHitting (edgeReduce G u v α δ γ β) := by
    rcases edgeReduce_alt_not_isKleeGraph hG h5 hnotPet huv hNu hNv with hnotK1 | hnotK2
    · exact Or.inl (hIH _ _ hlt2 (edgeReduce_isCubic hG h5 huv hNu hNv)
        (edgeReduce_isCyclicallyEdgeConnected_three hG h5 huv hNu hNv) hnotK1)
    · exact Or.inr (hIH _ _ hlt2 (edgeReduce_isCubic hG h5 huv hNu hNv')
        (edgeReduce_isCyclicallyEdgeConnected_three hG h5 huv hNu hNv') hnotK2)
  have hα'_ne_v : α' ≠ v := (not_mem_and_not_adj_e_of_mem_cycleVerts he hnoLe2 hC_v
    ⟨s(v, β), hvβC, Sym2.mem_mk_left _ _⟩).2.1.symm
  obtain ⟨M, hM, heM, hhit_diff⟩ := claim5_hit_of_not_mem_cycleVerts hG h5 huv hNu hNv he hα'_ne_u
    hα'_ne_v (𝒞 := 𝒞 \ {C_v}) (fun _ h₁ _ h₂ hne ↦ h𝒞 h₁.1 h₂.1 hne)
    (fun f hf hd C hC ↦ hno2 f hf hd C hC.1) (fun C ⟨hC, hne⟩ hvC ↦
      Set.disjoint_left.mp (h𝒞 hC hC_v hne) hvC ⟨s(v, β), hvβC, Sym2.mem_mk_left _ _⟩) hHitAlt
  by_cases hhit_Cv : ∃ g ∈ M, g ∈ C_v.edges
  · exact hfail ⟨M, hM, heM, fun C hC ↦
      (em (C = C_v)).elim (· ▸ hhit_Cv) fun h ↦ hhit_diff C ⟨hC, h⟩⟩
  · exact final_contradiction_of_adj_x_and_x' hyy' hβyC hyzC hNy hδy'C hy'z'C (hxx' ▸ hNy') hM
      (fun g hgM hgCv ↦ hhit_Cv ⟨g, hgM, hgCv⟩)
end FinalContradiction
end Papers.arxiv_2309_06944
