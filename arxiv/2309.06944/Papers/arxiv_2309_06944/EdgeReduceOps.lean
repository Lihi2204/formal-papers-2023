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

public import Papers.arxiv_2309_06944.EdgeReduction
public import Papers.arxiv_2309_06944.Klee

/-!
# Edge-Reduction Operations, Lifting, and Five-Cycle Exclusion

This module establishes the connectivity, perfect-matching extension, and circuit-lifting theory
for the $(\alpha\beta:\gamma\delta)_{uv}$-reduction (`edgeReduce`) and edge-smoothing operation
on finite cubic cyclically 5-edge-connected graphs from Section 3 of arXiv:2309.06944
(*Three-cuts are a charm: acyclicity in 3-connected cubic graphs*):

1. Shared matching-surgery, cycle-orientation, and disjoint-collection lifting helpers.
2. Cyclic 3-edge-connectivity preservation under any cubic supergraph of $G - \{u, v\}$
   (covering both `edgeReduce` and edge-smoothing) and cubicity of edge-smoothing.
3. Perfect-matching extension (`edgeReduceExtendPM`) from `edgeReduce G u v α β γ δ` back to `G`.
4. Cycle contraction across an edge at line-graph distance 2 and circuit-hitting lifting for both
   the direct and crossed reductions.
5. Vertex traversal at line-graph distance 2 and exclusion of 5-cycles through the prescribed edge.

## Main declarations
- `isPerfectMatchingSet_surgery`, `walk_cycle_orient_first_edge`,
  `incident_cycle_edges_two_of_cubic`, `lineGraph_edist_le_two_of_adj_shared`,
  `disjointCircuitCollection_lift_subtype`
- `edgeReduce_isCyclicallyEdgeConnected_three`, `smoothEdge_isCubic`,
  `smoothEdge_isCyclicallyEdgeConnected_three`
- `edgeReduceExtendPM`, `edgeReduce_extend_pm`
- `edgeReduce_contract_cycle_mem`, `claim4_hit_of_not_isKlee_same`,
  `claim4_hit_of_not_isKlee_cross`
- `claim5_hit_of_not_mem_cycleVerts`, `claim5_vert_traversed_and_edges`
- `claim6_no_fiveCycle_through_e`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (lines 410–418): `edgeReduce_isCyclicallyEdgeConnected_three`, `edgeReduceExtendPM`,
  `edgeReduce_extend_pm`.
- Section 3 (lines 429–457): `edgeReduce_contract_cycle_mem`, `claim4_hit_of_not_isKlee_same`,
  `claim4_hit_of_not_isKlee_cross`.
- Section 3 (lines 461–473): `claim5_hit_of_not_mem_cycleVerts`,
  `claim5_vert_traversed_and_edges`, `claim6_no_fiveCycle_through_e`.
- Section 3 (lines 479–480): `smoothEdge_isCubic`, `smoothEdge_isCyclicallyEdgeConnected_three`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Shared Matching-Surgery and Cycle Helpers -/

section SharedOpsHelpers

variable {V : Type*}

/-- Surgery criterion for extending a perfect matching of a graph on `{x // P x}` to a perfect
matching of `G` by replacing a submatching `R ⊆ M'` covering `B ∩ {x // P x}` with a matching `A`
on `B`. -/
lemma isPerfectMatchingSet_surgery {G : SimpleGraph V} {P : V → Prop}
    {H : SimpleGraph {x : V // P x}} {M' : Set (Sym2 {x : V // P x})}
    (hM' : IsPerfectMatchingSet H M') (B : Set V) (hPB : ∀ x, ¬ P x → x ∈ B)
    (R : Set (Sym2 {x : V // P x})) (hRM' : R ⊆ M')
    (hR_cover : ∀ x : {x : V // P x}, x.1 ∈ B ↔ ∃ y : {x : V // P x}, s(x, y) ∈ R)
    (hM'_G : ∀ f ∈ M' \ R, Sym2.map Subtype.val f ∈ G.edgeSet)
    (A : Set (Sym2 V)) (hA_G : A ⊆ G.edgeSet)
    (hA_dom : ∀ e ∈ A, ∀ z ∈ e, z ∈ B)
    (hA_pm : ∀ z ∈ B, ∃! w : V, s(z, w) ∈ A) :
    IsPerfectMatchingSet G ((Sym2.map Subtype.val '' (M' \ R)) ∪ A) := by
  refine ⟨fun e he ↦ he.elim (fun ⟨f, hf, hfe⟩ ↦ hfe ▸ hM'_G f hf) (fun ha ↦ hA_G ha), fun z ↦ ?_⟩
  by_cases hzB : z ∈ B
  · obtain ⟨w, hwA, hw_uniq⟩ := hA_pm z hzB
    refine ⟨w, Or.inr hwA, fun w' hw' ↦ hw'.elim ?_ (hw_uniq w')⟩
    rintro ⟨f, ⟨hfM, hfnotR⟩, hfe⟩
    induction f using Sym2.inductionOn with
    | _ x y =>
      have hmem : z ∈ s(x.1, y.1) := by rw [show s(x.1, y.1) = s(z, w') from hfe]; simp
      have hxin : ∃ u : {x : V // P x}, u.1 = z ∧ (u = x ∨ u = y) :=
        (Sym2.mem_iff.mp hmem).elim (fun h ↦ ⟨x, h.symm, Or.inl rfl⟩)
          (fun h ↦ ⟨y, h.symm, Or.inr rfl⟩)
      obtain ⟨u, huz, huxy⟩ := hxin
      obtain ⟨v, hvR⟩ := (hR_cover u).mp (huz ▸ hzB)
      have huv_eq : s(u, v) = s(x, y) := by
        rcases huxy with rfl | rfl
        · rw [hM'.eq_of_mem_left (hRM' hvR) hfM]
        · rw [hM'.eq_of_mem_left (hRM' hvR) (Sym2.eq_swap ▸ hfM), Sym2.eq_swap]
      exact (hfnotR (huv_eq ▸ hvR)).elim
  · have hzP : P z := by_contra fun hn ↦ hzB (hPB z hn)
    let z₀ : {x : V // P x} := ⟨z, hzP⟩
    obtain ⟨w₀, hw₀M, hw₀_uniq⟩ := hM'.2 z₀
    have hnotR : s(z₀, w₀) ∉ R := fun hR ↦ hzB ((hR_cover z₀).mpr ⟨w₀, hR⟩)
    refine ⟨w₀.1, Or.inl ⟨s(z₀, w₀), ⟨hw₀M, hnotR⟩, rfl⟩, fun w' hw' ↦ hw'.elim ?_ ?_⟩
    · rintro ⟨f, ⟨hfM, _⟩, hfe⟩
      induction f using Sym2.inductionOn with
      | _ x y =>
        rcases Sym2.eq_iff.mp hfe with ⟨hxz, hyw⟩ | ⟨hxw, hyz⟩
        · exact hyw ▸ congrArg Subtype.val (hw₀_uniq y ((Subtype.ext hxz : x = z₀) ▸ hfM))
        · exact hxw ▸ congrArg Subtype.val (hw₀_uniq x
            ((Subtype.ext hyz : y = z₀) ▸ (by simpa [Sym2.eq_swap] using hfM : s(y, x) ∈ M')))
    · intro hwA; exact (hzB (hA_dom _ hwA z (Sym2.mem_mk_left z w'))).elim

/-- Orient a simple cycle `C` containing `s(a, b)` as a closed cycle walk starting with the directed
edge `a → b`. -/
lemma walk_cycle_orient_first_edge {G : SimpleGraph V} {C : SimpleCycle G}
    {a b : V} (hab_mem : s(a, b) ∈ C.edges) :
    ∃ (c : G.Walk a a) (hc : c.IsCycle) (hax : G.Adj a b) (rest : G.Walk b a),
      c = Walk.cons hax rest ∧ SimpleCycle.ofWalk c hc = C := by
  classical
  obtain ⟨u, w, hw, rfl⟩ := C.exists_ofWalk_eq
  have ha_supp : a ∈ w.support := w.fst_mem_support_of_mem_edges
    ((SimpleCycle.mem_edges_ofWalk_iff w hw s(a, b)).mp hab_mem)
  generalize hw'_eq : w.rotate a ha_supp = w'
  have hw' : w'.IsCycle := hw'_eq ▸ hw.rotate ha_supp
  have hCw' : SimpleCycle.ofWalk w' hw' = SimpleCycle.ofWalk w hw := by
    subst hw'_eq; exact SimpleCycle.ofWalk_rotate w hw ha_supp
  cases w' with
  | nil => exact (hw'.ne_nil rfl).elim
  | @cons _ y _ hay q =>
    by_cases hyb : y = b
    · subst hyb; exact ⟨Walk.cons hay q, hw', hay, q, rfl, hCw'⟩
    · have hex : ∃ (z : V) (h : G.Adj a z) (r : G.Walk z y), q.reverse = Walk.cons h r := by
        cases hr : q.reverse with
        | nil => exact (hay.ne rfl).elim
        | cons h r => exact ⟨_, h, r, rfl⟩
      obtain ⟨z, haz, r, hqrev⟩ := hex
      have hrev_eq : (Walk.cons hay q).reverse =
          Walk.cons haz (r.append (Walk.cons hay.symm Walk.nil)) := by
        rw [Walk.reverse_cons, hqrev, Walk.cons_append]
      have hrev_cyc : ((Walk.cons hay q).reverse).IsCycle := hw'.reverse
      have hmem_z : s(a, z) ∈ (SimpleCycle.ofWalk (Walk.cons hay q) hw').edges := by
        rw [SimpleCycle.mem_edges_ofWalk_iff, ← List.mem_reverse, ← Walk.edges_reverse, hrev_eq]
        simp
      have hmem_y : s(a, y) ∈ (SimpleCycle.ofWalk (Walk.cons hay q) hw').edges := by
        rw [SimpleCycle.mem_edges_ofWalk_iff]; simp
      have hne_yz : y ≠ z := fun heq ↦ by
        have htrail := hrev_cyc.isTrail; rw [hrev_eq, Walk.isTrail_cons] at htrail
        have hm : s(z, a) ∈ (r.append (Walk.cons hay.symm Walk.nil)).edges := by
          rw [Walk.edges_append, List.mem_append]; right; simp [heq, Sym2.eq_swap]
        exact htrail.2 (Sym2.eq_swap ▸ hm)
      have hne_syz : s(a, y) ≠ s(a, z) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun h1 ↦ hne_yz h1.2) (fun h1 ↦ (haz.ne h1.1).elim)
      have ha_mem : a ∈ cycleVerts (SimpleCycle.ofWalk (Walk.cons hay q) hw') :=
        ⟨s(a, b), hCw' ▸ hab_mem, Sym2.mem_mk_left a b⟩
      have hinc := (SimpleCycle.ofWalk (Walk.cons hay q) hw').card_edges_incident_of_mem ha_mem
      have hpair : ({s(a, y), s(a, z)} : Finset (Sym2 V)) =
          (SimpleCycle.ofWalk (Walk.cons hay q) hw').edges.filter (fun e ↦ a ∈ e) := by
        refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_)
          (by rw [hinc, Finset.card_pair hne_syz])
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hmem_y, Sym2.mem_mk_left a y⟩
        · exact Finset.mem_filter.mpr ⟨hmem_z, Sym2.mem_mk_left a z⟩
      have hmem_ab : s(a, b) ∈ ({s(a, y), s(a, z)} : Finset (Sym2 V)) := by
        rw [hpair, Finset.mem_filter]; exact ⟨hCw' ▸ hab_mem, Sym2.mem_mk_left a b⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_ab
      have hzb : z = b := by
        rcases hmem_ab with h1 | h2
        · exfalso; exact (Sym2.eq_iff.mp h1).elim (fun h' ↦ hyb h'.2.symm)
            (fun h' ↦ hay.ne h'.1)
        · exact (Sym2.eq_iff.mp h2).elim (fun h' ↦ h'.2.symm) (fun h' ↦ (haz.ne h'.1).elim)
      subst hzb
      have hc_cyc : (Walk.cons haz (r.append (Walk.cons hay.symm Walk.nil))).IsCycle :=
        hrev_eq ▸ hrev_cyc
      refine ⟨Walk.cons haz (r.append (Walk.cons hay.symm Walk.nil)), hc_cyc, haz,
        r.append (Walk.cons hay.symm Walk.nil), rfl, ?_⟩
      apply SimpleCycle.ext; ext e; simp only [SimpleCycle.mem_edges_ofWalk_iff]
      rw [← hrev_eq, Walk.edges_reverse, List.mem_reverse, ← SimpleCycle.mem_edges_ofWalk_iff _ hw',
        hCw', SimpleCycle.mem_edges_ofWalk_iff]

/-- A closed walk of length at least 3 with nodup tail support is a cycle. -/
lemma isCycle_of_tail_nodup_three_le {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hnd : c.support.tail.Nodup) (h3 : 3 ≤ c.length) : c.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, h3⟩
  cases c with
  | nil => simp at h3
  | cons _ _ => simpa [Walk.isPath_def] using hnd

/-- Every vertex in a walk's support is either the starting vertex or incident to an edge of the
walk. -/
lemma walk_mem_support_eq_start_or_incident {G : SimpleGraph V} {r s : V} (q : G.Walk r s)
    {z : V} (hz : z ∈ q.support) : z = r ∨ ∃ e ∈ q.edges, z ∈ e := by
  induction q with
  | nil => left; simpa using hz
  | @cons r₁ s₁ _ _ q₁ ih =>
    rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hz) with hzr | hq
    · exact Or.inl hzr
    · rcases ih hq with hzs | ⟨e, he, hze⟩
      · exact Or.inr ⟨s(r₁, s₁), by simp, hzs ▸ Sym2.mem_mk_right _ _⟩
      · exact Or.inr ⟨e, by simp [he], hze⟩

/-- Lift a walk in `G` whose support satisfies `P` to a walk in any graph `H` on `{x // P x}`
preserving `G`-edges. -/
def liftWalkSubtype {G : SimpleGraph V} {P : V → Prop} {H : SimpleGraph {x : V // P x}}
    (hadj : ∀ x y : {x : V // P x}, G.Adj x.1 y.1 → H.Adj x y) :
    ∀ {a b : V} (p : G.Walk a b) (ha : P a) (hb : P b), (∀ v ∈ p.support, P v) →
      H.Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := m) h q, ha, hb, hp =>
    have hm : P m := hp m (by simp)
    Walk.cons (hadj ⟨_, ha⟩ ⟨m, hm⟩ h)
      (liftWalkSubtype hadj q hm hb fun v hv ↦ hp v (by simp [hv]))

/-- Mapping `Subtype.val` over the support of `liftWalkSubtype` recovers the original support. -/
lemma support_liftWalkSubtype {G : SimpleGraph V} {P : V → Prop} {H : SimpleGraph {x : V // P x}}
    (hadj : ∀ x y : {x : V // P x}, G.Adj x.1 y.1 → H.Adj x y)
    {a b : V} (p : G.Walk a b) (ha : P a) (hb : P b) (hp : ∀ v ∈ p.support, P v) :
    (liftWalkSubtype hadj p ha hb hp).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftWalkSubtype, ih]

/-- Mapping `Sym2.map Subtype.val` over the edges of `liftWalkSubtype` recovers the original
edge list. -/
lemma edges_liftWalkSubtype {G : SimpleGraph V} {P : V → Prop} {H : SimpleGraph {x : V // P x}}
    (hadj : ∀ x y : {x : V // P x}, G.Adj x.1 y.1 → H.Adj x y)
    {a b : V} (p : G.Walk a b) (ha : P a) (hb : P b) (hp : ∀ v ∈ p.support, P v) :
    (liftWalkSubtype hadj p ha hb hp).edges.map (Sym2.map Subtype.val) = p.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftWalkSubtype, ih]

/-- At any vertex `v` of a cubic graph with `N(v) = {a, b, c}` lying on a simple cycle `C`,
exactly two of the three incident edges `{va, vb, vc}` belong to `C.edges`. -/
lemma incident_cycle_edges_two_of_cubic {G : SimpleGraph V} (hG : IsCubic G)
    {C : SimpleCycle G} {v a b c : V} (hN : G.neighborSet v = {a, b, c})
    (hv : v ∈ cycleVerts C) :
    (s(v, a) ∈ C.edges ∧ s(v, b) ∈ C.edges ∧ s(v, c) ∉ C.edges) ∨
      (s(v, a) ∈ C.edges ∧ s(v, c) ∈ C.edges ∧ s(v, b) ∉ C.edges) ∨
      (s(v, b) ∈ C.edges ∧ s(v, c) ∈ C.edges ∧ s(v, a) ∉ C.edges) := by
  classical
  have hinc := C.card_edges_incident_of_mem hv
  have hva : G.Adj v a := by rw [← mem_neighborSet, hN]; simp
  have hvb : G.Adj v b := by rw [← mem_neighborSet, hN]; simp
  have hne : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    have henc := hG v; rw [hN] at henc
    have h2le : ∀ x y : V, ({x, y} : Set V).encard ≤ 2 := fun x y ↦
      (Set.encard_insert_le {y} x).trans (by rw [Set.encard_singleton]; norm_num)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h; have h2 := h2le a c
      rw [show ({a, a, c} : Set V) = {a, c} by ext x; simp] at henc; rw [henc] at h2; norm_num at h2
    · subst h; have h2 := h2le a b
      rw [show ({a, b, a} : Set V) = {a, b} by ext x; simp [or_comm]] at henc
      rw [henc] at h2; norm_num at h2
    · subst h; have h2 := h2le a b
      rw [show ({a, b, b} : Set V) = {a, b} by ext x; simp] at henc; rw [henc] at h2; norm_num at h2
  have hsub : C.edges.filter (fun e ↦ v ∈ e) ⊆ {s(v, a), s(v, b), s(v, c)} := fun e he ↦ by
    obtain ⟨heC, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have hw : w ∈ G.neighborSet v := C.edges_subset_edgeSet heC; rw [hN] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hw with rfl | rfl | rfl <;> tauto
  have hne_s : ∀ {x y : V}, G.Adj v x → x ≠ y → s(v, x) ≠ s(v, y) := fun hx hxy h ↦
    (Sym2.eq_iff.mp h).elim (fun h' ↦ hxy h'.2) (fun h' ↦ hx.ne h'.2.symm)
  have hle1 : ∀ e₀ : Sym2 V, (∀ e ∈ C.edges.filter (fun e ↦ v ∈ e), e = e₀) → False :=
    fun e₀ h ↦ by
      have hcard := Finset.card_le_card (show C.edges.filter (fun e ↦ v ∈ e) ⊆ {e₀} from
        fun e he ↦ Finset.mem_singleton.mpr (h e he))
      simp [hinc] at hcard
  have hcontra : ∀ {x : V}, (s(v, a) ∉ C.edges ∨ x = a) → (s(v, b) ∉ C.edges ∨ x = b) →
      (s(v, c) ∉ C.edges ∨ x = c) → False := fun {x} hxa hxb hxc ↦
    hle1 s(v, x) fun e he ↦ by
      have hm := hsub he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hxa.elim (fun h ↦ (h (Finset.mem_filter.mp he).1).elim) (· ▸ rfl)
      · exact hxb.elim (fun h ↦ (h (Finset.mem_filter.mp he).1).elim) (· ▸ rfl)
      · exact hxc.elim (fun h ↦ (h (Finset.mem_filter.mp he).1).elim) (· ▸ rfl)
  by_cases ha : s(v, a) ∈ C.edges <;> by_cases hb : s(v, b) ∈ C.edges <;>
    by_cases hc : s(v, c) ∈ C.edges
  · have hsup : ({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 V)) ⊆
        C.edges.filter (fun e ↦ v ∈ e) := fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨by assumption, Sym2.mem_mk_left _ _⟩
    have hcard3 : ({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 V)).card = 3 := by
      simp [hne_s hva hne.1, hne_s hva hne.2.1, hne_s hvb hne.2.2]
    have := Finset.card_le_card hsup; omega
  · exact Or.inl ⟨ha, hb, hc⟩
  · exact Or.inr (Or.inl ⟨ha, hc, hb⟩)
  · exact (hcontra (Or.inr rfl) (Or.inl hb) (Or.inl hc)).elim
  · exact Or.inr (Or.inr ⟨hb, hc, ha⟩)
  · exact (hcontra (Or.inl ha) (Or.inr rfl) (Or.inl hc)).elim
  · exact (hcontra (Or.inl ha) (Or.inl hb) (Or.inr rfl)).elim
  · exact (hcontra (x := a) (Or.inl ha) (Or.inl hb) (Or.inl hc)).elim

/-- If edges `e` and `f` share endpoints with a connecting edge `g`, then the line-graph extended
distance between `e` and `f` is at most 2. -/
lemma lineGraph_edist_le_two_of_adj_shared {G : SimpleGraph V} {e f g : Sym2 V}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hg : g ∈ G.edgeSet)
    (a b : V) (hae : a ∈ e) (hag : a ∈ g) (hbg : b ∈ g) (hbf : b ∈ f) :
    G.lineGraph.edist ⟨e, he⟩ ⟨f, hf⟩ ≤ 2 := by
  by_cases heg : (⟨e, he⟩ : G.edgeSet) = ⟨g, hg⟩
  · rw [heg]
    by_cases hgf : (⟨g, hg⟩ : G.edgeSet) = ⟨f, hf⟩
    · rw [hgf, edist_self]; exact bot_le
    · have h2 : G.lineGraph.Adj ⟨g, hg⟩ ⟨f, hf⟩ :=
        lineGraph_adj_iff_exists.mpr ⟨hgf, b, hbg, hbf⟩
      exact (le_of_eq (edist_eq_one_iff_adj.mpr h2)).trans (by norm_num)
  · by_cases hgf : (⟨g, hg⟩ : G.edgeSet) = ⟨f, hf⟩
    · rw [← hgf]
      have h1 : G.lineGraph.Adj ⟨e, he⟩ ⟨g, hg⟩ :=
        lineGraph_adj_iff_exists.mpr ⟨heg, a, hae, hag⟩
      exact (le_of_eq (edist_eq_one_iff_adj.mpr h1)).trans (by norm_num)
    · have h1 : G.lineGraph.Adj ⟨e, he⟩ ⟨g, hg⟩ :=
        lineGraph_adj_iff_exists.mpr ⟨heg, a, hae, hag⟩
      have h2 : G.lineGraph.Adj ⟨g, hg⟩ ⟨f, hf⟩ :=
        lineGraph_adj_iff_exists.mpr ⟨hgf, b, hbg, hbf⟩
      let hw : G.lineGraph.Walk ⟨e, he⟩ ⟨f, hf⟩ := Walk.cons h1 (Walk.cons h2 Walk.nil)
      exact (G.lineGraph.edist_le hw).trans (by simp [hw])

/-- Lift an entire disjoint circuit collection `𝒟` avoiding `{x | ¬ P x}` to a disjoint circuit
collection `𝒟'` in any graph `H` on `{x // P x}` preserving `G`-edges. -/
lemma disjointCircuitCollection_lift_subtype {G : SimpleGraph V} {P : V → Prop}
    {H : SimpleGraph {x : V // P x}}
    (hadj : ∀ x y : {x : V // P x}, G.Adj x.1 y.1 → H.Adj x y)
    {𝒟 : Set (SimpleCycle G)} (h𝒟 : IsDisjointCircuitCollection G 𝒟)
    (havoid : ∀ C ∈ 𝒟, ∀ x ∈ cycleVerts C, P x) :
    ∃ (lift : ∀ C : SimpleCycle G, C ∈ 𝒟 → SimpleCycle H),
      IsDisjointCircuitCollection H {C' | ∃ (C : SimpleCycle G) (hC : C ∈ 𝒟), C' = lift C hC} ∧
      (∀ (C : SimpleCycle G) (hC : C ∈ 𝒟) (g : Sym2 {x : V // P x}),
        g ∈ (lift C hC).edges ↔ ∃ f ∈ C.edges, Sym2.map Subtype.val g = f) ∧
      (∀ (C : SimpleCycle G) (hC : C ∈ 𝒟) (x : {x : V // P x}),
        x ∈ cycleVerts (lift C hC) ↔ x.1 ∈ cycleVerts C) := by
  classical
  let lift : ∀ C : SimpleCycle G, C ∈ 𝒟 → SimpleCycle H := fun C hC ↦
    (cycle_lift_subtype hadj C (havoid C hC)).choose
  have hspec : ∀ (C : SimpleCycle G) (hC : C ∈ 𝒟),
      (∀ g, g ∈ (lift C hC).edges ↔ ∃ f ∈ C.edges, Sym2.map Subtype.val g = f) ∧
      (∀ x, x ∈ cycleVerts (lift C hC) ↔ x.1 ∈ cycleVerts C) := fun C hC ↦
    (cycle_lift_subtype hadj C (havoid C hC)).choose_spec
  refine ⟨lift, ?_, fun C hC ↦ (hspec C hC).1, fun C hC ↦ (hspec C hC).2⟩
  rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩ hne
  have hneD : D₁ ≠ D₂ := fun h ↦ by subst h; exact hne rfl
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  exact Set.disjoint_left.mp (h𝒟 hD₁ hD₂ hneD)
    ((hspec D₁ hD₁).2 x |>.mp hx₁) ((hspec D₂ hD₂).2 x |>.mp hx₂)

private lemma sym2_val_eq_mk_iff {P : V → Prop} {x y : {z : V // P z}} {a b : V} :
    Sym2.map Subtype.val s(x, y) = s(a, b) ↔ (x.1 = a ∧ y.1 = b) ∨ (x.1 = b ∧ y.1 = a) := by
  simp

end SharedOpsHelpers

/-! ### 2. Cubicity of Edge-Smoothing and Cyclic 3-Edge-Connectivity -/

section EdgeReduceConnectivity

variable {V : Type*}

private lemma encard_three_replace_local {G : SimpleGraph V} (hG : IsCubic G) {P : V → Prop}
    {H : SimpleGraph {x : V // P x}} (x : {x : V // P x}) {a b : V} (ha : ¬ P a) (hb : P b)
    (ha_in : a ∈ G.neighborSet x.1) (hb_out : b ∉ G.neighborSet x.1)
    (hH_iff : ∀ y : {x : V // P x}, H.Adj x y ↔ G.Adj x.1 y.1 ∨ y.1 = b)
    (hG_keep : ∀ y : V, G.Adj x.1 y → y ≠ a → P y) :
    (H.neighborSet x).encard = 3 := by
  have hfin : (G.neighborSet x.1).Finite := hG.neighborSet_finite x.1
  have hnc : (G.neighborSet x.1).ncard = 3 := hG.ncard_neighborSet x.1
  have h1 : (G.neighborSet x.1 \ {a}).ncard + 1 = 3 := by
    rw [← hnc]; exact Set.ncard_sdiff_singleton_add_one ha_in hfin
  have h2 : (insert b (G.neighborSet x.1 \ {a})).ncard = 3 := by
    have hnot : b ∉ G.neighborSet x.1 \ {a} := fun h ↦ hb_out h.1
    rw [Set.ncard_insert_of_notMem hnot (hfin.subset Set.sdiff_subset)]; omega
  have ht3 : (insert b (G.neighborSet x.1 \ {a})).encard = 3 := by
    rw [← ((hfin.subset Set.sdiff_subset).insert b).cast_ncard_eq, h2]; rfl
  have himg : Subtype.val '' H.neighborSet x = insert b (G.neighborSet x.1 \ {a}) := by
    ext y; simp only [Set.mem_image, mem_neighborSet, hH_iff, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hzP, hg | hzb, rfl⟩
      · exact Or.inr ⟨hg, fun hza ↦ ha (hza ▸ hzP)⟩
      · exact Or.inl hzb
    · rintro (hyb | ⟨hg, hne⟩)
      · exact ⟨b, hb, Or.inr rfl, hyb.symm⟩
      · exact ⟨y, hG_keep y hg hne, Or.inl hg, rfl⟩
  rw [← Subtype.val_injective.encard_image, himg]; exact ht3

/-- Deleting an edge `uv` (with `N(u) = {v, a₁, a₂}` and `N(v) = {u, b₁, b₂}`) and smoothing `u`
and `v` — realized as `edgeReduce G u v a₁ a₂ b₁ b₂` — preserves cubicity in a finite cubic
cyclically 5-edge-connected graph. -/
theorem smoothEdge_isCubic [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {u v a₁ a₂ b₁ b₂ : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, a₁, a₂}) (hNv : G.neighborSet v = {u, b₁, b₂}) :
    IsCubic (edgeReduce G u v a₁ a₂ b₁ b₂) := by
  obtain ⟨⟨_, hua₁, hub₁, hua₂, hub₂, hva₁, hvb₁, hva₂, hvb₂, ha₁b₁, ha₁₂, ha₁b₂, ha₂b₁, hb₁₂,
      ha₂b₂⟩, ⟨_, hna_a₁₂, _, _, hna_b₁₂, _⟩⟩ :=
    hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have hua₁_adj : G.Adj u a₁ := by rw [← mem_neighborSet, hNu]; simp
  have hua₂_adj : G.Adj u a₂ := by rw [← mem_neighborSet, hNu]; simp
  have hvb₁_adj : G.Adj v b₁ := by rw [← mem_neighborSet, hNv]; simp
  have hvb₂_adj : G.Adj v b₂ := by rw [← mem_neighborSet, hNv]; simp
  have hu_mem : ∀ {p : V}, G.Adj p u → p = v ∨ p = a₁ ∨ p = a₂ := fun {p} hp ↦ by
    have hpN : p ∈ G.neighborSet u := hp.symm; rw [hNu] at hpN; simpa using hpN
  have hv_mem : ∀ {p : V}, G.Adj p v → p = u ∨ p = b₁ ∨ p = b₂ := fun {p} hp ↦ by
    have hpN : p ∈ G.neighborSet v := hp.symm; rw [hNv] at hpN; simpa using hpN
  have hstep : ∀ (x : {x : V // x ≠ u ∧ x ≠ v}) {del ins : V},
      (del = u ∨ del = v) → (ins ≠ u ∧ ins ≠ v) → G.Adj x.1 del → ¬ G.Adj x.1 ins →
      (∀ y : V, G.Adj x.1 y → y ≠ del → y ≠ u ∧ y ≠ v) →
      (∀ y : {x : V // x ≠ u ∧ x ≠ v}, (edgeReduce G u v a₁ a₂ b₁ b₂).Adj x y ↔
        G.Adj x.1 y.1 ∨ y.1 = ins) →
      ((edgeReduce G u v a₁ a₂ b₁ b₂).neighborSet x).encard = 3 :=
    fun x {del ins} hdel hins hadj hna hkeep hiff ↦
      encard_three_replace_local hG x (a := del) (b := ins)
        (fun h ↦ hdel.elim (fun hd ↦ h.1 hd) (fun hd ↦ h.2 hd)) hins hadj hna hiff hkeep
  intro x
  by_cases hxa₁ : x.1 = a₁
  · refine hstep x (del := u) (ins := a₂) (Or.inl rfl) ⟨hua₂.symm, hva₂.symm⟩
      (hxa₁ ▸ hua₁_adj.symm) (hxa₁ ▸ hna_a₁₂) (fun y hy hyu ↦ ⟨hyu, fun hyv ↦ by
        rcases hv_mem (hxa₁ ▸ hyv ▸ hy) with h1 | h1 | h1
        · exact hua₁ h1.symm
        · exact ha₁b₁ h1
        · exact ha₁b₂ h1⟩) fun y ↦ ?_
    simp only [edgeReduce_adj, hxa₁]
    refine ⟨fun h ↦ h.elim Or.inl fun ⟨_, h⟩ ↦ Or.inr ?_,
      fun h ↦ h.elim Or.inl fun hy ↦ Or.inr ⟨hy ▸ ha₁₂, Or.inl ⟨trivial, hy⟩⟩⟩
    rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · rfl
    · exact (ha₁₂ h1).elim
    · exact (ha₁b₁ h1).elim
    · exact (ha₁b₂ h1).elim
  · by_cases hxa₂ : x.1 = a₂
    · refine hstep x (del := u) (ins := a₁) (Or.inl rfl) ⟨hua₁.symm, hva₁.symm⟩
        (hxa₂ ▸ hua₂_adj.symm) (hxa₂ ▸ fun h ↦ hna_a₁₂ h.symm) (fun y hy hyu ↦ ⟨hyu, fun hyv ↦ by
          rcases hv_mem (hxa₂ ▸ hyv ▸ hy) with h1 | h1 | h1
          · exact hua₂ h1.symm
          · exact ha₂b₁ h1.symm
          · exact ha₂b₂ h1⟩) fun y ↦ ?_
      simp only [edgeReduce_adj, hxa₂]
      refine ⟨fun h ↦ h.elim Or.inl fun ⟨_, h⟩ ↦ Or.inr ?_,
        fun h ↦ h.elim Or.inl fun hy ↦ Or.inr ⟨hy ▸ ha₁₂.symm, Or.inr (Or.inl ⟨trivial, hy⟩)⟩⟩
      rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (ha₁₂ h1.symm).elim
      · rfl
      · exact (ha₂b₁ h1.symm).elim
      · exact (ha₂b₂ h1).elim
    · by_cases hxb₁ : x.1 = b₁
      · refine hstep x (del := v) (ins := b₂) (Or.inr rfl) ⟨hub₂.symm, hvb₂.symm⟩
          (hxb₁ ▸ hvb₁_adj.symm) (hxb₁ ▸ hna_b₁₂) (fun y hy hyv ↦ ⟨fun hyu ↦ by
            rcases hu_mem (hxb₁ ▸ hyu ▸ hy) with h1 | h1 | h1
            · exact hvb₁ h1.symm
            · exact ha₁b₁ h1.symm
            · exact ha₂b₁ h1, hyv⟩) fun y ↦ ?_
        simp only [edgeReduce_adj, hxb₁]
        refine ⟨fun h ↦ h.elim Or.inl fun ⟨_, h⟩ ↦ Or.inr ?_,
          fun h ↦ h.elim Or.inl fun hy ↦
            Or.inr ⟨hy ▸ hb₁₂, Or.inr (Or.inr (Or.inl ⟨trivial, hy⟩))⟩⟩
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact (ha₁b₁ h1.symm).elim
        · exact (ha₂b₁ h1).elim
        · rfl
        · exact (hb₁₂ h1).elim
      · by_cases hxb₂ : x.1 = b₂
        · refine hstep x (del := v) (ins := b₁) (Or.inr rfl) ⟨hub₁.symm, hvb₁.symm⟩
            (hxb₂ ▸ hvb₂_adj.symm) (hxb₂ ▸ fun h ↦ hna_b₁₂ h.symm) (fun y hy hyv ↦ ⟨fun hyu ↦ by
              rcases hu_mem (hxb₂ ▸ hyu ▸ hy) with h1 | h1 | h1
              · exact hvb₂ h1.symm
              · exact ha₁b₂ h1.symm
              · exact ha₂b₂ h1.symm, hyv⟩) fun y ↦ ?_
          simp only [edgeReduce_adj, hxb₂]
          refine ⟨fun h ↦ h.elim Or.inl fun ⟨_, h⟩ ↦ Or.inr ?_,
            fun h ↦ h.elim Or.inl fun hy ↦
              Or.inr ⟨hy ▸ hb₁₂.symm, Or.inr (Or.inr (Or.inr ⟨trivial, hy⟩))⟩⟩
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact (ha₁b₂ h1.symm).elim
          · exact (ha₂b₂ h1.symm).elim
          · exact (hb₁₂ h1.symm).elim
          · rfl
        · have himg : Subtype.val '' (edgeReduce G u v a₁ a₂ b₁ b₂).neighborSet x =
              G.neighborSet x.1 := by
            ext y; simp only [Set.mem_image, mem_neighborSet, edgeReduce_adj, Subtype.exists]
            refine ⟨?_, fun hy ↦ ⟨y, ⟨fun hyu ↦ ?_, fun hyv ↦ ?_⟩, Or.inl hy, rfl⟩⟩
            · rintro ⟨z, _, hg | ⟨_, h⟩, rfl⟩
              · exact hg
              · exfalso
                rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hxa₁ h1
                · exact hxa₂ h1
                · exact hxb₁ h1
                · exact hxb₂ h1
            · subst hyu; rcases hu_mem hy with h1 | h1 | h1
              · exact x.2.2 h1
              · exact hxa₁ h1
              · exact hxa₂ h1
            · subst hyv; rcases hv_mem hy with h1 | h1 | h1
              · exact x.2.1 h1
              · exact hxb₁ h1
              · exact hxb₂ h1
          rw [← Subtype.val_injective.encard_image, himg]; exact hG x.1

/-- Any cubic supergraph of `G - {u, v}` obtained from a finite cubic cyclically 5-edge-connected
graph `G` by deleting the endpoints of an edge `uv` and adding edges among remaining vertices is
cyclically 3-edge-connected. -/
theorem cubic_supergraph_delete_edge_isCyclicallyEdgeConnected_three [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5)
    {u v a₁ a₂ b₁ b₂ : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, a₁, a₂}) (hNv : G.neighborSet v = {u, b₁, b₂})
    {H : SimpleGraph {x : V // x ≠ u ∧ x ≠ v}} (hHcub : IsCubic H)
    (hsub : ∀ x y : {x : V // x ≠ u ∧ x ≠ v}, G.Adj x.1 y.1 → H.Adj x y) :
    IsCyclicallyEdgeConnected H 3 := by
  classical
  obtain ⟨⟨huv_ne, hua₁, _, _, _, hva₁, _, _, _, _, _, _, _, _, _⟩, _⟩ :=
    hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have : Nonempty {x : V // x ≠ u ∧ x ≠ v} := ⟨⟨a₁, hua₁.symm, hva₁.symm⟩⟩
  have hcardH : Fintype.card {x : V // x ≠ u ∧ x ≠ v} + 2 = Fintype.card V :=
    edgeReduce_card huv_ne
  have hno_small_G : ∀ S : Set V, 3 ≤ S.ncard → 3 ≤ Sᶜ.ncard → 5 ≤ (edgeCut G S).ncard :=
    fun S hS3 hSc3 ↦ by
      by_contra! hlt
      by_cases h4eq : (edgeCut G S).ncard = 4
      · rcases hG.card_eq_two_of_ncard_edgeCut_eq_four_of_cyc5 h5 h4eq with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
          omega
      · have hle3 : (edgeCut G S).ncard ≤ 3 := by omega
        have hcyc : IsCyclicEdgeCut G S :=
          ⟨hG.not_isAcyclic_induce_of_three_le_card_edgeCut_le_three hS3 hle3,
           hG.not_isAcyclic_induce_of_three_le_card_edgeCut_le_three hSc3 (by rwa [edgeCut_compl])⟩
        have := h5.le_ncard_edgeCut_of_isCyclicEdgeCut hcyc; omega
  rw [hHcub.isCyclicallyEdgeConnected_three_iff]
  intro T ⟨hT1, hT2⟩
  have h3T : ∀ S : Set {x : V // x ≠ u ∧ x ≠ v}, ¬ (H.induce S).IsAcyclic → 3 ≤ S.ncard :=
    fun S hna ↦ by
      rw [IsAcyclic] at hna; push Not at hna
      obtain ⟨w₀, c, hc⟩ := hna
      have hlen := hc.three_le_length
      have hle : c.support.tail.length ≤ Fintype.card S := hc.support_nodup.length_le_card
      rw [Set.fintypeCard_eq_ncard, List.length_tail, c.length_support] at hle; omega
  have hT3 : 3 ≤ T.ncard := h3T T hT1
  have hTc3 : 3 ≤ Tᶜ.ncard := h3T Tᶜ hT2
  by_contra! hlt
  have hcut2 : (edgeCut H T).ncard ≤ 2 := by omega
  let S0 : Set V := Subtype.val '' T
  let S1 : Set V := S0 ∪ {u, v}
  have hu0 : u ∉ S0 := fun ⟨x, _, hx⟩ ↦ x.2.1 hx
  have hv0 : v ∉ S0 := fun ⟨x, _, hx⟩ ↦ x.2.2 hx
  have hS0 : ∀ x : {z : V // z ≠ u ∧ z ≠ v}, x.1 ∈ S0 ↔ x ∈ T := fun x ↦
    ⟨fun ⟨y, hyT, hyx⟩ ↦ (Subtype.ext hyx : y = x) ▸ hyT, fun hxT ↦ ⟨x, hxT, rfl⟩⟩
  have hS1 : ∀ x : {z : V // z ≠ u ∧ z ≠ v}, x.1 ∈ S1 ↔ x ∈ T := fun x ↦ by
    simp only [S1, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, hS0 x]
    exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim (fun h1 ↦ (x.2.1 h1).elim) (fun h2 ↦ (x.2.2 h2).elim),
      Or.inl⟩
  have hS0_card : S0.ncard = T.ncard := Set.ncard_image_of_injective T Subtype.val_injective
  have hS1_card : S1.ncard = T.ncard + 2 := by
    have hdisj : Disjoint S0 {u, v} := Set.disjoint_left.mpr fun x hx h ↦
      h.elim (fun h1 ↦ hu0 (h1 ▸ hx)) (fun h2 ↦ hv0 (h2 ▸ hx))
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hS0_card, Set.ncard_pair huv_ne]
  have hsumT := ncard_add_ncard_compl T
  have h5_0 : 5 ≤ (edgeCut G S0).ncard :=
    hno_small_G S0 (by omega) (by have := ncard_add_ncard_compl S0; omega)
  have h5_1 : 5 ≤ (edgeCut G S1).ncard :=
    hno_small_G S1 (by omega) (by have := ncard_add_ncard_compl S1; omega)
  let oldG : Set V → Set (Sym2 V) := fun S ↦ {e ∈ edgeCut G S | ∀ p ∈ e, p ≠ u ∧ p ≠ v}
  let brG : Set V → Set (Sym2 V) := fun S ↦ {e ∈ edgeCut G S | ∃ p ∈ e, p = u ∨ p = v}
  have hsplit : ∀ S : Set V, (edgeCut G S).ncard = (oldG S).ncard + (brG S).ncard := fun S ↦ by
    have hun : edgeCut G S = oldG S ∪ brG S := by
      ext e; simp only [Set.mem_union, oldG, brG, Set.mem_ofPred_eq]
      refine ⟨fun he ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      by_cases hbr : ∃ p ∈ e, p = u ∨ p = v
      · exact Or.inr ⟨he, hbr⟩
      · left; refine ⟨he, fun p hp ↦ ⟨fun h1 ↦ hbr ⟨p, hp, Or.inl h1⟩,
          fun h2 ↦ hbr ⟨p, hp, Or.inr h2⟩⟩⟩
    have hdj : Disjoint (oldG S) (brG S) :=
      Set.disjoint_left.mpr fun _ h1 ⟨_, p, hp, hpu⟩ ↦
        hpu.elim (h1.2 p hp).1 (h1.2 p hp).2
    rw [hun, Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _)]
  have hold_le : ∀ S : Set V, (∀ x : {z : V // z ≠ u ∧ z ≠ v}, x.1 ∈ S ↔ x ∈ T) →
      (oldG S).ncard ≤ 2 := fun S hTS ↦ by
    have hsubE : oldG S ⊆ Sym2.map Subtype.val '' edgeCut H T := fun e he ↦ by
      induction e using Sym2.inductionOn with
      | _ a b =>
        have ha : a ≠ u ∧ a ≠ v := he.2 a (Sym2.mem_mk_left a b)
        have hb : b ≠ u ∧ b ≠ v := he.2 b (Sym2.mem_mk_right a b)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨hsub ⟨a, ha⟩ ⟨b, hb⟩ he.1.1, ?_⟩, rfl⟩
        rw [Sym2.crosses_mk_iff, ← hTS ⟨a, ha⟩, ← hTS ⟨b, hb⟩]
        exact Sym2.crosses_mk_iff.mp he.1.2
    have h1 := Set.ncard_le_ncard hsubE ((Set.toFinite _).image _)
    have h2 := Set.ncard_image_le (Set.toFinite (edgeCut H T)) (f := Sym2.map Subtype.val)
    omega
  have hbr_disj : Disjoint (brG S0) (brG S1) := Set.disjoint_left.mpr fun e he0 he1 ↦ by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hcr0 := Sym2.crosses_mk_iff.mp he0.1.2
      have hcr1 := Sym2.crosses_mk_iff.mp he1.1.2
      obtain ⟨p, hp, hpu⟩ := he0.2
      rcases Sym2.mem_iff.mp hp with hpa | hpb
      · have hauv : a = u ∨ a = v := hpa ▸ hpu
        have ha0 : a ∉ S0 := hauv.elim (· ▸ hu0) (· ▸ hv0)
        have ha1 : a ∈ S1 := hauv.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
        have hb0 : b ∈ S0 := hcr0.elim (fun h ↦ (ha0 h.1).elim) And.left
        have hb1 : b ∉ S1 := hcr1.elim And.right (fun h ↦ (h.2 ha1).elim)
        exact hb1 (Or.inl hb0)
      · have hbuv : b = u ∨ b = v := hpb ▸ hpu
        have hb0 : b ∉ S0 := hbuv.elim (· ▸ hu0) (· ▸ hv0)
        have hb1 : b ∈ S1 := hbuv.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
        have ha0 : a ∈ S0 := hcr0.elim And.left (fun h ↦ (hb0 h.1).elim)
        have ha1 : a ∉ S1 := hcr1.elim (fun h ↦ (h.2 hb1).elim) And.right
        exact ha1 (Or.inl ha0)
  have hbr_sub_one : ∀ (S : Set V), (u ∈ S ↔ v ∈ S) →
      brG S ⊆ {s(u, a₁), s(u, a₂), s(v, b₁), s(v, b₂)} := fun S huvS e he ↦ by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : G.Adj a b := he.1.1
      have hcr := Sym2.crosses_mk_iff.mp he.1.2
      obtain ⟨p, hp, hpu⟩ := he.2
      have hstep : ∀ x y : V, G.Adj x y → (x ∈ S ∧ y ∉ S ∨ y ∈ S ∧ x ∉ S) → (x = u ∨ x = v) →
          s(x, y) ∈ ({s(u, a₁), s(u, a₂), s(v, b₁), s(v, b₂)} : Set (Sym2 V)) :=
        fun x y hxy hcr' hxu ↦ by
          rcases hxu with h1 | h1
          · subst x; have hy : y ∈ G.neighborSet u := hxy; rw [hNu] at hy
            rcases hy with rfl | rfl | rfl
            · exact (hcr'.elim (fun h ↦ h.2 (huvS.mp h.1)) (fun h ↦ h.2 (huvS.mpr h.1))).elim
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · subst x; have hy : y ∈ G.neighborSet v := hxy; rw [hNv] at hy
            rcases hy with rfl | rfl | rfl
            · exact (hcr'.elim (fun h ↦ h.2 (huvS.mpr h.1)) (fun h ↦ h.2 (huvS.mp h.1))).elim
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
      rcases Sym2.mem_iff.mp hp with hpa | hpb
      · exact hstep a b hab hcr (hpa ▸ hpu)
      · exact Sym2.eq_swap (a := b) (b := a) ▸ hstep b a hab.symm hcr.symm (hpb ▸ hpu)
  have hbr_union_le : (brG S0 ∪ brG S1).ncard ≤ 4 := by
    have hsub4 : brG S0 ∪ brG S1 ⊆ ({s(u, a₁), s(u, a₂), s(v, b₁), s(v, b₂)} : Set (Sym2 V)) :=
      Set.union_subset (hbr_sub_one S0 (by simp [hu0, hv0])) (hbr_sub_one S1 (by simp [S1]))
    have h4 : ({s(u, a₁), s(u, a₂), s(v, b₁), s(v, b₂)} : Set (Sym2 V)).ncard ≤ 4 := by
      have h1 := Set.ncard_insert_le s(u, a₁) ({s(u, a₂), s(v, b₁), s(v, b₂)} : Set (Sym2 V))
      have h2 := Set.ncard_insert_le s(u, a₂) ({s(v, b₁), s(v, b₂)} : Set (Sym2 V))
      have h3 := Set.ncard_insert_le s(v, b₁) ({s(v, b₂)} : Set (Sym2 V))
      rw [Set.ncard_singleton] at h3; omega
    exact (Set.ncard_le_ncard hsub4 (Set.toFinite _)).trans h4
  have hbr_sum : (brG S0).ncard + (brG S1).ncard ≤ 4 := by
    rw [← Set.ncard_union_eq hbr_disj (Set.toFinite _) (Set.toFinite _)]; exact hbr_union_le
  have h0 := hsplit S0; have h1 := hsplit S1
  have ho0 := hold_le S0 hS0; have ho1 := hold_le S1 hS1
  omega

/-- Applying `edgeReduce` along an edge `uv` in a finite cubic cyclically 5-edge-connected graph
produces a cyclically 3-edge-connected cubic graph. -/
theorem edgeReduce_isCyclicallyEdgeConnected_three [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5)
    {u v α β γ δ : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ}) :
    IsCyclicallyEdgeConnected (edgeReduce G u v α β γ δ) 3 :=
  cubic_supergraph_delete_edge_isCyclicallyEdgeConnected_three hG h5 huv hNu hNv
    (edgeReduce_isCubic hG h5 huv hNu hNv) (fun _ _ h ↦ Or.inl h)

/-- Deleting an edge `uv` and smoothing `u` and `v` in a finite cubic cyclically 5-edge-connected
graph produces a cyclically 3-edge-connected cubic graph. -/
theorem smoothEdge_isCyclicallyEdgeConnected_three [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5)
    {u v a₁ a₂ b₁ b₂ : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, a₁, a₂}) (hNv : G.neighborSet v = {u, b₁, b₂}) :
    IsCyclicallyEdgeConnected (edgeReduce G u v a₁ a₂ b₁ b₂) 3 :=
  cubic_supergraph_delete_edge_isCyclicallyEdgeConnected_three hG h5 huv hNu hNv
    (smoothEdge_isCubic hG h5 huv hNu hNv) (fun _ _ h ↦ Or.inl h)

end EdgeReduceConnectivity

/-! ### 3. Perfect-Matching Extension for `edgeReduce` -/

section EdgeReducePM

variable {V : Type*}

/-- Extend a perfect matching `M'` of `edgeReduce G u v α β γ δ` (not containing `αβ`) to a
perfect matching of `G`: replace `γδ` by `{uγ, vδ}` if `γδ ∈ M'`, otherwise add `uv`. -/
noncomputable def edgeReduceExtendPM (u v γ δ : V) (hγ : γ ≠ u ∧ γ ≠ v) (hδ : δ ≠ u ∧ δ ≠ v)
    (M' : Set (Sym2 {x : V // x ≠ u ∧ x ≠ v})) : Set (Sym2 V) :=
  by
    classical
    exact if s((⟨γ, hγ⟩ : {x : V // x ≠ u ∧ x ≠ v}), ⟨δ, hδ⟩) ∈ M' then
      (Sym2.map Subtype.val '' (M' \ {s((⟨γ, hγ⟩ : {x : V // x ≠ u ∧ x ≠ v}), ⟨δ, hδ⟩)})) ∪
        {s(u, γ), s(v, δ)}
    else
      (Sym2.map Subtype.val '' M') ∪ {s(u, v)}

/-- Membership characterization of `edgeReduceExtendPM` in the case `γδ ∈ M'`. -/
lemma edgeReduceExtendPM_of_mem {u v γ δ : V} {hγ : γ ≠ u ∧ γ ≠ v} {hδ : δ ≠ u ∧ δ ≠ v}
    {M' : Set (Sym2 {x : V // x ≠ u ∧ x ≠ v})}
    (hmem : s((⟨γ, hγ⟩ : {x : V // x ≠ u ∧ x ≠ v}), ⟨δ, hδ⟩) ∈ M') :
    edgeReduceExtendPM u v γ δ hγ hδ M' =
      (Sym2.map Subtype.val '' (M' \ {s((⟨γ, hγ⟩ : {x : V // x ≠ u ∧ x ≠ v}), ⟨δ, hδ⟩)})) ∪
        {s(u, γ), s(v, δ)} := by
  classical
  simp only [edgeReduceExtendPM, hmem, ↓reduceIte]

/-- Membership characterization of `edgeReduceExtendPM` in the case `γδ ∉ M'`. -/
lemma edgeReduceExtendPM_of_notMem {u v γ δ : V} {hγ : γ ≠ u ∧ γ ≠ v} {hδ : δ ≠ u ∧ δ ≠ v}
    {M' : Set (Sym2 {x : V // x ≠ u ∧ x ≠ v})}
    (hnot : s((⟨γ, hγ⟩ : {x : V // x ≠ u ∧ x ≠ v}), ⟨δ, hδ⟩) ∉ M') :
    edgeReduceExtendPM u v γ δ hγ hδ M' = (Sym2.map Subtype.val '' M') ∪ {s(u, v)} := by
  classical
  simp only [edgeReduceExtendPM, hnot, ↓reduceIte]

/-- Extending a perfect matching `M'` of `edgeReduce G u v α β γ δ` containing `s(α', α_sub)`
(so `αβ ∉ M'`) produces a perfect matching of `G` containing `s(α, α')` and every edge of `M'`
other than `γδ`. -/
theorem edgeReduce_extend_pm [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {u v α β γ δ α' : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    (hα' : α' ≠ u ∧ α' ≠ v) (hα'_ne_β : α' ≠ β)
    {M' : Set (Sym2 {x : V // x ≠ u ∧ x ≠ v})}
    (hM' : IsPerfectMatchingSet (edgeReduce G u v α β γ δ) M')
    (hα : α ≠ u ∧ α ≠ v) (hγ : γ ≠ u ∧ γ ≠ v) (hδ : δ ≠ u ∧ δ ≠ v)
    (heM' : s((⟨α, hα⟩ : {x : V // x ≠ u ∧ x ≠ v}), ⟨α', hα'⟩) ∈ M') :
    let M := edgeReduceExtendPM u v γ δ hγ hδ M'
    IsPerfectMatchingSet G M ∧
      s(α, α') ∈ M ∧
      (∀ f ∈ M', f ≠ s((⟨γ, hγ⟩ : {x : V // x ≠ u ∧ x ≠ v}), ⟨δ, hδ⟩) →
        Sym2.map Subtype.val f ∈ M) ∧
      ((s(u, γ) ∈ M ∧ s(v, δ) ∈ M) ∨ s(u, v) ∈ M) := by
  classical
  obtain ⟨⟨huv_ne, _, huβ, huγ, huδ, _, hvβ, hvγ, hvδ, _, hαγ, hαδ, _, _, hγδ⟩, _⟩ :=
    hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have huγ_adj : G.Adj u γ := by rw [← mem_neighborSet, hNu]; simp
  have hvδ_adj : G.Adj v δ := by rw [← mem_neighborSet, hNv]; simp
  let αs : {x : V // x ≠ u ∧ x ≠ v} := ⟨α, hα⟩
  let βs : {x : V // x ≠ u ∧ x ≠ v} := ⟨β, huβ.symm, hvβ.symm⟩
  let γs : {x : V // x ≠ u ∧ x ≠ v} := ⟨γ, hγ⟩
  let δs : {x : V // x ≠ u ∧ x ≠ v} := ⟨δ, hδ⟩
  let α's : {x : V // x ≠ u ∧ x ≠ v} := ⟨α', hα'⟩
  have hαβ_notM' : s(αs, βs) ∉ M' := fun h ↦
    hα'_ne_β (congrArg Subtype.val (hM'.eq_of_mem_left heM' h))
  have hM'_in_G : ∀ f ∈ M', f ≠ s(γs, δs) → Sym2.map Subtype.val f ∈ G.edgeSet :=
    fun f hf hne ↦ by
      induction f using Sym2.inductionOn with
      | _ x y =>
        rcases hM'.mem_edgeSet hf with hg | ⟨_, h⟩
        · exact hg
        · exfalso
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hαβ_notM' (by
              have hx : x = αs := Subtype.ext h1; have hy : y = βs := Subtype.ext h2
              rwa [hx, hy] at hf)
          · exact hαβ_notM' (by
              have hx : x = βs := Subtype.ext h1; have hy : y = αs := Subtype.ext h2
              rw [hx, hy, Sym2.eq_swap] at hf; exact hf)
          · exact hne (congrArg₂ (s(·, ·)) (Subtype.ext h1) (Subtype.ext h2))
          · exact hne (by
              rw [Sym2.eq_swap]
              exact congrArg₂ (s(·, ·)) (Subtype.ext h2) (Subtype.ext h1))
  have he_ne_γδ : s(αs, α's) ≠ s(γs, δs) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hαγ (congrArg Subtype.val h1)
    · exact hαδ (congrArg Subtype.val h1)
  by_cases hγδM : s(γs, δs) ∈ M'
  · have hM_eq := edgeReduceExtendPM_of_mem (u := u) (v := v) hγδM
    have hPM : IsPerfectMatchingSet G (edgeReduceExtendPM u v γ δ hγ hδ M') := by
      rw [hM_eq]
      refine isPerfectMatchingSet_surgery hM' {u, v, γ, δ}
        (fun x hx ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
        {s(γs, δs)} (Set.singleton_subset_iff.mpr hγδM)
        (fun x ↦ ?_) (fun f ⟨hfM, hfne⟩ ↦ hM'_in_G f hfM hfne)
        {s(u, γ), s(v, δ)} (fun e he ↦ he.elim (· ▸ huγ_adj) (· ▸ hvδ_adj))
        (fun e he z hz ↦ by
          rcases he with rfl | rfl <;> rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp)
        (fun z hz ↦ ?_)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
        · rcases h with h1 | h1 | h1 | h1
          · exact (x.2.1 h1).elim
          · exact (x.2.2 h1).elim
          · exact ⟨δs, by rw [show x = γs from Subtype.ext h1]⟩
          · exact ⟨γs, by rw [show x = δs from Subtype.ext h1, Sym2.eq_swap]⟩
        · rcases Sym2.eq_iff.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h1)))
          · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h1)))
      · rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨γ, Or.inl rfl, fun w hw ↦ by
            rcases hw with h | h <;> rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto⟩
        · exact ⟨δ, Or.inr rfl, fun w hw ↦ by
            rcases hw with h | h <;> rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto⟩
        · exact ⟨u, Or.inl Sym2.eq_swap, fun w hw ↦ by
            rcases hw with h | h <;> rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto⟩
        · exact ⟨v, Or.inr Sym2.eq_swap, fun w hw ↦ by
            rcases hw with h | h <;> rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto⟩
    refine ⟨hPM, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [hM_eq]; exact Or.inl ⟨s(αs, α's), ⟨heM', he_ne_γδ⟩, rfl⟩
    · intro f hf hne; rw [hM_eq]; exact Or.inl ⟨f, ⟨hf, hne⟩, rfl⟩
    · rw [hM_eq]; exact Or.inr (Or.inl rfl)
    · rw [hM_eq]; exact Or.inr (Or.inr rfl)
  · have hM_eq := edgeReduceExtendPM_of_notMem (u := u) (v := v) hγδM
    have hPM : IsPerfectMatchingSet G (edgeReduceExtendPM u v γ δ hγ hδ M') := by
      rw [hM_eq, ← Set.sdiff_empty (s := M')]
      refine isPerfectMatchingSet_surgery hM' {u, v}
        (fun x hx ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
        ∅ (Set.empty_subset _) (fun x ↦ ?_)
        (fun f ⟨hfM, _⟩ ↦ hM'_in_G f hfM fun h ↦ hγδM (h ▸ hfM))
        {s(u, v)} (Set.singleton_subset_iff.mpr huv)
        (fun e he z hz ↦ by
          rw [Set.mem_singleton_iff] at he; subst he
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp)
        (fun z hz ↦ ?_)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          exists_false, iff_false, not_or]
        exact x.2
      · rcases hz with rfl | rfl
        · exact ⟨v, rfl, fun w hw ↦ by rcases Sym2.eq_iff.mp hw with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto⟩
        · exact ⟨u, Sym2.eq_swap, fun w hw ↦ by
            rcases Sym2.eq_iff.mp hw with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto⟩
    refine ⟨hPM, ?_, ?_, Or.inr ?_⟩
    · rw [hM_eq]; exact Or.inl ⟨s(αs, α's), heM', rfl⟩
    · intro f hf _; rw [hM_eq]; exact Or.inl ⟨f, hf, rfl⟩
    · rw [hM_eq]; exact Or.inr rfl

end EdgeReducePM

/-! ### 4. Circuit Contraction and Lifting for Line-Graph Distance-2 Edges -/

section Claim4And5

variable {V : Type*}

private lemma cycle_second_neighbor_eq {G : SimpleGraph V} {C : SimpleCycle G}
    {x y z z₁ : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hyz₁ : y ≠ z₁)
    (hxyC : s(x, y) ∈ C.edges) (hxzC : s(x, z) ∈ C.edges) (hxz₁C : s(x, z₁) ∈ C.edges) :
    z₁ = z := by
  classical
  have hinc := C.card_edges_incident_of_mem ⟨s(x, y), hxyC, Sym2.mem_mk_left x y⟩
  by_contra hne
  have hsub3 : ({s(x, y), s(x, z), s(x, z₁)} : Finset (Sym2 V)) ⊆
      C.edges.filter (fun e ↦ x ∈ e) := fun e he ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hxyC, Sym2.mem_mk_left _ _⟩
    · exact Finset.mem_filter.mpr ⟨hxzC, Sym2.mem_mk_left _ _⟩
    · exact Finset.mem_filter.mpr ⟨hxz₁C, Sym2.mem_mk_left _ _⟩
  have hne1 : s(x, y) ≠ s(x, z) := fun h ↦
    (Sym2.eq_iff.mp h).elim (fun h' ↦ hyz h'.2) (fun h' ↦ hxy h'.2.symm)
  have hne2 : s(x, y) ≠ s(x, z₁) := fun h ↦
    (Sym2.eq_iff.mp h).elim (fun h' ↦ hyz₁ h'.2) (fun h' ↦ hxy h'.2.symm)
  have hne3 : s(x, z) ≠ s(x, z₁) := fun h ↦
    (Sym2.eq_iff.mp h).elim (fun h' ↦ hne h'.2.symm) (fun h' ↦ hxz h'.2.symm)
  have h3 : ({s(x, y), s(x, z), s(x, z₁)} : Finset (Sym2 V)).card = 3 := by
    simp [hne1, hne2, hne3]
  have := Finset.card_le_card hsub3; omega

/-- Contract a cycle `C_f` of `G` passing through `u` and `v` along `α-u-v-β` (or `γ-u-v-δ`) into a
cycle `C'_f` of `edgeReduce G u v α β γ δ` by replacing that 3-edge subpath with the single new
edge `αβ` (or `γδ`). -/
theorem edgeReduce_contract_cycle_mem [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {u v α β γ δ : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    {C_f : SimpleCycle G} (huvC : s(u, v) ∈ C_f.edges)
    (hsame : s(u, α) ∈ C_f.edges ↔ s(v, β) ∈ C_f.edges) :
    let H := edgeReduce G u v α β γ δ
    ∃ C'_f : SimpleCycle H,
      (∀ x : {z : V // z ≠ u ∧ z ≠ v}, x ∈ cycleVerts C'_f ↔ x.1 ∈ cycleVerts C_f) ∧
      (∀ g : Sym2 {z : V // z ≠ u ∧ z ≠ v}, g ∈ C'_f.edges →
        Sym2.map Subtype.val g ∈ C_f.edges ∨
          (Sym2.map Subtype.val g = s(α, β) ∧ s(u, α) ∈ C_f.edges ∧ s(v, β) ∈ C_f.edges) ∨
          (Sym2.map Subtype.val g = s(γ, δ) ∧ s(u, γ) ∈ C_f.edges ∧ s(v, δ) ∈ C_f.edges)) := by
  classical
  obtain ⟨⟨huv_ne, huα, huβ, huγ, huδ, hvα, hvβ, hvγ, hvδ, hαβ, _, _, _, _, hγδ⟩, _⟩ :=
    hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have hcontract : ∀ {a b : V} (ha : a ≠ u ∧ a ≠ v) (hb : b ≠ u ∧ b ≠ v)
      (hH_ab : (edgeReduce G u v α β γ δ).Adj ⟨a, ha⟩ ⟨b, hb⟩)
      (huaC : s(u, a) ∈ C_f.edges) (hvbC : s(v, b) ∈ C_f.edges),
      ∃ C'_f : SimpleCycle (edgeReduce G u v α β γ δ),
        (∀ x : {z : V // z ≠ u ∧ z ≠ v}, x ∈ cycleVerts C'_f ↔ x.1 ∈ cycleVerts C_f) ∧
        (∀ g : Sym2 {z : V // z ≠ u ∧ z ≠ v}, g ∈ C'_f.edges →
          Sym2.map Subtype.val g ∈ C_f.edges ∨ Sym2.map Subtype.val g = s(a, b)) := by
    intro a b ha hb hH_ab huaC hvbC
    have hlen5 : 5 ≤ C_f.length := by
      have h3 := C_f.three_le_length
      have hno := hG.no_three_or_four_cycle_of_cyc5 h5 C_f; omega
    obtain ⟨c, hc, huv_adj, rest, hc_eq, hCc⟩ := walk_cycle_orient_first_edge huvC
    have hlen_c : c.length = C_f.length := by rw [← hCc, SimpleCycle.length_ofWalk]
    have hc_nd := hc.support_nodup; rw [hc_eq] at hc_nd
    cases rest with
    | nil => simp [hc_eq] at hlen_c; omega
    | @cons _ b₁ _ hvb₁ rest₁ =>
      have hb₁_eq : b₁ = b := by
        have hvb₁_C : s(v, b₁) ∈ C_f.edges := by
          rw [← hCc, SimpleCycle.mem_edges_ofWalk_iff, hc_eq]; simp
        have hb₁_ne_u : u ≠ b₁ := fun heq ↦ by
          cases rest₁ with
          | nil => simp [hc_eq] at hlen_c; omega
          | @cons _ w₁ _ hbw rest₂ =>
            simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hc_nd
            exact hc_nd.2.1 (heq.symm ▸ rest₂.end_mem_support)
        exact cycle_second_neighbor_eq huv_ne.symm hb.2.symm hb.1.symm hb₁_ne_u
          (Sym2.eq_swap ▸ huvC) hvbC hvb₁_C
      subst b₁
      have hrest₁_len : 3 ≤ rest₁.length := by simp [hc_eq] at hlen_c; omega
      cases hrev : rest₁.reverse with
      | nil =>
        have : rest₁.reverse.length = 0 := by rw [hrev]; rfl
        rw [Walk.length_reverse] at this; omega
      | @cons _ a₁ _ hua₁ qrev =>
        have hrest₁_eq : rest₁ = qrev.reverse.concat hua₁.symm := by
          have := congrArg Walk.reverse hrev
          rw [Walk.reverse_reverse, Walk.reverse_cons] at this; exact this
        have ha₁_eq : a₁ = a := by
          have hua₁_C : s(u, a₁) ∈ C_f.edges := by
            rw [← hCc, SimpleCycle.mem_edges_ofWalk_iff, hc_eq, hrest₁_eq]
            simp [Walk.edges_concat, Sym2.eq_swap]
          have ha₁_ne_v : v ≠ a₁ := fun heq ↦ by
            have hnd_v : v ∉ rest₁.support := by
              simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hc_nd
              exact hc_nd.1
            rw [hrest₁_eq, Walk.support_concat] at hnd_v
            exact hnd_v (List.mem_append_left _ (heq ▸ qrev.reverse.end_mem_support))
          exact cycle_second_neighbor_eq huv_ne ha.1.symm ha.2.symm ha₁_ne_v huvC huaC hua₁_C
        subst a₁
        let p : G.Walk b a := qrev.reverse
        have hp_len : 2 ≤ p.length := by
          have := congrArg Walk.length hrest₁_eq
          rw [Walk.length_concat] at this; change 2 ≤ qrev.reverse.length; omega
        have htail_eq : c.support.tail = v :: (p.support ++ [u]) := by
          rw [hc_eq, hrest₁_eq]; simp [p, Walk.support_concat]
        have hnd_tail : (v :: (p.support ++ [u])).Nodup := htail_eq ▸ hc.support_nodup
        rw [List.nodup_cons, List.nodup_append] at hnd_tail
        have hp_avoid : ∀ z ∈ p.support, z ≠ u ∧ z ≠ v := fun z hz ↦
          ⟨fun hzu ↦ hnd_tail.2.2.2 z hz u (List.mem_singleton.mpr rfl) hzu,
           fun hzv ↦ hnd_tail.1 (List.mem_append_left _ (hzv ▸ hz))⟩
        let p' := liftWalkSubtype (H := edgeReduce G u v α β γ δ)
          (fun _ _ h ↦ Or.inl h) p hb ha hp_avoid
        let w' : (edgeReduce G u v α β γ δ).Walk ⟨a, ha⟩ ⟨a, ha⟩ := Walk.cons hH_ab p'
        have hw'_supp_map : w'.support.tail.map Subtype.val = p.support := by
          simpa [w', p'] using support_liftWalkSubtype (H := edgeReduce G u v α β γ δ)
            (fun _ _ h ↦ Or.inl h) p hb ha hp_avoid
        have hw'_nd : w'.support.tail.Nodup :=
          List.Nodup.of_map Subtype.val (hw'_supp_map ▸ hnd_tail.2.1)
        have hp'_edges : p'.edges.map (Sym2.map Subtype.val) = p.edges :=
          edges_liftWalkSubtype (H := edgeReduce G u v α β γ δ)
            (fun _ _ h ↦ Or.inl h) p hb ha hp_avoid
        have hw'_len : 3 ≤ w'.length := by
          have hp'_len : p'.length = p.length := by
            have := congrArg List.length hp'_edges; simpa [Walk.length_edges] using this
          simp [w', hp'_len]; omega
        have hw'_cyc : w'.IsCycle := isCycle_of_tail_nodup_three_le hw'_nd hw'_len
        let C'_f : SimpleCycle (edgeReduce G u v α β γ δ) := SimpleCycle.ofWalk w' hw'_cyc
        have hc_edges : c.edges = s(u, v) :: s(v, b) :: (p.edges ++ [s(a, u)]) := by
          rw [hc_eq, hrest₁_eq]; simp [p, Walk.edges_concat]
        refine ⟨C'_f, fun x ↦ ?_, fun g hg ↦ ?_⟩
        · have hx_in_c : x.1 ∈ cycleVerts C_f ↔ x.1 ∈ p.support := by
            rw [← hCc]; constructor
            · rintro ⟨e, he, hxe⟩
              rw [SimpleCycle.mem_edges_ofWalk_iff, hc_edges] at he
              simp only [List.mem_cons, List.mem_append] at he
              rcases he with rfl | rfl | hep | heu
              · rcases Sym2.mem_iff.mp hxe with h1 | h1
                · exact (x.2.1 h1).elim
                · exact (x.2.2 h1).elim
              · rcases Sym2.mem_iff.mp hxe with h1 | h1
                · exact (x.2.2 h1).elim
                · exact h1 ▸ p.start_mem_support
              · induction e using Sym2.inductionOn with
                | _ y₁ y₂ =>
                  rcases Sym2.mem_iff.mp hxe with rfl | rfl
                  · exact p.fst_mem_support_of_mem_edges hep
                  · exact p.snd_mem_support_of_mem_edges hep
              · rcases heu with rfl | hnil
                · rcases Sym2.mem_iff.mp hxe with h1 | h1
                  · exact h1 ▸ p.end_mem_support
                  · exact (x.2.1 h1).elim
                · exact (List.not_mem_nil hnil).elim
            · intro hxp
              rcases walk_mem_support_eq_start_or_incident p hxp with hxb | ⟨e, he, hxe⟩
              · exact ⟨s(v, b), by rw [SimpleCycle.mem_edges_ofWalk_iff, hc_edges]; simp,
                  hxb ▸ Sym2.mem_mk_right _ _⟩
              · exact ⟨e, by rw [SimpleCycle.mem_edges_ofWalk_iff, hc_edges]; simp [he], hxe⟩
          have hx_in_w' : x ∈ cycleVerts C'_f ↔ x.1 ∈ p.support := by
            constructor
            · rintro ⟨g, hg, hxg⟩
              rw [SimpleCycle.mem_edges_ofWalk_iff] at hg
              simp only [w', Walk.edges_cons, List.mem_cons] at hg
              rcases hg with rfl | hgp'
              · rcases Sym2.mem_iff.mp hxg with rfl | rfl
                · exact p.end_mem_support
                · exact p.start_mem_support
              · have hmap : Sym2.map Subtype.val g ∈ p.edges :=
                  hp'_edges ▸ List.mem_map_of_mem hgp'
                induction g using Sym2.inductionOn with
                | _ y₁ y₂ =>
                  rcases Sym2.mem_iff.mp hxg with rfl | rfl
                  · exact p.fst_mem_support_of_mem_edges hmap
                  · exact p.snd_mem_support_of_mem_edges hmap
            · intro hxp
              have hmap : x.1 ∈ p'.support.map Subtype.val := hw'_supp_map.symm ▸ hxp
              obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmap
              have hx_p' : x ∈ p'.support := Subtype.ext hyx ▸ hy
              rcases walk_mem_support_eq_start_or_incident p' hx_p' with hxb | ⟨g, hg, hxg⟩
              · exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by simp [C'_f, w'], hxb ▸ Sym2.mem_mk_right _ _⟩
              · exact ⟨g, by simp [C'_f, w', hg], hxg⟩
          exact hx_in_w'.trans hx_in_c.symm
        · rw [SimpleCycle.mem_edges_ofWalk_iff] at hg
          simp only [w', Walk.edges_cons, List.mem_cons] at hg
          rcases hg with rfl | hgp'
          · exact Or.inr rfl
          · left; rw [← hCc, SimpleCycle.mem_edges_ofWalk_iff, hc_edges]
            have hmem : Sym2.map Subtype.val g ∈ p.edges := hp'_edges ▸ List.mem_map_of_mem hgp'
            simp [hmem]
  have huc := incident_cycle_edges_two_of_cubic hG hNu ⟨s(u, v), huvC, Sym2.mem_mk_left u v⟩
  have hvc := incident_cycle_edges_two_of_cubic hG hNv ⟨s(u, v), huvC, Sym2.mem_mk_right u v⟩
  have huv_swap : s(v, u) ∈ C_f.edges := Sym2.eq_swap ▸ huvC
  by_cases hαC : s(u, α) ∈ C_f.edges
  · have hβC : s(v, β) ∈ C_f.edges := hsame.mp hαC
    obtain ⟨C'_f, hv_iff, he_imp⟩ := hcontract ⟨huα.symm, hvα.symm⟩ ⟨huβ.symm, hvβ.symm⟩
      (Or.inr ⟨hαβ, Or.inl ⟨rfl, rfl⟩⟩) hαC hβC
    exact ⟨C'_f, hv_iff, fun g hg ↦
      (he_imp g hg).elim Or.inl fun h ↦ Or.inr (Or.inl ⟨h, hαC, hβC⟩)⟩
  · have hγC : s(u, γ) ∈ C_f.edges := by rcases huc with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> tauto
    have hβ_not : s(v, β) ∉ C_f.edges := fun h ↦ hαC (hsame.mpr h)
    have hδC : s(v, δ) ∈ C_f.edges := by rcases hvc with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> tauto
    obtain ⟨C'_f, hv_iff, he_imp⟩ := hcontract ⟨huγ.symm, hvγ.symm⟩ ⟨huδ.symm, hvδ.symm⟩
      (Or.inr ⟨hγδ, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩) hγC hδC
    exact ⟨C'_f, hv_iff, fun g hg ↦
      (he_imp g hg).elim Or.inl fun h ↦ Or.inr (Or.inr ⟨h, hγC, hδC⟩)⟩

/-- Direct lifting of circuit-hitting across `edgeReduce G u v α β γ δ`: if `C_f ∈ 𝒞` traverses
`α-u-v-β` (or `γ-u-v-δ`) and the direct reduction satisfies `HasCircuitHitting`, then `G` admits
a perfect matching containing `e = s(α, α')` hitting every circuit in `𝒞`. -/
theorem claim4_hit_of_not_isKlee_same [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {u v α β γ δ α' : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    (he : G.Adj α α') (hα'_ne_u : α' ≠ u) (hα'_ne_v : α' ≠ v)
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    {C_f : SimpleCycle G} (hC_f : C_f ∈ 𝒞) (huvC : s(u, v) ∈ C_f.edges)
    (hsame : s(u, α) ∈ C_f.edges ↔ s(v, β) ∈ C_f.edges)
    (hHit : HasCircuitHitting (edgeReduce G u v α β γ δ)) :
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(α, α') ∈ M ∧
      ∀ C ∈ 𝒞, ∃ g ∈ M, g ∈ C.edges := by
  classical
  let H := edgeReduce G u v α β γ δ
  obtain ⟨⟨_, huα, _, huγ, huδ, hvα, _, hvγ, hvδ, _, hαγ, _, hβγ, _, _⟩,
    ⟨hna_αβ, _, _, _, _, hna_γδ⟩⟩ := hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have hα'_ne_β : α' ≠ β := fun h ↦ hna_αβ (h ▸ he)
  have hα : α ≠ u ∧ α ≠ v := ⟨huα.symm, hvα.symm⟩
  have hγ : γ ≠ u ∧ γ ≠ v := ⟨huγ.symm, hvγ.symm⟩
  have hδ : δ ≠ u ∧ δ ≠ v := ⟨huδ.symm, hvδ.symm⟩
  have hα' : α' ≠ u ∧ α' ≠ v := ⟨hα'_ne_u, hα'_ne_v⟩
  obtain ⟨C'_f, hC'_f_verts, hC'_f_edges⟩ :=
    edgeReduce_contract_cycle_mem hG h5 huv hNu hNv huvC hsame
  have h𝒞_diff : IsDisjointCircuitCollection G (𝒞 \ {C_f}) := fun _ h₁ _ h₂ hne ↦
    h𝒞 h₁.1 h₂.1 hne
  have havoid : ∀ C ∈ 𝒞 \ {C_f}, ∀ x ∈ cycleVerts C, x ≠ u ∧ x ≠ v := fun C ⟨hC, hne⟩ x hx ↦ by
    have hdisj := h𝒞 hC hC_f hne
    exact ⟨fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hx) ⟨s(u, v), huvC, Sym2.mem_mk_left _ _⟩,
      fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hx) ⟨s(u, v), huvC, Sym2.mem_mk_right _ _⟩⟩
  obtain ⟨liftC, h𝒟', hlift_e, hlift_v⟩ :=
    disjointCircuitCollection_lift_subtype (H := H) (fun _ _ h ↦ Or.inl h) h𝒞_diff havoid
  let 𝒞' : Set (SimpleCycle H) :=
    insert C'_f {C' | ∃ (C : SimpleCycle G) (hC : C ∈ 𝒞 \ {C_f}), C' = liftC C hC}
  have h𝒞' : IsDisjointCircuitCollection H 𝒞' := by
    rintro C₁ hC₁ C₂ hC₂ hne
    rcases hC₁ with rfl | hD₁ <;> rcases hC₂ with rfl | hD₂
    · exact (hne rfl).elim
    · obtain ⟨D₂, hD₂, rfl⟩ := hD₂
      rw [Set.disjoint_left]; intro x hx₁ hx₂
      exact Set.disjoint_left.mp (h𝒞 hC_f hD₂.1 (Ne.symm hD₂.2))
        ((hC'_f_verts x).mp hx₁) ((hlift_v D₂ hD₂ x).mp hx₂)
    · obtain ⟨D₁, hD₁, rfl⟩ := hD₁
      rw [Set.disjoint_left]; intro x hx₁ hx₂
      exact Set.disjoint_left.mp (h𝒞 hD₁.1 hC_f hD₁.2)
        ((hlift_v D₁ hD₁ x).mp hx₁) ((hC'_f_verts x).mp hx₂)
    · exact h𝒟' hD₁ hD₂ hne
  let e' : Sym2 {z : V // z ≠ u ∧ z ≠ v} := s(⟨α, hα⟩, ⟨α', hα'⟩)
  obtain ⟨M', hM', he'M', hhit'⟩ := hHit e' (Or.inl he) 𝒞' h𝒞'
  obtain ⟨hPM, heM, hkeep, _⟩ :=
    edgeReduce_extend_pm hG h5 huv hNu hNv hα' hα'_ne_β hM' hα hγ hδ he'M'
  refine ⟨edgeReduceExtendPM u v γ δ hγ hδ M', hPM, heM, fun C hC ↦ ?_⟩
  by_cases hCf : C = C_f
  · subst C
    obtain ⟨g, hgM', hgC'⟩ := hhit' C'_f (Or.inl rfl)
    by_cases hg_γδ : g = s(⟨γ, hγ⟩, ⟨δ, hδ⟩)
    · have hγδ_in : s(⟨γ, hγ⟩, ⟨δ, hδ⟩) ∈ M' := hg_γδ ▸ hgM'
      have hM_eq := edgeReduceExtendPM_of_mem (u := u) (v := v) hγδ_in
      rcases hC'_f_edges g hgC' with hG_edge | ⟨hαβ_eq, _, _⟩ | ⟨_, hγC, _⟩
      · exfalso
        have hval : Sym2.map Subtype.val g = s(γ, δ) := by rw [hg_γδ]; rfl
        have hmem : s(γ, δ) ∈ G.edgeSet := hval ▸ C_f.edges_subset_edgeSet hG_edge
        exact hna_γδ hmem
      · exfalso
        have hval : Sym2.map Subtype.val g = s(γ, δ) := by rw [hg_γδ]; rfl
        rw [hval] at hαβ_eq
        rcases Sym2.eq_iff.mp hαβ_eq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hαγ h1.symm
        · exact hβγ h1.symm
      · exact ⟨s(u, γ), by rw [hM_eq]; exact Or.inr (Or.inl rfl), hγC⟩
    · rcases hC'_f_edges g hgC' with hG_edge | ⟨hαβ_eq, _, _⟩ | ⟨hγδ_eq, _, _⟩
      · exact ⟨Sym2.map Subtype.val g, hkeep g hgM' hg_γδ, hG_edge⟩
      · exfalso
        induction g using Sym2.inductionOn with
        | _ x y =>
          rcases sym2_val_eq_mk_iff.mp hαβ_eq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · have h1 : s((⟨α, hα⟩ : {z : V // z ≠ u ∧ z ≠ v}), y) ∈ M' :=
              (Subtype.ext hx : x = ⟨α, hα⟩) ▸ hgM'
            exact hα'_ne_β (hy ▸ congrArg Subtype.val (hM'.eq_of_mem_left he'M' h1))
          · have h1 : s((⟨α, hα⟩ : {z : V // z ≠ u ∧ z ≠ v}), x) ∈ M' :=
              (Subtype.ext hy : y = ⟨α, hα⟩) ▸ (Sym2.eq_swap ▸ hgM')
            exact hα'_ne_β (hx ▸ congrArg Subtype.val (hM'.eq_of_mem_left he'M' h1))
      · exfalso
        induction g using Sym2.inductionOn with
        | _ x y =>
          rcases sym2_val_eq_mk_iff.mp hγδ_eq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact hg_γδ (congrArg₂ (s(·, ·)) (Subtype.ext hx) (Subtype.ext hy))
          · exact hg_γδ (by
              rw [Sym2.eq_swap]
              exact congrArg₂ (s(·, ·)) (Subtype.ext hy) (Subtype.ext hx))
  · have hCdiff : C ∈ 𝒞 \ {C_f} := ⟨hC, hCf⟩
    obtain ⟨g, hgM', hgC'⟩ := hhit' (liftC C hCdiff) (Or.inr ⟨C, hCdiff, rfl⟩)
    obtain ⟨f, hfC, hgf⟩ := (hlift_e C hCdiff g).mp hgC'
    have hg_ne_γδ : g ≠ s(⟨γ, hγ⟩, ⟨δ, hδ⟩) := fun h ↦ by
      have hf_eq : f = s(γ, δ) := hgf.symm.trans (by rw [h]; rfl)
      have hmem : s(γ, δ) ∈ G.edgeSet := hf_eq ▸ C.edges_subset_edgeSet hfC
      exact hna_γδ hmem
    exact ⟨f, hgf ▸ hkeep g hgM' hg_ne_γδ, hfC⟩

/-- Crossed lifting of circuit-hitting across `edgeReduce G u v α δ γ β` (with `β` and `δ` swapped):
dropping `C_f` and lifting `𝒞 \ {C_f}` yields a perfect matching of `G` containing `e = s(α, α')`
that also hits `C_f` via one of `uv`, `uγ`, or `vβ`. -/
theorem claim4_hit_of_not_isKlee_cross [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {u v α β γ δ α' : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    (he : G.Adj α α') (hα'_ne_u : α' ≠ u) (hα'_ne_v : α' ≠ v)
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    {C_f : SimpleCycle G} (hC_f : C_f ∈ 𝒞) (huvC : s(u, v) ∈ C_f.edges)
    (hsame : s(u, α) ∈ C_f.edges ↔ s(v, β) ∈ C_f.edges)
    (hHit : HasCircuitHitting (edgeReduce G u v α δ γ β)) :
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(α, α') ∈ M ∧
      ∀ C ∈ 𝒞, ∃ g ∈ M, g ∈ C.edges := by
  classical
  have hNv' : G.neighborSet v = {u, δ, β} := by rw [hNv]; ext x; simp; tauto
  let H := edgeReduce G u v α δ γ β
  obtain ⟨⟨_, huα, huβ, huγ, _, hvα, hvβ, hvγ, _, _, _, _, _, _, _⟩,
    ⟨_, _, hna_αδ, hna_βγ, _, _⟩⟩ := hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have hα'_ne_δ : α' ≠ δ := fun h ↦ hna_αδ (h ▸ he)
  have hα : α ≠ u ∧ α ≠ v := ⟨huα.symm, hvα.symm⟩
  have hγ : γ ≠ u ∧ γ ≠ v := ⟨huγ.symm, hvγ.symm⟩
  have hβ : β ≠ u ∧ β ≠ v := ⟨huβ.symm, hvβ.symm⟩
  have hα' : α' ≠ u ∧ α' ≠ v := ⟨hα'_ne_u, hα'_ne_v⟩
  have h𝒞_diff : IsDisjointCircuitCollection G (𝒞 \ {C_f}) := fun _ h₁ _ h₂ hne ↦
    h𝒞 h₁.1 h₂.1 hne
  have havoid : ∀ C ∈ 𝒞 \ {C_f}, ∀ x ∈ cycleVerts C, x ≠ u ∧ x ≠ v := fun C ⟨hC, hne⟩ x hx ↦ by
    have hdisj := h𝒞 hC hC_f hne
    exact ⟨fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hx) ⟨s(u, v), huvC, Sym2.mem_mk_left _ _⟩,
      fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hx) ⟨s(u, v), huvC, Sym2.mem_mk_right _ _⟩⟩
  obtain ⟨liftC, h𝒞'', hlift_e, _⟩ :=
    disjointCircuitCollection_lift_subtype (H := H) (fun _ _ h ↦ Or.inl h) h𝒞_diff havoid
  let e' : Sym2 {z : V // z ≠ u ∧ z ≠ v} := s(⟨α, hα⟩, ⟨α', hα'⟩)
  obtain ⟨M', hM', he'M', hhit'⟩ := hHit e' (Or.inl he) _ h𝒞''
  obtain ⟨hPM, heM, hkeep, hnewM⟩ :=
    edgeReduce_extend_pm hG h5 huv hNu hNv' hα' hα'_ne_δ hM' hα hγ hβ he'M'
  refine ⟨edgeReduceExtendPM u v γ β hγ hβ M', hPM, heM, fun C hC ↦ ?_⟩
  by_cases hCf : C = C_f
  · subst C
    rcases hnewM with ⟨huγM, hvβM⟩ | huvM
    · by_cases hαC : s(u, α) ∈ C_f.edges
      · exact ⟨s(v, β), hvβM, hsame.mp hαC⟩
      · have huc := incident_cycle_edges_two_of_cubic hG hNu
          ⟨s(u, v), huvC, Sym2.mem_mk_left u v⟩
        have hγC : s(u, γ) ∈ C_f.edges := by
          rcases huc with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> tauto
        exact ⟨s(u, γ), huγM, hγC⟩
    · exact ⟨s(u, v), huvM, huvC⟩
  · have hCdiff : C ∈ 𝒞 \ {C_f} := ⟨hC, hCf⟩
    obtain ⟨g, hgM', hgC'⟩ := hhit' (liftC C hCdiff) ⟨C, hCdiff, rfl⟩
    obtain ⟨f, hfC, hgf⟩ := (hlift_e C hCdiff g).mp hgC'
    have hg_ne : g ≠ s(⟨γ, hγ⟩, ⟨β, hβ⟩) := fun h ↦ by
      have hf_eq : f = s(γ, β) := hgf.symm.trans (by rw [h]; rfl)
      have hmem : s(γ, β) ∈ G.edgeSet := hf_eq ▸ C.edges_subset_edgeSet hfC
      exact hna_βγ (G.adj_symm hmem)
    exact ⟨f, hgf ▸ hkeep g hgM' hg_ne, hfC⟩

/-- If no edge at line-graph distance 2 from `e = s(α, α')` lies in `𝒞`, `f = uv` is at distance 2
from `e` via `αu`, no circuit in `𝒞` visits `v`, and at least one of the two reductions at `uv`
has `HasCircuitHitting`, then `G` has a perfect matching containing `e` hitting every circuit
in `𝒞`. -/
theorem claim5_hit_of_not_mem_cycleVerts [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {u v α β γ δ α' : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    (he : G.Adj α α') (hα'_ne_u : α' ≠ u) (hα'_ne_v : α' ≠ v)
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    (hno2 : ∀ f (hf : f ∈ G.edgeSet),
      G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hf⟩ = 2 → ∀ C ∈ 𝒞, f ∉ C.edges)
    (hv_not : ∀ C ∈ 𝒞, v ∉ cycleVerts C)
    (hHit : HasCircuitHitting (edgeReduce G u v α β γ δ) ∨
      HasCircuitHitting (edgeReduce G u v α δ γ β)) :
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(α, α') ∈ M ∧
      ∀ C ∈ 𝒞, ∃ g ∈ M, g ∈ C.edges := by
  classical
  have hnoLe2 := hG.no_edge_dist_le_two_of_no_edge_dist_two h5 he hno2
  have huα_adj : G.Adj u α := by rw [← mem_neighborSet, hNu]; simp
  have hu_not : ∀ C ∈ 𝒞, u ∉ cycleVerts C := fun C hC ⟨f, hfC, huf⟩ ↦ by
    have hfE := C.edges_subset_edgeSet hfC
    have hle : G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hfE⟩ ≤ 2 :=
      lineGraph_edist_le_two_of_adj_shared he hfE huα_adj.symm α u
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) huf
    exact hnoLe2 f hfE hle C hC hfC
  have hlift_side : ∀ {β₁ δ₁ : V}, G.neighborSet v = {u, β₁, δ₁} →
      HasCircuitHitting (edgeReduce G u v α β₁ γ δ₁) →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(α, α') ∈ M ∧
        ∀ C ∈ 𝒞, ∃ g ∈ M, g ∈ C.edges := by
    intro β₁ δ₁ hNv₁ hHit₁
    let H := edgeReduce G u v α β₁ γ δ₁
    obtain ⟨⟨_, huα, _, huγ, huδ₁, hvα, _, hvγ, hvδ₁, _, _, _, _, _, _⟩,
      ⟨hna_αβ₁, _, _, _, _, hna_γδ₁⟩⟩ :=
      hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv₁
    have hα'_ne_β₁ : α' ≠ β₁ := fun h ↦ hna_αβ₁ (h ▸ he)
    have hα : α ≠ u ∧ α ≠ v := ⟨huα.symm, hvα.symm⟩
    have hγ : γ ≠ u ∧ γ ≠ v := ⟨huγ.symm, hvγ.symm⟩
    have hδ₁ : δ₁ ≠ u ∧ δ₁ ≠ v := ⟨huδ₁.symm, hvδ₁.symm⟩
    have hα' : α' ≠ u ∧ α' ≠ v := ⟨hα'_ne_u, hα'_ne_v⟩
    have havoid : ∀ C ∈ 𝒞, ∀ x ∈ cycleVerts C, x ≠ u ∧ x ≠ v := fun C hC x hx ↦
      ⟨fun h ↦ hu_not C hC (h ▸ hx), fun h ↦ hv_not C hC (h ▸ hx)⟩
    obtain ⟨liftC, h𝒞', hlift_e, _⟩ :=
      disjointCircuitCollection_lift_subtype (H := H) (fun _ _ h ↦ Or.inl h) h𝒞 havoid
    let e' : Sym2 {z : V // z ≠ u ∧ z ≠ v} := s(⟨α, hα⟩, ⟨α', hα'⟩)
    obtain ⟨M', hM', he'M', hhit'⟩ := hHit₁ e' (Or.inl he) _ h𝒞'
    obtain ⟨hPM, heM, hkeep, _⟩ :=
      edgeReduce_extend_pm hG h5 huv hNu hNv₁ hα' hα'_ne_β₁ hM' hα hγ hδ₁ he'M'
    refine ⟨edgeReduceExtendPM u v γ δ₁ hγ hδ₁ M', hPM, heM, fun C hC ↦ ?_⟩
    obtain ⟨g, hgM', hgC'⟩ := hhit' (liftC C hC) ⟨C, hC, rfl⟩
    obtain ⟨f, hfC, hgf⟩ := (hlift_e C hC g).mp hgC'
    have hg_ne : g ≠ s(⟨γ, hγ⟩, ⟨δ₁, hδ₁⟩) := fun h ↦ by
      have hf_eq : f = s(γ, δ₁) := hgf.symm.trans (by rw [h]; rfl)
      have hmem : s(γ, δ₁) ∈ G.edgeSet := hf_eq ▸ C.edges_subset_edgeSet hfC
      exact hna_γδ₁ hmem
    exact ⟨f, hgf ▸ hkeep g hgM' hg_ne, hfC⟩
  rcases hHit with h1 | h2
  · exact hlift_side hNv h1
  · exact hlift_side (by rw [hNv]; ext x; simp; tauto) h2

/-- If `G` fails circuit-hitting at `e = s(α, α')` on `𝒞` (which avoids all edges at distance 2
from `e`) and at least one of the two reductions at `uv` has `HasCircuitHitting`, then some
circuit `C ∈ 𝒞` passes through `v` using both `vβ` and `vδ`. -/
theorem claim5_vert_traversed_and_edges [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {u v α β γ δ α' : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    (he : G.Adj α α') (hα'_ne_u : α' ≠ u) (hα'_ne_v : α' ≠ v)
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    (hno2 : ∀ f (hf : f ∈ G.edgeSet),
      G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hf⟩ = 2 → ∀ C ∈ 𝒞, f ∉ C.edges)
    (hfail : ¬ ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(α, α') ∈ M ∧
      ∀ C ∈ 𝒞, ∃ g ∈ M, g ∈ C.edges)
    (hHit : HasCircuitHitting (edgeReduce G u v α β γ δ) ∨
      HasCircuitHitting (edgeReduce G u v α δ γ β)) :
    ∃ C ∈ 𝒞, s(v, β) ∈ C.edges ∧ s(v, δ) ∈ C.edges := by
  have hex : ∃ C ∈ 𝒞, v ∈ cycleVerts C := by
    by_contra! hall
    exact hfail (claim5_hit_of_not_mem_cycleVerts hG h5 huv hNu hNv he hα'_ne_u hα'_ne_v h𝒞
      hno2 hall hHit)
  obtain ⟨C, hC, hvC⟩ := hex
  have hnoLe2 := hG.no_edge_dist_le_two_of_no_edge_dist_two h5 he hno2
  have huα_adj : G.Adj u α := by rw [← mem_neighborSet, hNu]; simp
  have huv_not : s(v, u) ∉ C.edges := fun h ↦ by
    have hle : G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨s(v, u), huv.symm⟩ ≤ 2 :=
      lineGraph_edist_le_two_of_adj_shared he huv.symm huα_adj.symm α u
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        (Sym2.mem_mk_right _ _)
    exact hnoLe2 s(v, u) huv.symm hle C hC h
  have hvc := incident_cycle_edges_two_of_cubic hG hNv hvC
  rcases hvc with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h2, h3, _⟩
  · exact (huv_not h1).elim
  · exact (huv_not h1).elim
  · exact ⟨C, hC, h2, h3⟩

end Claim4And5

/-! ### 5. Exclusion of Five-Cycles Containing the Prescribed Edge -/

section Claim6

variable {V : Type*}

/-- If no edge at line-graph distance at most 2 from `e = s(α, α')` lies in `𝒞`, and every vertex
at distance 2 from an endvertex of `e` is traversed by some circuit in `𝒞`, then `e` does not
belong to any 5-cycle of `G`. -/
theorem claim6_no_fiveCycle_through_e {G : SimpleGraph V} (hG : IsCubic G)
    {α α' : V} (he : G.Adj α α')
    {𝒞 : Set (SimpleCycle G)}
    (hnoLe2 : ∀ f (hf : f ∈ G.edgeSet),
      G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨f, hf⟩ ≤ 2 → ∀ C ∈ 𝒞, f ∉ C.edges)
    (htrav : ∀ a u v : V, a ∈ s(α, α') → G.Adj a u → G.Adj u v →
      u ∉ s(α, α') → v ∉ s(α, α') → ∃ C ∈ 𝒞, v ∈ cycleVerts C)
    (C₅ : SimpleCycle G) (hC₅ : C₅.length = 5) :
    s(α, α') ∉ C₅.edges := by
  intro heC₅
  obtain ⟨c, hc, hαα', rest, hc_eq, hCc⟩ := walk_cycle_orient_first_edge heC₅
  have hlen : c.length = 5 := by
    have := SimpleCycle.length_ofWalk c hc; rw [hCc, hC₅] at this; exact this.symm
  match rest with
  | .cons (v := t₃) h₂₃ (.cons (v := t₄) h₃₄ (.cons (v := t₅) h₄₅ (.cons h₅₁ .nil))) =>
    have hnd := hc.support_nodup; rw [hc_eq] at hnd
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
    have ht₃_not : t₃ ∉ s(α, α') := by simp [Sym2.mem_iff, hnd.2.1.2.2, Ne.symm hnd.1.1]
    have ht₄_not : t₄ ∉ s(α, α') := by simp [Sym2.mem_iff, hnd.2.2.1.2, Ne.symm hnd.1.2.1]
    obtain ⟨C, hC, ht₄C⟩ := htrav α' t₃ t₄ (Sym2.mem_mk_right _ _) h₂₃ h₃₄ ht₃_not ht₄_not
    obtain ⟨a, b, d, _, _, _, hN4⟩ := hG.exists_three_neighbors t₄
    have ht₃_mem : t₃ ∈ ({a, b, d} : Set V) := by rw [← hN4]; exact h₃₄.symm
    have ht₅_mem : t₅ ∈ ({a, b, d} : Set V) := by rw [← hN4]; exact h₄₅
    have ht₃₅_ne : t₃ ≠ t₅ := hnd.2.1.2.1
    have h34_not : s(t₄, t₃) ∉ C.edges := fun h ↦ by
      have hle : G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨s(t₄, t₃), h₃₄.symm⟩ ≤ 2 :=
        lineGraph_edist_le_two_of_adj_shared he h₃₄.symm h₂₃ α' t₃
          (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
          (Sym2.mem_mk_right _ _)
      exact hnoLe2 s(t₄, t₃) h₃₄.symm hle C hC h
    have h45_not : s(t₄, t₅) ∉ C.edges := fun h ↦ by
      have hle : G.lineGraph.edist ⟨s(α, α'), he⟩ ⟨s(t₄, t₅), h₄₅⟩ ≤ 2 :=
        lineGraph_edist_le_two_of_adj_shared he h₄₅ h₅₁.symm α t₅
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
          (Sym2.mem_mk_right _ _)
      exact hnoLe2 s(t₄, t₅) h₄₅ hle C hC h
    have h4c := incident_cycle_edges_two_of_cubic hG hN4 ht₄C
    rcases ht₃_mem with rfl | rfl | rfl <;> rcases ht₅_mem with rfl | rfl | rfl
    all_goals first | exact ht₃₅_ne rfl | (rcases h4c with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      tauto)
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp [hc_eq] at hlen

end Claim6

end Papers.arxiv_2309_06944
