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

public import Papers.arxiv_2309_06944.FourCutOps
public import Papers.arxiv_2309_06944.ThreeCut

import Mathlib.Tactic.FinCases

/-!
# Cyclic 4-Edge-Cut Cycle Splitting and General 4-Cut Circuit-Hitting Lifting

Formalization of cycle lifting and splitting across a 4-edge-cut into `fourCutGlue`, together
with circuit-hitting lifting across a general cyclic 4-edge-cut (both the edge-in-cut case and
the edge-in-side case) from Section 3 of arXiv:2309.06944.

## Main declarations
- `cycle_verts_subset_or_compl_of_disjoint_edgeCut`
- `fourCutGlue_liftCycle_exists`, `fourCutGlue_liftInsideCircuits`,
  `fourCutGlue_insert_crossing_isDisjoint`, `fourCutGlue_liftTwoCrossingCycle_exists`,
  `fourCutGlue_crossing_cases`, `fourCutGlue_crossing_atMostOne_of_avoid`,
  `fourCutGlue_exists_pairing_avoiding_ft`
- `IsCubic.hasCircuitHitting_of_cyclicFourCut_of_no_fourCycle`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (general 4-edge-cut case, lines 367–389):
  `IsCubic.hasCircuitHitting_of_cyclicFourCut_of_no_fourCycle`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Cycle Lifting and Splitting Across a 4-Edge-Cut -/

section FourCutCycleSplitting

variable {V : Type*}

private lemma fin4_cov {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (k : Fin 4) :
    k = p ∨ k = q ∨ k = r ∨ k = s := by
  have huniv : ({p, q, r, s} : Finset (Fin 4)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hpq, hpr, hps, hqr, hqs, hrs])
  simpa using (huniv.symm ▸ Finset.mem_univ k : k ∈ ({p, q, r, s} : Finset (Fin 4)))

private lemma fin4_complete_pair {p q : Fin 4} (hpq : p ≠ q) :
    ∃ r s : Fin 4, p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
      ∀ k : Fin 4, k = p ∨ k = q ∨ k = r ∨ k = s := by
  fin_cases p <;> fin_cases q <;> first | exact (hpq rfl).elim | decide

private lemma mem_verts_of_mem_support_cycle_fc {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) {v : V} (hv : v ∈ c.support) : v ∈ cycleVerts (SimpleCycle.ofWalk c hc) := by
  have hinc : ∀ {a b : V} (r : G.Walk a b), v ∈ r.support → v = a ∨ ∃ e ∈ r.edges, v ∈ e := by
    intro a b r; induction r with
    | nil => intro h; exact Or.inl (by simpa using h)
    | @cons a₁ b₁ _ _ s ih =>
      intro h; rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ h) with rfl | hs
      · exact Or.inl rfl
      · exact (ih hs).elim (fun h ↦ Or.inr ⟨s(a₁, b₁), by simp, h ▸ Sym2.mem_mk_right _ _⟩)
          fun ⟨e, he, hve⟩ ↦ Or.inr ⟨e, by simp [he], hve⟩
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ w _ hadj q =>
    exact (hinc (Walk.cons hadj q) hv).elim
      (fun h ↦ ⟨s(v, w), by simp [h], Sym2.mem_mk_left v w⟩) fun ⟨e, he, hve⟩ ↦ ⟨e, he, hve⟩

private lemma mem_support_of_mem_verts_ofWalk_fc {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) {v : V} (hv : v ∈ cycleVerts (SimpleCycle.ofWalk c hc)) : v ∈ c.support := by
  obtain ⟨e, he, hve⟩ := hv
  induction e using Sym2.inductionOn with
  | _ a b =>
    exact (Sym2.mem_iff.mp hve).elim
      (· ▸ c.fst_mem_support_of_mem_edges he) (· ▸ c.snd_mem_support_of_mem_edges he)

private lemma walk_mem_of_no_crosses_fc {G : SimpleGraph V} {T : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ T) (hno : ∀ e ∈ p.edges, ¬ e.Crosses T) :
    ∀ z ∈ p.support, z ∈ T := by
  induction p with
  | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | @cons x y _ _ q ih =>
    intro z hz
    have hy : y ∈ T := by
      have hxy := hno s(x, y) (by simp); rw [Sym2.crosses_mk_iff] at hxy
      by_contra hy; exact hxy (Or.inl ⟨ha, hy⟩)
    rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hz) with rfl | hzq
    · exact ha
    · exact ih hy (fun e he ↦ hno e (by simp [he])) z hzq

/-- A simple cycle disjoint from an edge-cut `edgeCut G S` lies entirely inside `S` or entirely
inside `Sᶜ`. -/
theorem cycle_verts_subset_or_compl_of_disjoint_edgeCut {G : SimpleGraph V} {S : Set V}
    {C : SimpleCycle G} (hdisj : Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S)) :
    cycleVerts C ⊆ S ∨ cycleVerts C ⊆ Sᶜ := by
  classical
  have hside : ∀ {T : Set V}, Disjoint (C.edges : Set (Sym2 V)) (edgeCut G T) →
      ∀ {v₀ : V}, v₀ ∈ cycleVerts C → v₀ ∈ T → cycleVerts C ⊆ T := by
    intro T hT v₀ hv₀C hv₀T
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    have hv₀_supp : v₀ ∈ c.support := mem_support_of_mem_verts_ofWalk_fc c hc hv₀C
    have hc'_eq := SimpleCycle.ofWalk_rotate c hc hv₀_supp
    have hno : ∀ e ∈ (c.rotate v₀ hv₀_supp).edges, ¬ e.Crosses T := fun e he hcr ↦ by
      have he_edges : e ∈ ((SimpleCycle.ofWalk c hc).edges : Set (Sym2 V)) := by
        rw [← hc'_eq]; exact he
      exact Set.disjoint_left.mp hT he_edges
        ⟨(SimpleCycle.ofWalk c hc).edges_subset_edgeSet he_edges, hcr⟩
    exact fun v hv ↦ walk_mem_of_no_crosses_fc (c.rotate v₀ hv₀_supp) hv₀T hno v
      (mem_support_of_mem_verts_ofWalk_fc _ (hc.rotate hv₀_supp) (hc'_eq ▸ hv))
  have h3 := C.three_le_length; rw [SimpleCycle.length_def] at h3
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < C.edges.card)
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ha : a ∈ cycleVerts C := ⟨s(a, b), he, Sym2.mem_mk_left a b⟩
    by_cases haS : a ∈ S
    · exact Or.inl (hside hdisj ha haS)
    · exact Or.inr (hside (by rwa [edgeCut_compl]) ha haS)

private lemma disjoint_edgeCut_of_cycleVerts_subset {G : SimpleGraph V} {S : Set V}
    {C : SimpleCycle G} (hCS : cycleVerts C ⊆ S) :
    Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S) := by
  rw [Set.disjoint_left]; intro e he hcut
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact (Sym2.crosses_mk_iff.mp hcut.2).elim
      (fun ⟨_, h⟩ ↦ h (hCS ⟨s(x, y), he, Sym2.mem_mk_right x y⟩))
      (fun ⟨_, h⟩ ↦ h (hCS ⟨s(x, y), he, Sym2.mem_mk_left x y⟩))

private def fourCutGlueInlHom (G : SimpleGraph V) (S : Set V) (a b c d : {x : V // x ∈ S}) :
    G.induce S →g fourCutGlue G S a b c d := ⟨Sum.inl, fun h ↦ h⟩

private lemma induce_support_map {G : SimpleGraph V} {S : Set V} {u v : V} (p : G.Walk u v)
    (hp : ∀ z ∈ p.support, z ∈ S) : (p.induce S hp).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [Walk.induce_cons]

private lemma map_induce_mem_edges_iff {G : SimpleGraph V} {S : Set V} {a b c d : {x : V // x ∈ S}}
    {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ S)
    (e : Sym2 ({x : V // x ∈ S} ⊕ Bool)) :
    e ∈ ((p.induce S hp).map (fourCutGlueInlHom G S a b c d)).edges ↔
      ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ p.edges := by
  rw [Walk.edges_map, List.mem_map]
  have hmap : (p.induce S hp).edges.map (Sym2.map Subtype.val) = p.edges := by
    induction p with
    | nil => rfl
    | cons _ q ih => simp [Walk.induce_cons, ih]
  have hind : ∀ e₀ : Sym2 {z : V // z ∈ S}, e₀ ∈ (p.induce S hp).edges ↔
      Sym2.map Subtype.val e₀ ∈ p.edges := fun e₀ ↦ by
    rw [← hmap, List.mem_map]
    exact ⟨fun h ↦ ⟨e₀, h, rfl⟩,
      fun ⟨e₁, h1, h2⟩ ↦ (Sym2.map.injective Subtype.val_injective h2) ▸ h1⟩
  refine ⟨fun ⟨e₀, he₀, hm⟩ ↦ ?_, fun ⟨x, y, heq, hxy⟩ ↦ ⟨s(x, y), (hind _).mpr hxy, heq.symm⟩⟩
  induction e₀ using Sym2.inductionOn with
  | _ x y => exact ⟨x, y, hm.symm, (hind s(x, y)).mp he₀⟩

/-- Any simple cycle of `G` whose vertices all lie in `S` lifts via `Sum.inl` to a simple cycle of
`fourCutGlue G S a b c d`. -/
theorem fourCutGlue_liftCycle_exists {G : SimpleGraph V} {S : Set V} (a b c d : {x : V // x ∈ S})
    {D : SimpleCycle G} (hDS : cycleVerts D ⊆ S) :
    ∃ D' : SimpleCycle (fourCutGlue G S a b c d),
      (∀ e, e ∈ D'.edges ↔ ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧
        s(x.1, y.1) ∈ D.edges) ∧
      cycleVerts D' = Sum.inl '' {x : {z : V // z ∈ S} | x.1 ∈ cycleVerts D} := by
  classical
  obtain ⟨u, w, hw, rfl⟩ := D.exists_ofWalk_eq
  have hsupp : ∀ z ∈ w.support, z ∈ S := fun z hz ↦ hDS (mem_verts_of_mem_support_cycle_fc w hw hz)
  have hw'_cyc : ((w.induce S hsupp).map (fourCutGlueInlHom G S a b c d)).IsCycle :=
    (Walk.IsCycle.of_map (f := (Embedding.induce S).toHom) (by simpa using hw)).map
      Sum.inl_injective
  let D' := SimpleCycle.ofWalk ((w.induce S hsupp).map (fourCutGlueInlHom G S a b c d)) hw'_cyc
  have hedge : ∀ e, e ∈ D'.edges ↔ ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧
      s(x.1, y.1) ∈ (SimpleCycle.ofWalk w hw).edges := fun e ↦
    (SimpleCycle.mem_edges_ofWalk_iff _ hw'_cyc e).trans (map_induce_mem_edges_iff w hsupp e)
  refine ⟨D', hedge, ?_⟩
  ext v; simp only [mem_cycleVerts_iff, hedge, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, ⟨x, y, rfl, hxy⟩, hv⟩ ↦ (Sym2.mem_iff.mp hv).elim
      (fun h ↦ ⟨x, ⟨s(x.1, y.1), hxy, Sym2.mem_mk_left _ _⟩, h.symm⟩)
      (fun h ↦ ⟨y, ⟨s(x.1, y.1), hxy, Sym2.mem_mk_right _ _⟩, h.symm⟩),
    fun ⟨x, ⟨e, he, hxe⟩, hv⟩ ↦ by
      subst hv; induction e using Sym2.inductionOn with
      | _ p q =>
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact ⟨s(Sum.inl x, Sum.inl ⟨q, hDS ⟨s(x.1, q), he, Sym2.mem_mk_right _ _⟩⟩),
            ⟨x, _, rfl, he⟩, Sym2.mem_mk_left _ _⟩
        · exact ⟨s(Sum.inl ⟨p, hDS ⟨s(p, x.1), he, Sym2.mem_mk_left _ _⟩⟩, Sum.inl x),
            ⟨_, x, rfl, he⟩, Sym2.mem_mk_right _ _⟩⟩

/-- Lifting all circuits of a disjoint collection `𝒞` that lie inside `S` yields a disjoint circuit
collection in `fourCutGlue G S a b c d` whose vertices lie strictly in `Sum.inl '' S`. -/
theorem fourCutGlue_liftInsideCircuits {G : SimpleGraph V} {S : Set V}
    (a b c d : {x : V // x ∈ S}) {𝒞 : Set (SimpleCycle G)}
    (h𝒞 : IsDisjointCircuitCollection G 𝒞) :
    ∃ 𝒞' : Set (SimpleCycle (fourCutGlue G S a b c d)),
      IsDisjointCircuitCollection (fourCutGlue G S a b c d) 𝒞' ∧
      (∀ D' ∈ 𝒞', ∃ D ∈ 𝒞, cycleVerts D ⊆ S ∧
        cycleVerts D' = Sum.inl '' {x : {z : V // z ∈ S} | x.1 ∈ cycleVerts D}) ∧
      (∀ D ∈ 𝒞, cycleVerts D ⊆ S → ∃ D' ∈ 𝒞',
        ∀ e ∈ D'.edges, ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧
          s(x.1, y.1) ∈ D.edges) := by
  classical
  let 𝒞' : Set (SimpleCycle (fourCutGlue G S a b c d)) :=
    {D' | ∃ (D : SimpleCycle G) (h : D ∈ 𝒞 ∧ cycleVerts D ⊆ S),
      D' = (fourCutGlue_liftCycle_exists a b c d h.2).choose}
  refine ⟨𝒞', ?_, fun _ ⟨D, h, hD'⟩ ↦ ⟨D, h.1, h.2, hD' ▸
      (fourCutGlue_liftCycle_exists a b c d h.2).choose_spec.2⟩,
    fun D hD hDS ↦ ⟨_, ⟨D, ⟨hD, hDS⟩, rfl⟩,
      fun e he ↦ ((fourCutGlue_liftCycle_exists a b c d hDS).choose_spec.1 e).mp he⟩⟩
  rintro _ ⟨D₁, h₁, rfl⟩ _ ⟨D₂, h₂, rfl⟩ hne
  have hneD : D₁ ≠ D₂ := fun h ↦ by subst h; exact hne rfl
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  rw [(fourCutGlue_liftCycle_exists a b c d h₁.2).choose_spec.2] at hz₁
  rw [(fourCutGlue_liftCycle_exists a b c d h₂.2).choose_spec.2] at hz₂
  obtain ⟨x₁, hx₁, rfl⟩ := hz₁; obtain ⟨x₂, hx₂, heq⟩ := hz₂
  exact Set.disjoint_left.mp (h𝒞 h₁.1 h₂.1 hneD) hx₁
    ((congrArg Subtype.val (Sum.inl.inj heq)) ▸ hx₂)

/-- Inserting a lifted crossing circuit `D'` (whose `Sum.inl` vertices belong to a crossing
circuit `DX ∈ 𝒞`) into the lifted interior collection `𝒞'_in` preserves vertex-disjointness. -/
theorem fourCutGlue_insert_crossing_isDisjoint {G : SimpleGraph V} {S : Set V}
    {a b c d : {x : V // x ∈ S}} {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    {𝒞'_in : Set (SimpleCycle (fourCutGlue G S a b c d))}
    (h𝒞'_in : IsDisjointCircuitCollection (fourCutGlue G S a b c d) 𝒞'_in)
    (h𝒞'_v : ∀ C' ∈ 𝒞'_in, ∃ C ∈ 𝒞, cycleVerts C ⊆ S ∧
      cycleVerts C' = Sum.inl '' {x : {z : V // z ∈ S} | x.1 ∈ cycleVerts C})
    {DX : SimpleCycle G} (hDX : DX ∈ 𝒞)
    (hndDX : ¬ Disjoint (DX.edges : Set (Sym2 V)) (edgeCut G S))
    {D' : SimpleCycle (fourCutGlue G S a b c d)}
    (hD'_v : ∀ z ∈ cycleVerts D', (∃ p : Bool, z = Sum.inr p) ∨
      ∃ x : {v : V // v ∈ S}, z = Sum.inl x ∧ x.1 ∈ cycleVerts DX) :
    IsDisjointCircuitCollection (fourCutGlue G S a b c d) (insert D' 𝒞'_in) := by
  have hdisj : ∀ C' ∈ 𝒞'_in, Disjoint (cycleVerts C') (cycleVerts D') := fun C' hC' ↦ by
    obtain ⟨C, hC, hCS, hC'v⟩ := h𝒞'_v C' hC'
    have hneC : C ≠ DX := fun h ↦ by
      subst h; exact hndDX (disjoint_edgeCut_of_cycleVerts_subset hCS)
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    rw [hC'v] at hz₁; obtain ⟨x₁, hx₁, rfl⟩ := hz₁
    rcases hD'_v _ hz₂ with ⟨_, h⟩ | ⟨x₂, heq, hx₂⟩
    · cases h
    · exact Set.disjoint_left.mp (h𝒞 hC hDX hneC) hx₁
        ((congrArg Subtype.val (Sum.inl.inj heq)) ▸ hx₂)
  intro C₁ hC₁ C₂ hC₂ hne
  rcases hC₁ with rfl | hC₁ <;> rcases hC₂ with rfl | hC₂
  · exact (hne rfl).elim
  · exact (hdisj C₂ hC₂).symm
  · exact hdisj C₁ hC₁
  · exact h𝒞'_in hC₁ hC₂ hne

private lemma exists_cycle_walk_starting_edge_aux_fc {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) (c₁ : G.Walk x x) (hc₁ : c₁.IsCycle) (hmem₁ : s(x, y) ∈ c₁.edges) :
    ∃ (q : G.Walk y x) (hc : (Walk.cons hxy q).IsCycle),
      SimpleCycle.ofWalk (Walk.cons hxy q) hc = SimpleCycle.ofWalk c₁ hc₁ := by
  classical
  cases c₁ with
  | nil => exact (hc₁.ne_nil rfl).elim
  | @cons _ z _ hxz q₁ =>
    by_cases hzy : z = y
    · subst hzy; exact ⟨q₁, hc₁, rfl⟩
    · have hq₁_path : q₁.IsPath := ((Walk.cons_isCycle_iff q₁ hxz).mp hc₁).1
      have hmem_q₁ : s(x, y) ∈ q₁.edges := by
        simp only [Walk.edges_cons, List.mem_cons] at hmem₁
        exact hmem₁.resolve_left fun h ↦
          (Sym2.eq_iff.mp h).elim (fun h' ↦ hzy h'.2.symm) (fun h' ↦ hxz.ne h'.1)
      have hmem_rev : s(x, y) ∈ q₁.reverse.edges := by rwa [Walk.edges_reverse, List.mem_reverse]
      have hrev_path : q₁.reverse.IsPath := hq₁_path.reverse
      cases hqr : q₁.reverse with
      | nil => exact (hxz.ne rfl).elim
      | @cons _ w _ hxw r =>
        have hr_supp : x ∉ r.support := by
          have := hrev_path.support_nodup
          rw [hqr, Walk.support_cons, List.nodup_cons] at this; exact this.1
        rw [hqr, Walk.edges_cons, List.mem_cons] at hmem_rev
        have hwy : w = y := (Sym2.eq_iff.mp (hmem_rev.resolve_right
          (fun h ↦ hr_supp (r.fst_mem_support_of_mem_edges h)))).elim
          (fun h' ↦ h'.2.symm) (fun h' ↦ (hxw.ne h'.1).elim)
        subst hwy
        have hrev_eq : (Walk.cons hxz q₁).reverse = Walk.cons hxw (r.concat hxz.symm) := by
          rw [Walk.reverse_cons, hqr, Walk.concat_eq_append]; rfl
        refine ⟨r.concat hxz.symm, hrev_eq ▸ hc₁.reverse, ?_⟩
        rw [← SimpleCycle.ofWalk_reverse (Walk.cons hxz q₁) hc₁]
        ext e; simp only [SimpleCycle.mem_edges_ofWalk_iff, hrev_eq]

private lemma exists_cycle_walk_starting_edge_fc {G : SimpleGraph V} {C : SimpleCycle G}
    {x y : V} (hxy : G.Adj x y) (hmem : s(x, y) ∈ C.edges) :
    ∃ (q : G.Walk y x) (hc : (Walk.cons hxy q).IsCycle),
      SimpleCycle.ofWalk (Walk.cons hxy q) hc = C := by
  classical
  obtain ⟨u, c₀, hc₀, rfl⟩ := C.exists_ofWalk_eq
  have hx_supp : x ∈ c₀.support := c₀.fst_mem_support_of_mem_edges hmem
  have hC₁ := SimpleCycle.ofWalk_rotate c₀ hc₀ hx_supp
  have hmem₁ : s(x, y) ∈ (c₀.rotate x hx_supp).edges := by
    rw [← SimpleCycle.mem_edges_ofWalk_iff _ (hc₀.rotate hx_supp), hC₁]; exact hmem
  obtain ⟨q, hc, heq⟩ := exists_cycle_walk_starting_edge_aux_fc hxy _ (hc₀.rotate hx_supp) hmem₁
  exact ⟨q, hc, heq.trans hC₁⟩

private lemma walk_split_first_crossing {G : SimpleGraph V} {T : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ T) (hcr : ∃ e ∈ p.edges, e.Crosses T) :
    ∃ (u v : V) (huv : G.Adj u v) (p₁ : G.Walk a u) (p₂ : G.Walk v b),
      u ∈ T ∧ v ∉ T ∧ p = p₁.append (Walk.cons huv p₂) ∧ ∀ z ∈ p₁.support, z ∈ T := by
  induction p with
  | nil => rcases hcr with ⟨_, h, _⟩; simp at h
  | @cons x y _ hxy q ih =>
    by_cases hy : y ∈ T
    · obtain ⟨e, he, hce⟩ := hcr
      have hcr' : ∃ e ∈ q.edges, e.Crosses T := by
        rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ he) with rfl | hq
        · exact (Sym2.crosses_mk_iff.mp hce).elim (fun ⟨_, h⟩ ↦ (h hy).elim)
            (fun ⟨_, h⟩ ↦ (h ha).elim)
        · exact ⟨e, hq, hce⟩
      obtain ⟨u, v, huv, q₁, p₂, hu, hv, hq_eq, hq₁_mem⟩ := ih hy hcr'
      refine ⟨u, v, huv, Walk.cons hxy q₁, p₂, hu, hv, by rw [Walk.cons_append, ← hq_eq],
        fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hz) with rfl | hzq
      · exact ha
      · exact hq₁_mem z hzq
    · exact ⟨x, y, hxy, Walk.nil, q, ha, hy, rfl, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha⟩

private lemma exists_crosses_of_walk_endpoints {G : SimpleGraph V} {T : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ T) (hb : b ∉ T) : ∃ e ∈ p.edges, e.Crosses T := by
  by_contra! hno; exact hb (walk_mem_of_no_crosses_fc p ha hno b p.end_mem_support)

private lemma lifted_path_props {G : SimpleGraph V} {S : Set V} {a b c d u₁ u₂ : {x : V // x ∈ S}}
    (p : G.Walk u₁.1 u₂.1) (hp_path : p.IsPath) (hp_S : ∀ z ∈ p.support, z ∈ S) :
    ∃ p' : (fourCutGlue G S a b c d).Walk (Sum.inl u₁) (Sum.inl u₂),
      p'.IsPath ∧ (∀ q : Bool, Sum.inr q ∉ p'.support) ∧
      (∀ e, e ∈ p'.edges ↔ ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧
        s(x.1, y.1) ∈ p.edges) := by
  let f := fourCutGlueInlHom G S a b c d
  let p₀ := (p.induce S hp_S).map f
  have hu₁ : f ⟨u₁.1, hp_S u₁.1 p.start_mem_support⟩ = Sum.inl u₁ :=
    congrArg Sum.inl (Subtype.eta u₁ _)
  have hu₂ : f ⟨u₂.1, hp_S u₂.1 p.end_mem_support⟩ = Sum.inl u₂ :=
    congrArg Sum.inl (Subtype.eta u₂ _)
  let p' : (fourCutGlue G S a b c d).Walk (Sum.inl u₁) (Sum.inl u₂) := p₀.copy hu₁ hu₂
  have hp_ind_nd : (p.induce S hp_S).support.Nodup :=
    List.Nodup.of_map Subtype.val ((induce_support_map p hp_S).symm ▸ hp_path.support_nodup)
  have hp'_path : p'.IsPath := Walk.IsPath.mk' (by
    rw [show p'.support = p₀.support from Walk.support_copy p₀ hu₁ hu₂, Walk.support_map]
    exact hp_ind_nd.map Sum.inl_injective)
  refine ⟨p', hp'_path, fun q hmem ↦ ?_, fun e ↦ ?_⟩
  · rw [show p'.support = p₀.support from Walk.support_copy p₀ hu₁ hu₂,
      Walk.support_map, List.mem_map] at hmem
    rcases hmem with ⟨_, _, h⟩; cases h
  · rw [show p'.edges = p₀.edges from Walk.edges_copy p₀ hu₁ hu₂]
    exact map_induce_mem_edges_iff p hp_S e

private lemma closePathSameBool {G : SimpleGraph V} {S : Set V} {a b c d u₁ u₂ : {x : V // x ∈ S}}
    (hne : u₁ ≠ u₂) (p : G.Walk u₁.1 u₂.1) (hp_path : p.IsPath) (hp_S : ∀ z ∈ p.support, z ∈ S)
    (b₀ : Bool) (h1 : (fourCutGlue G S a b c d).Adj (Sum.inl u₁) (Sum.inr b₀))
    (h2 : (fourCutGlue G S a b c d).Adj (Sum.inl u₂) (Sum.inr b₀)) :
    ∃ D' : SimpleCycle (fourCutGlue G S a b c d),
      (∀ e, e ∈ D'.edges ↔ e = s(Sum.inl u₁, Sum.inr b₀) ∨ e = s(Sum.inl u₂, Sum.inr b₀) ∨
        ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ p.edges) ∧
      (∀ z ∈ cycleVerts D', z = Sum.inr b₀ ∨
        ∃ x : {v : V // v ∈ S}, z = Sum.inl x ∧ x.1 ∈ p.support) := by
  obtain ⟨p', hp'_path, hnot_b, hp'_e⟩ := lifted_path_props (a := a) (b := b) (c := c) (d := d)
    p hp_path hp_S
  let q' := p'.concat h2
  have hq'_path : q'.IsPath := by
    refine Walk.IsPath.mk' ?_; rw [Walk.support_concat, List.nodup_append]
    refine ⟨hp'_path.support_nodup, List.nodup_singleton _, fun z hz y hy heq ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst heq; exact hnot_b b₀ hz
  have hnot_1 : s(Sum.inr b₀, Sum.inl u₁) ∉ q'.edges := by
    simp only [q', Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · obtain ⟨_, _, heq, _⟩ := (hp'_e _).mp h; simp at heq
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · exact hne (Sum.inl.inj h2)
  let D' := SimpleCycle.ofWalk (Walk.cons h1.symm q')
    ((Walk.cons_isCycle_iff q' h1.symm).mpr ⟨hq'_path, hnot_1⟩)
  have hs : s(Sum.inr b₀, Sum.inl u₁) = s(Sum.inl u₁, Sum.inr b₀) := Sym2.eq_swap
  have hedge : ∀ e, e ∈ D'.edges ↔ e = s(Sum.inl u₁, Sum.inr b₀) ∨
      e = s(Sum.inl u₂, Sum.inr b₀) ∨
      ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ p.edges := fun e ↦ by
    dsimp only [D', q']
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, Walk.edges_concat, List.mem_cons,
      List.concat_eq_append, List.mem_append, List.mem_singleton, hs, hp'_e]
    exact or_congr_right or_comm
  refine ⟨D', hedge, fun z ⟨e, he, hze⟩ ↦ ?_⟩
  rcases (hedge e).mp he with rfl | rfl | ⟨x, y, rfl, hxy⟩
  · exact (Sym2.mem_iff.mp hze).elim (fun h ↦ Or.inr ⟨u₁, h, p.start_mem_support⟩) Or.inl
  · exact (Sym2.mem_iff.mp hze).elim (fun h ↦ Or.inr ⟨u₂, h, p.end_mem_support⟩) Or.inl
  · exact (Sym2.mem_iff.mp hze).elim
      (fun h ↦ Or.inr ⟨x, h, p.fst_mem_support_of_mem_edges hxy⟩)
      (fun h ↦ Or.inr ⟨y, h, p.snd_mem_support_of_mem_edges hxy⟩)

private lemma closePathDiffBool {G : SimpleGraph V} {S : Set V} {a b c d u₁ u₂ : {x : V // x ∈ S}}
    (p : G.Walk u₁.1 u₂.1) (hp_path : p.IsPath) (hp_S : ∀ z ∈ p.support, z ∈ S)
    {b₁ b₂ : Bool} (hb : b₁ ≠ b₂)
    (h1 : (fourCutGlue G S a b c d).Adj (Sum.inl u₁) (Sum.inr b₁))
    (h2 : (fourCutGlue G S a b c d).Adj (Sum.inl u₂) (Sum.inr b₂)) :
    ∃ D' : SimpleCycle (fourCutGlue G S a b c d),
      (∀ e, e ∈ D'.edges ↔ e = s(Sum.inl u₁, Sum.inr b₁) ∨ e = s(Sum.inl u₂, Sum.inr b₂) ∨
        e = s(Sum.inr false, Sum.inr true) ∨
        ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ p.edges) ∧
      (∀ z ∈ cycleVerts D', z = Sum.inr b₁ ∨ z = Sum.inr b₂ ∨
        ∃ x : {v : V // v ∈ S}, z = Sum.inl x ∧ x.1 ∈ p.support) := by
  obtain ⟨p', hp'_path, hnot_b, hp'_e⟩ := lifted_path_props (a := a) (b := b) (c := c) (d := d)
    p hp_path hp_S
  have h21 : (fourCutGlue G S a b c d).Adj (Sum.inr b₂) (Sum.inr b₁) := hb.symm
  let q' := (p'.concat h2).concat h21
  have hq'_path : q'.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_concat, Walk.support_concat, List.append_assoc, List.nodup_append]
    refine ⟨hp'_path.support_nodup, by simp [List.nodup_cons, hb.symm], fun z hz y hy heq ↦ ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | rfl <;> subst heq <;> exact hnot_b _ hz
  have hnot_1 : s(Sum.inr b₁, Sum.inl u₁) ∉ q'.edges := by
    simp only [q', Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro ((h | h) | h)
    · obtain ⟨_, _, heq, _⟩ := (hp'_e _).mp h; simp at heq
    · simp [hb] at h
    · simp at h
  let D' := SimpleCycle.ofWalk (Walk.cons h1.symm q')
    ((Walk.cons_isCycle_iff q' h1.symm).mpr ⟨hq'_path, hnot_1⟩)
  have hft : (s(Sum.inr b₂, Sum.inr b₁) : Sym2 ({x : V // x ∈ S} ⊕ Bool)) =
      s(Sum.inr false, Sum.inr true) := by
    cases b₁ <;> cases b₂ <;> first | exact (hb rfl).elim | rfl | exact Sym2.eq_swap
  have hs : s(Sum.inr b₁, Sum.inl u₁) = s(Sum.inl u₁, Sum.inr b₁) := Sym2.eq_swap
  have hedge : ∀ e, e ∈ D'.edges ↔ e = s(Sum.inl u₁, Sum.inr b₁) ∨
      e = s(Sum.inl u₂, Sum.inr b₂) ∨ e = s(Sum.inr false, Sum.inr true) ∨
      ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ p.edges := fun e ↦ by
    dsimp only [D', q']
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, Walk.edges_concat, Walk.edges_concat,
      List.mem_cons, List.concat_eq_append, List.concat_eq_append, List.mem_append,
      List.mem_append, List.mem_singleton, List.mem_singleton, hs, hft, hp'_e]
    exact ⟨by rintro (h | (h | h) | h) <;> simp only [h, true_or, or_true],
      by rintro (h | h | h | h) <;> simp only [h, true_or, or_true]⟩
  refine ⟨D', hedge, fun z ⟨e, he, hze⟩ ↦ ?_⟩
  rcases (hedge e).mp he with rfl | rfl | rfl | ⟨x, y, rfl, hxy⟩
  · exact (Sym2.mem_iff.mp hze).elim (fun h ↦ Or.inr (Or.inr ⟨u₁, h, p.start_mem_support⟩)) Or.inl
  · exact (Sym2.mem_iff.mp hze).elim (fun h ↦ Or.inr (Or.inr ⟨u₂, h, p.end_mem_support⟩))
      (fun h ↦ Or.inr (Or.inl h))
  · rcases Sym2.mem_iff.mp hze with rfl | rfl <;> (cases b₁ <;> cases b₂ <;> simp at hb ⊢)
  · exact (Sym2.mem_iff.mp hze).elim
      (fun h ↦ Or.inr (Or.inr ⟨x, h, p.fst_mem_support_of_mem_edges hxy⟩))
      (fun h ↦ Or.inr (Or.inr ⟨y, h, p.snd_mem_support_of_mem_edges hxy⟩))

private lemma exists_side_path_of_crossing {G : SimpleGraph V} {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {w'' : Fin 4 → V} (hw''_out : ∀ k : Fin 4, w'' k ∉ S)
    (hadj : ∀ k : Fin 4, G.Adj (v' k).1 (w'' k))
    (hcut : edgeCut G S = {e | ∃ k : Fin 4, e = s((v' k).1, w'' k)})
    {D : SimpleCycle G} {k₀ : Fin 4} (hk₀ : s((v' k₀).1, w'' k₀) ∈ D.edges) :
    ∃ (i₁ i₂ : Fin 4) (p : G.Walk (v' i₁).1 (v' i₂).1),
      i₁ ≠ i₂ ∧ s((v' i₁).1, w'' i₁) ∈ D.edges ∧ s((v' i₂).1, w'' i₂) ∈ D.edges ∧
      p.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧ (∀ z ∈ p.support, z ∈ cycleVerts D) ∧
      (∀ e ∈ p.edges, e ∈ D.edges) := by
  classical
  obtain ⟨q, hc, hD_eq⟩ := exists_cycle_walk_starting_edge_fc (hadj k₀) hk₀
  rcases (Walk.cons_isCycle_iff q (hadj k₀)).mp hc with ⟨hq_path, hnot_k₀⟩
  have hcut_id : ∀ {x y : V}, G.Adj x y → x ∈ S → y ∉ S →
      ∃ k : Fin 4, x = (v' k).1 ∧ y = w'' k := fun {x y} hxy hx hy ↦ by
    have he : s(x, y) ∈ edgeCut G S := ⟨hxy, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hx, hy⟩)⟩
    rw [hcut] at he; obtain ⟨k, hk⟩ := he
    exact (Sym2.eq_iff.mp hk).elim (fun h ↦ ⟨k, h.1, h.2⟩) (fun h ↦ absurd (h.1 ▸ hx) (hw''_out k))
  have hcr_q := exists_crosses_of_walk_endpoints (T := Sᶜ) q (hw''_out k₀) (not_not.mpr (v' k₀).2)
  obtain ⟨u₁, w₁, h₁, r₁, q₁, hu₁, hw₁, hq_eq, _⟩ := walk_split_first_crossing q (hw''_out k₀) hcr_q
  have hw₁S : w₁ ∈ S := not_not.mp hw₁
  obtain ⟨i₁, hw₁_eq, hu₁_eq⟩ := hcut_id h₁.symm hw₁S hu₁
  have hi₁_mem : s((v' i₁).1, w'' i₁) ∈ D.edges := by
    have heq : s((v' i₁).1, w'' i₁) = s(u₁, w₁) := by rw [hw₁_eq, hu₁_eq, Sym2.eq_swap]
    rw [← hD_eq, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, hq_eq, Walk.edges_append,
      Walk.edges_cons, heq]; simp
  have hq₁_path : q₁.IsPath := by
    have hnd := hq_path.support_nodup
    rw [hq_eq, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
    exact Walk.IsPath.mk' hnd.2.1
  by_cases hq₁_cr : ∃ e ∈ q₁.edges, e.Crosses S
  · obtain ⟨w₂, u₂, h₂, p₁, _, hw₂S, hu₂Sc, hq₁_eq, hp₁_S⟩ :=
      walk_split_first_crossing q₁ hw₁S hq₁_cr
    obtain ⟨i₂, hw₂_eq, hu₂_eq⟩ := hcut_id h₂ hw₂S hu₂Sc
    have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by
      subst h; have hnd := hq_path.isTrail.edges_nodup
      rw [hq_eq, Walk.edges_append, Walk.edges_cons, List.nodup_append] at hnd
      have heq : s(u₁, w₁) = s(w₂, u₂) := by rw [hu₁_eq, hw₁_eq, hw₂_eq, hu₂_eq, Sym2.eq_swap]
      exact (List.nodup_cons.mp hnd.2.1).1 (by
        rw [hq₁_eq, Walk.edges_append, Walk.edges_cons, heq]; simp)
    have hi₂_mem : s((v' i₂).1, w'' i₂) ∈ D.edges := by
      have heq : s((v' i₂).1, w'' i₂) = s(w₂, u₂) := by rw [hw₂_eq, hu₂_eq]
      rw [← hD_eq, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, hq_eq, Walk.edges_append,
        Walk.edges_cons, hq₁_eq, Walk.edges_append, Walk.edges_cons, heq]; simp
    have hp₁_path : p₁.IsPath := by
      have hnd := hq₁_path.support_nodup
      rw [hq₁_eq, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
      exact Walk.IsPath.mk' hnd.1
    let p : G.Walk (v' i₁).1 (v' i₂).1 := p₁.copy hw₁_eq hw₂_eq
    refine ⟨i₁, i₂, p, hi₁₂, hi₁_mem, hi₂_mem, by simpa [p] using hp₁_path,
      fun z hz ↦ hp₁_S z (by simpa [p] using hz), fun z hz ↦ ?_, fun e he ↦ ?_⟩
    · rw [← hD_eq]; refine mem_verts_of_mem_support_cycle_fc (Walk.cons (hadj k₀) q) hc ?_
      rw [Walk.support_cons, hq_eq, Walk.support_append, Walk.support_cons, List.tail_cons, hq₁_eq,
        Walk.support_append, Walk.support_cons, List.tail_cons]
      simp [show z ∈ p₁.support by simpa [p] using hz]
    · rw [← hD_eq, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, hq_eq, Walk.edges_append,
        Walk.edges_cons, hq₁_eq, Walk.edges_append]
      simp [show e ∈ p₁.edges by simpa [p] using he]
  · push Not at hq₁_cr
    have hi₁_ne : i₁ ≠ k₀ := fun h ↦ by
      subst h; have heq : s((v' i₁).1, w'' i₁) = s(u₁, w₁) := by rw [hw₁_eq, hu₁_eq, Sym2.eq_swap]
      apply hnot_k₀; rw [hq_eq, Walk.edges_append, Walk.edges_cons, heq]; simp
    have hq₁_S : ∀ z ∈ q₁.support, z ∈ S := walk_mem_of_no_crosses_fc q₁ hw₁S hq₁_cr
    let p : G.Walk (v' i₁).1 (v' k₀).1 := q₁.copy hw₁_eq rfl
    refine ⟨i₁, k₀, p, hi₁_ne, hi₁_mem, hk₀, by simpa [p] using hq₁_path,
      fun z hz ↦ hq₁_S z (by simpa [p] using hz), fun z hz ↦ ?_, fun e he ↦ ?_⟩
    · rw [← hD_eq]; refine mem_verts_of_mem_support_cycle_fc (Walk.cons (hadj k₀) q) hc ?_
      rw [Walk.support_cons, hq_eq, Walk.support_append, Walk.support_cons, List.tail_cons]
      simp [show z ∈ q₁.support by simpa [p] using hz]
    · rw [← hD_eq, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, hq_eq, Walk.edges_append,
        Walk.edges_cons]
      simp [show e ∈ q₁.edges by simpa [p] using he]

private lemma exists_path_in_side_of_inter_two {G : SimpleGraph V} {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {w'' : Fin 4 → V} (hv'_inj : Function.Injective v')
    (hw''_out : ∀ k : Fin 4, w'' k ∉ S) (hadj : ∀ k : Fin 4, G.Adj (v' k).1 (w'' k))
    (hcut : edgeCut G S = {e | ∃ k : Fin 4, e = s((v' k).1, w'' k)})
    {D : SimpleCycle G} {i j : Fin 4}
    (hinter : (D.edges : Set (Sym2 V)) ∩ edgeCut G S = {s((v' i).1, w'' i), s((v' j).1, w'' j)}) :
    ∃ p : G.Walk (v' j).1 (v' i).1,
      p.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧ (∀ z ∈ p.support, z ∈ cycleVerts D) ∧
      (∀ x y : {z : V // z ∈ S}, s(x.1, y.1) ∈ p.edges → s(x.1, y.1) ∈ D.edges) := by
  have hmem_i : s((v' i).1, w'' i) ∈ D.edges :=
    ((Set.mem_inter_iff _ _ _).mp (hinter ▸ Set.mem_insert _ _)).1
  obtain ⟨a, b, p, hab, haD, hbD, hp_p, hp_S, hp_D, hp_e⟩ :=
    exists_side_path_of_crossing hw''_out hadj hcut hmem_i
  have hmem_ij : ∀ {k : Fin 4}, s((v' k).1, w'' k) ∈ D.edges → k = i ∨ k = j := fun {k} hk ↦ by
    have h1 : s((v' k).1, w'' k) ∈ (D.edges : Set (Sym2 V)) ∩ edgeCut G S :=
      ⟨hk, by rw [hcut]; exact ⟨k, rfl⟩⟩
    rw [hinter] at h1
    exact h1.elim
      (fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ Or.inl (hv'_inj (Subtype.ext h'.1)))
        (fun h' ↦ (hw''_out i (h'.1 ▸ (v' k).2)).elim))
      (fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ Or.inr (hv'_inj (Subtype.ext h'.1)))
        (fun h' ↦ (hw''_out j (h'.1 ▸ (v' k).2)).elim))
  rcases hmem_ij haD with rfl | rfl <;> rcases hmem_ij hbD with rfl | rfl
  · exact (hab rfl).elim
  · exact ⟨p.reverse, hp_p.reverse, fun z hz ↦ hp_S z (by simpa using hz),
      fun z hz ↦ hp_D z (by simpa using hz), fun x y hxy ↦ hp_e _ (by simpa using hxy)⟩
  · exact ⟨p, hp_p, hp_S, hp_D, fun _ _ h ↦ hp_e _ h⟩
  · exact (hab rfl).elim

/-- Any simple cycle of `G` crossing a 4-edge-cut `edgeCut G S` in exactly two edges lifts to a
simple cycle in `fourCutGlue G S a b c d` whose edges outside `G[S]` are the two corresponding
boundary edges (plus `s(Sum.inr false, Sum.inr true)` only when the two boundary vertices attach
to different endpoints of the glued edge). -/
theorem fourCutGlue_liftTwoCrossingCycle_exists {G : SimpleGraph V} {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {w'' : Fin 4 → V} (hv'_inj : Function.Injective v')
    (hw''_out : ∀ k : Fin 4, w'' k ∉ S) (hadj : ∀ k : Fin 4, G.Adj (v' k).1 (w'' k))
    (hcut : edgeCut G S = {e | ∃ k : Fin 4, e = s((v' k).1, w'' k)})
    {a b c d : {x : V // x ∈ S}}
    (hcov : ∀ u : {x : V // x ∈ S}, (∃ k : Fin 4, u = v' k) ↔ u = a ∨ u = b ∨ u = c ∨ u = d)
    {D : SimpleCycle G} {i j : Fin 4} (hij : i ≠ j)
    (hinter : (D.edges : Set (Sym2 V)) ∩ edgeCut G S = {s((v' i).1, w'' i), s((v' j).1, w'' j)}) :
    ∃ (D' : SimpleCycle (fourCutGlue G S a b c d)) (b₁ b₂ : Bool),
      (fourCutGlue G S a b c d).Adj (Sum.inl (v' i)) (Sum.inr b₁) ∧
      (fourCutGlue G S a b c d).Adj (Sum.inl (v' j)) (Sum.inr b₂) ∧
      (∀ e ∈ D'.edges,
        e = s(Sum.inl (v' i), Sum.inr b₁) ∨ e = s(Sum.inl (v' j), Sum.inr b₂) ∨
        (b₁ ≠ b₂ ∧ e = s(Sum.inr false, Sum.inr true)) ∨
        ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ D.edges) ∧
      (∀ z ∈ cycleVerts D',
        z = Sum.inr b₁ ∨ z = Sum.inr b₂ ∨
        ∃ x : {v : V // v ∈ S}, z = Sum.inl x ∧ x.1 ∈ cycleVerts D) := by
  classical
  obtain ⟨p, hp_path, hp_S, hp_D, hp_edges⟩ :=
    exists_path_in_side_of_inter_two hv'_inj hw''_out hadj hcut hinter
  let bOf : {x : V // x ∈ S} → Bool := fun u ↦ if u = c ∨ u = d then true else false
  have hAdj_b : ∀ k : Fin 4,
      (fourCutGlue G S a b c d).Adj (Sum.inl (v' k)) (Sum.inr (bOf (v' k))) := fun k ↦ by
    have hk := (hcov (v' k)).mp ⟨k, rfl⟩
    by_cases hcd' : v' k = c ∨ v' k = d
    · simp only [bOf, hcd', ↓reduceIte, fourCutGlue_adj_inl_inr]
    · simp only [bOf, hcd', ↓reduceIte, fourCutGlue_adj_inl_inr]; tauto
  let b₁ := bOf (v' i); let b₂ := bOf (v' j)
  by_cases hbe : b₁ = b₂
  · obtain ⟨D', hDe, hDv⟩ := closePathSameBool (a := a) (b := b) (c := c) (d := d)
      (fun h ↦ hij (hv'_inj h).symm) p hp_path hp_S b₁ (hbe ▸ hAdj_b j) (hAdj_b i)
    refine ⟨D', b₁, b₂, hAdj_b i, hAdj_b j, fun e he ↦ ?_, fun z hz ↦ ?_⟩
    · rcases (hDe e).mp he with rfl | rfl | ⟨x, y, rfl, hxy⟩
      · exact Or.inr (Or.inl (by rw [hbe]))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr ⟨x, y, rfl, hp_edges x y hxy⟩))
    · exact (hDv z hz).elim (fun h ↦ Or.inl h)
        fun ⟨x, hx1, hx2⟩ ↦ Or.inr (Or.inr ⟨x, hx1, hp_D _ hx2⟩)
  · obtain ⟨D', hDe, hDv⟩ := closePathDiffBool (a := a) (b := b) (c := c) (d := d)
      p hp_path hp_S (Ne.symm hbe) (hAdj_b j) (hAdj_b i)
    refine ⟨D', b₁, b₂, hAdj_b i, hAdj_b j, fun e he ↦ ?_, fun z hz ↦ ?_⟩
    · rcases (hDe e).mp he with rfl | rfl | rfl | ⟨x, y, rfl, hxy⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl ⟨hbe, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, y, rfl, hp_edges x y hxy⟩))
    · rcases hDv z hz with rfl | rfl | ⟨x, rfl, hx⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨x, rfl, hp_D _ hx⟩)

private lemma cycle_inter_fourCut_two_or_four {G : SimpleGraph V} {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {w'' : Fin 4 → V} (hv'_inj : Function.Injective v')
    (hw''_out : ∀ k : Fin 4, w'' k ∉ S)
    (hcut : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, w'' i)})
    {D : SimpleCycle G} (hnd : ¬ Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)) :
    (∃ i j : Fin 4, i ≠ j ∧
        (D.edges : Set (Sym2 V)) ∩ edgeCut G S = {s((v' i).1, w'' i), s((v' j).1, w'' j)}) ∨
      edgeCut G S ⊆ (D.edges : Set (Sym2 V)) := by
  have hrange : edgeCut G S = Set.range (fun i : Fin 4 ↦ s((v' i).1, w'' i)) := by
    rw [hcut]; ext e; simp [eq_comm]
  have hinj : Function.Injective (fun i : Fin 4 ↦ s((v' i).1, w'' i)) := fun i j h ↦
    (Sym2.eq_iff.mp h).elim (fun h1 ↦ hv'_inj (Subtype.ext h1.1))
      (fun h1 ↦ (hw''_out j (h1.1 ▸ (v' i).2)).elim)
  have hfin : (edgeCut G S).Finite := hrange ▸ Set.finite_range _
  have hcard4 : (edgeCut G S).ncard = 4 := by
    rw [hrange, Set.ncard_range_of_injective hinj]; exact Nat.card_fin 4
  have hle : ((D.edges : Set (Sym2 V)) ∩ edgeCut G S).ncard ≤ 4 := by
    have := Set.ncard_le_ncard (s := (D.edges : Set (Sym2 V)) ∩ edgeCut G S)
      Set.inter_subset_right hfin; omega
  have hne0 : ((D.edges : Set (Sym2 V)) ∩ edgeCut G S).ncard ≠ 0 := fun h0 ↦
    hnd (Set.disjoint_iff_inter_eq_empty.mpr
      ((Set.ncard_eq_zero (D.edges.finite_toSet.inter_of_left _)).mp h0))
  obtain ⟨k, hk⟩ := cycle_even_ncard_inter_edgeCut D S
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · left
    obtain ⟨f₁, f₂, hf12, hf_eq⟩ := Set.ncard_eq_two.mp (by omega :
      ((D.edges : Set (Sym2 V)) ∩ edgeCut G S).ncard = 2)
    have hf₁_cut := ((Set.mem_inter_iff _ _ _).mp (hf_eq ▸ Set.mem_insert _ _)).2
    have hf₂_cut := ((Set.mem_inter_iff _ _ _).mp (hf_eq ▸ Set.mem_insert_of_mem _ rfl)).2
    rw [hcut] at hf₁_cut hf₂_cut
    obtain ⟨i, hi⟩ := hf₁_cut; obtain ⟨j, hj⟩ := hf₂_cut
    exact ⟨i, j, fun h ↦ hf12 (hi.trans (h ▸ hj.symm)), by rw [hf_eq, hi, hj]⟩
  · right
    have h4le : (edgeCut G S).ncard ≤ ((D.edges : Set (Sym2 V)) ∩ edgeCut G S).ncard := by omega
    exact (Set.eq_of_subset_of_ncard_le Set.inter_subset_right h4le hfin) ▸ Set.inter_subset_left

/-- Classification of the crossing circuits of a disjoint circuit collection across a 4-edge-cut:
either 0 crossing circuits, 1 crossing in 2 edges, 2 crossing in 2 edges each, or 1 crossing in
all 4 cut edges. -/
theorem fourCutGlue_crossing_cases {G : SimpleGraph V} (hG : IsCubic G) {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {w'' : Fin 4 → V} (hv'_inj : Function.Injective v')
    (hw''_out : ∀ k : Fin 4, w'' k ∉ S)
    (hcut : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, w'' i)})
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞) :
    (∀ D ∈ 𝒞, Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)) ∨
    (∃ D ∈ 𝒞, ∃ i j : Fin 4, i ≠ j ∧
      (∀ C ∈ 𝒞, ¬ Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S) ↔ C = D) ∧
      (D.edges : Set (Sym2 V)) ∩ edgeCut G S = {s((v' i).1, w'' i), s((v' j).1, w'' j)}) ∨
    (∃ D₁ ∈ 𝒞, ∃ D₂ ∈ 𝒞, D₁ ≠ D₂ ∧ ∃ p q r s : Fin 4,
      p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
      (∀ C ∈ 𝒞, ¬ Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S) ↔ C = D₁ ∨ C = D₂) ∧
      (D₁.edges : Set (Sym2 V)) ∩ edgeCut G S = {s((v' p).1, w'' p), s((v' q).1, w'' q)} ∧
      (D₂.edges : Set (Sym2 V)) ∩ edgeCut G S = {s((v' r).1, w'' r), s((v' s).1, w'' s)}) ∨
    (∃ D ∈ 𝒞, (∀ C ∈ 𝒞, ¬ Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S) ↔ C = D) ∧
      edgeCut G S ⊆ (D.edges : Set (Sym2 V))) := by
  classical
  have memL : ∀ {D : SimpleCycle G} {a b : Fin 4},
      (D.edges : Set (Sym2 V)) ∩ edgeCut G S = {s((v' a).1, w'' a), s((v' b).1, w'' b)} →
      s((v' a).1, w'' a) ∈ (D.edges : Set (Sym2 V)) ∧
      s((v' b).1, w'' b) ∈ (D.edges : Set (Sym2 V)) := fun hI ↦
    ⟨((Set.mem_inter_iff _ _ _).mp (hI ▸ Set.mem_insert _ _)).1,
     ((Set.mem_inter_iff _ _ _).mp (hI ▸ Set.mem_insert_of_mem _ rfl)).1⟩
  by_cases hall : ∀ D ∈ 𝒞, Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)
  · exact Or.inl hall
  · push Not at hall; obtain ⟨D₁, hD₁, hnd₁⟩ := hall
    rcases cycle_inter_fourCut_two_or_four hv'_inj hw''_out hcut hnd₁ with ⟨p, q, hpq, hI₁⟩ | hsub₁
    · by_cases hex₂ : ∃ D₂ ∈ 𝒞, D₂ ≠ D₁ ∧ ¬ Disjoint (D₂.edges : Set (Sym2 V)) (edgeCut G S)
      · obtain ⟨D₂, hD₂, hne21, hnd₂⟩ := hex₂
        have hdisj12 : Disjoint (D₁.edges : Set (Sym2 V)) (D₂.edges : Set (Sym2 V)) :=
          (hG.disjoint_verts_iff_disjoint_edges D₁ D₂).mp (h𝒞 hD₁ hD₂ (Ne.symm hne21))
        rcases cycle_inter_fourCut_two_or_four hv'_inj hw''_out hcut hnd₂ with
          ⟨r, s, hrs, hI₂⟩ | hsub₂
        · have hne : ∀ {x y : Fin 4}, s((v' x).1, w'' x) ∈ D₁.edges →
              s((v' y).1, w'' y) ∈ D₂.edges → x ≠ y := fun hx hy h ↦
            Set.disjoint_left.mp hdisj12 hx (h ▸ hy)
          have hpr := hne (memL hI₁).1 (memL hI₂).1; have hps := hne (memL hI₁).1 (memL hI₂).2
          have hqr := hne (memL hI₁).2 (memL hI₂).1; have hqs := hne (memL hI₁).2 (memL hI₂).2
          refine Or.inr (Or.inr (Or.inl ⟨D₁, hD₁, D₂, hD₂, Ne.symm hne21, p, q, r, s,
            hpq, hpr, hps, hqr, hqs, hrs, fun C hC ↦ ⟨fun hndC ↦ ?_, ?_⟩, hI₁, hI₂⟩))
          · by_contra hneC; push Not at hneC
            obtain ⟨e, heC, heCut⟩ := Set.not_disjoint_iff.mp hndC
            rw [hcut] at heCut; obtain ⟨k, rfl⟩ := heCut
            have hd1 := (hG.disjoint_verts_iff_disjoint_edges C D₁).mp (h𝒞 hC hD₁ hneC.1)
            have hd2 := (hG.disjoint_verts_iff_disjoint_edges C D₂).mp (h𝒞 hC hD₂ hneC.2)
            rcases fin4_cov hpq hpr hps hqr hqs hrs k with rfl | rfl | rfl | rfl
            · exact Set.disjoint_left.mp hd1 heC (memL hI₁).1
            · exact Set.disjoint_left.mp hd1 heC (memL hI₁).2
            · exact Set.disjoint_left.mp hd2 heC (memL hI₂).1
            · exact Set.disjoint_left.mp hd2 heC (memL hI₂).2
          · rintro (rfl | rfl) <;> assumption
        · exact (Set.disjoint_left.mp hdisj12 (memL hI₁).1
            (hsub₂ (by rw [hcut]; exact ⟨p, rfl⟩))).elim
      · push Not at hex₂
        exact Or.inr (Or.inl ⟨D₁, hD₁, p, q, hpq, fun C hC ↦
          ⟨fun hndC ↦ by by_contra hne; exact hndC (hex₂ C hC hne), fun h ↦ h ▸ hnd₁⟩, hI₁⟩)
    · refine Or.inr (Or.inr (Or.inr ⟨D₁, hD₁, fun C hC ↦ ⟨fun hndC ↦ ?_, fun h ↦ h ▸ hnd₁⟩,
        hsub₁⟩))
      by_contra hne; obtain ⟨e, heC, heCut⟩ := Set.not_disjoint_iff.mp hndC
      exact Set.disjoint_left.mp ((hG.disjoint_verts_iff_disjoint_edges C D₁).mp
        (h𝒞 hC hD₁ hne)) heC (hsub₁ heCut)

/-- If no circuit in a disjoint collection `𝒞` contains a fixed cut edge `f_p` of a 4-edge-cut,
then at most one circuit in `𝒞` crosses the cut, and if one does it crosses in two edges distinct
from `f_p`. -/
theorem fourCutGlue_crossing_atMostOne_of_avoid {G : SimpleGraph V} (hG : IsCubic G) {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {w'' : Fin 4 → V} (hv'_inj : Function.Injective v')
    (hw''_out : ∀ k : Fin 4, w'' k ∉ S)
    (hcut : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, w'' i)})
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    {p : Fin 4} (havoid : ∀ D ∈ 𝒞, s((v' p).1, w'' p) ∉ D.edges) :
    (∀ D ∈ 𝒞, Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)) ∨
    (∃ D ∈ 𝒞, ∃ i j : Fin 4, i ≠ j ∧ i ≠ p ∧ j ≠ p ∧
      (∀ C ∈ 𝒞, ¬ Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S) ↔ C = D) ∧
      (D.edges : Set (Sym2 V)) ∩ edgeCut G S = {s((v' i).1, w'' i), s((v' j).1, w'' j)}) := by
  rcases fourCutGlue_crossing_cases hG hv'_inj hw''_out hcut h𝒞 with
    h0 | ⟨D, hD, i, j, hij, huniq, hI⟩ |
    ⟨D₁, hD₁, D₂, hD₂, _, a, b, c, d, hab, hac, had, hbc, hbd, hcd, _, hI₁, hI₂⟩ |
    ⟨D, hD, _, hsub⟩
  · exact Or.inl h0
  · refine Or.inr ⟨D, hD, i, j, hij, ?_, ?_, huniq, hI⟩
    · rintro rfl; exact havoid D hD ((Set.mem_inter_iff _ _ _).mp (hI ▸ Set.mem_insert _ _)).1
    · rintro rfl
      exact havoid D hD ((Set.mem_inter_iff _ _ _).mp (hI ▸ Set.mem_insert_of_mem _ rfl)).1
  · exfalso
    rcases fin4_cov hab hac had hbc hbd hcd p with rfl | rfl | rfl | rfl
    · exact havoid D₁ hD₁ ((Set.mem_inter_iff _ _ _).mp (hI₁ ▸ Set.mem_insert _ _)).1
    · exact havoid D₁ hD₁ ((Set.mem_inter_iff _ _ _).mp (hI₁ ▸ Set.mem_insert_of_mem _ rfl)).1
    · exact havoid D₂ hD₂ ((Set.mem_inter_iff _ _ _).mp (hI₂ ▸ Set.mem_insert _ _)).1
    · exact havoid D₂ hD₂ ((Set.mem_inter_iff _ _ _).mp (hI₂ ▸ Set.mem_insert_of_mem _ rfl)).1
  · exact (havoid D hD (hsub (by rw [hcut]; exact ⟨p, rfl⟩))).elim

private lemma sym2_inl_edge_of_eq {S : Set V} {P : Sym2 V → Prop} {x y x' y' : {z : V // z ∈ S}}
    (heq : (s(Sum.inl x, Sum.inl y) : Sym2 ({z : V // z ∈ S} ⊕ Bool)) = s(Sum.inl x', Sum.inl y'))
    (h : P s(x'.1, y'.1)) : P s(x.1, y.1) :=
  (Sym2.eq_iff.mp heq).elim
    (fun ⟨h1, h2⟩ ↦ by rw [Sum.inl.inj h1, Sum.inl.inj h2]; exact h)
    (fun ⟨h1, h2⟩ ↦ by rw [Sum.inl.inj h1, Sum.inl.inj h2, Sym2.eq_swap]; exact h)

private lemma closeSameBool_rep {G : SimpleGraph V} {S : Set V} {a b c d u₁ u₂ : {x : V // x ∈ S}}
    {D : SimpleCycle G} {p : G.Walk u₁.1 u₂.1} {b₀ : Bool}
    {D' : SimpleCycle (fourCutGlue G S a b c d)}
    (hDe : ∀ e, e ∈ D'.edges ↔ e = s(Sum.inl u₁, Sum.inr b₀) ∨ e = s(Sum.inl u₂, Sum.inr b₀) ∨
      ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ p.edges)
    (hp_D : ∀ x y : {z : V // z ∈ S}, s(x.1, y.1) ∈ p.edges → s(x.1, y.1) ∈ D.edges) :
    s(Sum.inr false, Sum.inr true) ∉ D'.edges ∧
      ∀ x y : {z : V // z ∈ S}, s(Sum.inl x, Sum.inl y) ∈ D'.edges → s(x.1, y.1) ∈ D.edges :=
  ⟨fun hft ↦ by rcases (hDe _).mp hft with h | h | ⟨_, _, h, _⟩ <;> simp at h,
   fun _ _ hxy ↦ by
     rcases (hDe _).mp hxy with h | h | ⟨_, _, heq, hxy'⟩
     · simp at h
     · simp at h
     · exact sym2_inl_edge_of_eq heq (hp_D _ _ hxy')⟩

private lemma liftInside_rep {G : SimpleGraph V} {S : Set V} {a b c d : {x : V // x ∈ S}}
    {D : SimpleCycle G} {D' : SimpleCycle (fourCutGlue G S a b c d)}
    (hDe : ∀ e ∈ D'.edges, ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧
      s(x.1, y.1) ∈ D.edges) :
    s(Sum.inr false, Sum.inr true) ∉ D'.edges ∧
      ∀ x y : {z : V // z ∈ S}, s(Sum.inl x, Sum.inl y) ∈ D'.edges → s(x.1, y.1) ∈ D.edges :=
  ⟨fun hft ↦ by obtain ⟨_, _, h, _⟩ := hDe _ hft; simp at h,
   fun _ _ hxy ↦ let ⟨_, _, heq, hxy'⟩ := hDe _ hxy; sym2_inl_edge_of_eq heq hxy'⟩

private lemma fourCutGlue_singleCrossing_avoiding_ft {G : SimpleGraph V} {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} (hv'_inj : Function.Injective v')
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞) {D : SimpleCycle G}
    (hD : D ∈ 𝒞) (huniq : ∀ C ∈ 𝒞, ¬ Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S) ↔ C = D)
    {p q : Fin 4} (hpq : p ≠ q) (w : G.Walk (v' p).1 (v' q).1)
    (hw_p : w.IsPath) (hw_S : ∀ z ∈ w.support, z ∈ S) (hw_D : ∀ z ∈ w.support, z ∈ cycleVerts D)
    (hw_e : ∀ x y : {z : V // z ∈ S}, s(x.1, y.1) ∈ w.edges → s(x.1, y.1) ∈ D.edges) :
    ∃ (a b c d : {x : V // x ∈ S}) (𝒞' : Set (SimpleCycle (fourCutGlue G S a b c d))),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (∀ u : {x : V // x ∈ S}, (∃ k : Fin 4, u = v' k) ↔ u = a ∨ u = b ∨ u = c ∨ u = d) ∧
      IsDisjointCircuitCollection (fourCutGlue G S a b c d) 𝒞' ∧
      ∀ C ∈ 𝒞, (cycleVerts C ⊆ S ∨ ¬ Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S)) →
        ∃ C' ∈ 𝒞', s(Sum.inr false, Sum.inr true) ∉ C'.edges ∧
          ∀ x y : {z : V // z ∈ S}, s(Sum.inl x, Sum.inl y) ∈ C'.edges → s(x.1, y.1) ∈ C.edges := by
  have hvne : ∀ {i j : Fin 4}, i ≠ j → v' i ≠ v' j := fun hij h ↦ hij (hv'_inj h)
  obtain ⟨r, s, hpr, hps, hqr, hqs, hrs, hall⟩ := fin4_complete_pair hpq
  obtain ⟨𝒞'_in, h𝒞'_in, h𝒞'_v, h𝒞'_lift⟩ :=
    fourCutGlue_liftInsideCircuits (v' p) (v' q) (v' r) (v' s) h𝒞
  obtain ⟨D', hDe, hDv⟩ := closePathSameBool (a := v' p) (b := v' q) (c := v' r) (d := v' s)
    (hvne hpq) w hw_p hw_S false (Or.inl rfl) (Or.inr rfl)
  exact ⟨v' p, v' q, v' r, v' s, insert D' 𝒞'_in, hvne hpq, hvne hpr, hvne hps, hvne hqr,
    hvne hqs, hvne hrs,
    fun u ↦ ⟨fun ⟨k, hk⟩ ↦ by rcases hall k with rfl | rfl | rfl | rfl <;> tauto,
      fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩,
    fourCutGlue_insert_crossing_isDisjoint h𝒞 h𝒞'_in h𝒞'_v hD ((huniq D hD).mpr rfl)
      (fun z hz ↦ (hDv z hz).imp (fun h ↦ ⟨false, h⟩) fun ⟨x, hx1, hx2⟩ ↦ ⟨x, hx1, hw_D _ hx2⟩),
    fun C hC hcase ↦ hcase.elim
      (fun hCS ↦ let ⟨C', hC', hCe⟩ := h𝒞'_lift C hC hCS; ⟨C', Or.inr hC', liftInside_rep hCe⟩)
      (fun hndC ↦ (huniq C hC).mp hndC ▸ ⟨D', Or.inl rfl, closeSameBool_rep hDe hw_e⟩)⟩

/-- For any disjoint circuit collection `𝒞` and 4-edge-cut `edgeCut G S`, there exists a pairing
`(a, b, c, d)` of the four boundary vertices `v'` and a disjoint circuit collection `𝒞'` in
`fourCutGlue G S a b c d` avoiding the glued edge `s(Sum.inr false, Sum.inr true)` such that every
circuit in `𝒞` contained in `S` or crossing `edgeCut G S` has a representative in `𝒞'` whose
`Sum.inl`-edges come from `D.edges`. -/
theorem fourCutGlue_exists_pairing_avoiding_ft {G : SimpleGraph V} (hG : IsCubic G) {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {w'' : Fin 4 → V} (hv'_inj : Function.Injective v')
    (hw''_out : ∀ k : Fin 4, w'' k ∉ S) (hadj : ∀ k : Fin 4, G.Adj (v' k).1 (w'' k))
    (hcut : edgeCut G S = {e | ∃ k : Fin 4, e = s((v' k).1, w'' k)})
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞) :
    ∃ (a b c d : {x : V // x ∈ S}) (𝒞' : Set (SimpleCycle (fourCutGlue G S a b c d))),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (∀ u : {x : V // x ∈ S}, (∃ k : Fin 4, u = v' k) ↔ u = a ∨ u = b ∨ u = c ∨ u = d) ∧
      IsDisjointCircuitCollection (fourCutGlue G S a b c d) 𝒞' ∧
      ∀ D ∈ 𝒞, (cycleVerts D ⊆ S ∨ ¬ Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)) →
        ∃ D' ∈ 𝒞', s(Sum.inr false, Sum.inr true) ∉ D'.edges ∧
          ∀ x y : {z : V // z ∈ S}, s(Sum.inl x, Sum.inl y) ∈ D'.edges → s(x.1, y.1) ∈ D.edges := by
  classical
  have hvne : ∀ {i j : Fin 4}, i ≠ j → v' i ≠ v' j := fun hij h ↦ hij (hv'_inj h)
  have hcov_of : ∀ {p q r s : Fin 4}, (∀ k : Fin 4, k = p ∨ k = q ∨ k = r ∨ k = s) →
      ∀ u : {x : V // x ∈ S},
        (∃ k : Fin 4, u = v' k) ↔ u = v' p ∨ u = v' q ∨ u = v' r ∨ u = v' s :=
    fun hall u ↦ ⟨fun ⟨k, hk⟩ ↦ by rcases hall k with rfl | rfl | rfl | rfl <;> tauto,
      fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩
  rcases fourCutGlue_crossing_cases hG hv'_inj hw''_out hcut h𝒞 with
    h0 | ⟨D, hD, p, q, hpq, huniq, hI⟩ |
    ⟨D₁, hD₁, D₂, hD₂, hne12, p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, huniq, hI₁, hI₂⟩ |
    ⟨D, hD, huniq, hsub⟩
  · obtain ⟨𝒞'_in, h𝒞'_in, _, h𝒞'_lift⟩ :=
      fourCutGlue_liftInsideCircuits (v' 0) (v' 1) (v' 2) (v' 3) h𝒞
    refine ⟨v' 0, v' 1, v' 2, v' 3, 𝒞'_in, hvne (by decide), hvne (by decide), hvne (by decide),
      hvne (by decide), hvne (by decide), hvne (by decide),
      hcov_of (fin4_cov (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      h𝒞'_in, fun D hD hcase ↦ ?_⟩
    obtain ⟨D', hD', hDe⟩ := h𝒞'_lift D hD (hcase.resolve_right (not_not.mpr (h0 D hD)))
    exact ⟨D', hD', liftInside_rep hDe⟩
  · obtain ⟨w, hw_p, hw_S, hw_D, hw_e⟩ :=
      exists_path_in_side_of_inter_two hv'_inj hw''_out hadj hcut hI
    exact fourCutGlue_singleCrossing_avoiding_ft hv'_inj h𝒞 hD huniq hpq.symm w hw_p hw_S hw_D hw_e
  · obtain ⟨𝒞'_in, h𝒞'_in, h𝒞'_v, h𝒞'_lift⟩ :=
      fourCutGlue_liftInsideCircuits (v' p) (v' q) (v' r) (v' s) h𝒞
    obtain ⟨w₁, hw₁_p, hw₁_S, hw₁_D, hw₁_e⟩ :=
      exists_path_in_side_of_inter_two hv'_inj hw''_out hadj hcut hI₁
    obtain ⟨w₂, hw₂_p, hw₂_S, hw₂_D, hw₂_e⟩ :=
      exists_path_in_side_of_inter_two hv'_inj hw''_out hadj hcut hI₂
    obtain ⟨D₁', hD₁e, hD₁v⟩ := closePathSameBool (a := v' p) (b := v' q) (c := v' r) (d := v' s)
      (hvne hpq.symm) w₁ hw₁_p hw₁_S false (Or.inr rfl) (Or.inl rfl)
    obtain ⟨D₂', hD₂e, hD₂v⟩ := closePathSameBool (a := v' p) (b := v' q) (c := v' r) (d := v' s)
      (hvne hrs.symm) w₂ hw₂_p hw₂_S true (Or.inr rfl) (Or.inl rfl)
    have hdisj2 := fourCutGlue_insert_crossing_isDisjoint h𝒞 h𝒞'_in h𝒞'_v hD₂
      ((huniq D₂ hD₂).mpr (Or.inr rfl))
      (fun z hz ↦ (hD₂v z hz).imp (fun h ↦ ⟨true, h⟩) fun ⟨x, hx1, hx2⟩ ↦ ⟨x, hx1, hw₂_D _ hx2⟩)
    have hdisj1_in := fourCutGlue_insert_crossing_isDisjoint h𝒞 h𝒞'_in h𝒞'_v hD₁
      ((huniq D₁ hD₁).mpr (Or.inl rfl))
      (fun z hz ↦ (hD₁v z hz).imp (fun h ↦ ⟨false, h⟩) fun ⟨x, hx1, hx2⟩ ↦ ⟨x, hx1, hw₁_D _ hx2⟩)
    have hdisj12' : Disjoint (cycleVerts D₁') (cycleVerts D₂') := by
      rw [Set.disjoint_left]; intro z hz₁ hz₂
      rcases hD₁v z hz₁ with rfl | ⟨x₁, rfl, hx₁⟩ <;> rcases hD₂v _ hz₂ with h | ⟨x₂, heq, hx₂⟩
      · cases h
      · cases heq
      · cases h
      · exact Set.disjoint_left.mp (h𝒞 hD₁ hD₂ hne12) (hw₁_D _ hx₁)
          ((congrArg Subtype.val (Sum.inl.inj heq)) ▸ hw₂_D _ hx₂)
    refine ⟨v' p, v' q, v' r, v' s, insert D₁' (insert D₂' 𝒞'_in), hvne hpq, hvne hpr, hvne hps,
      hvne hqr, hvne hqs, hvne hrs, hcov_of (fin4_cov hpq hpr hps hqr hqs hrs), ?_,
      fun C hC hcase ↦ ?_⟩
    · intro C₁ hC₁ C₂ hC₂ hne
      rcases hC₁ with rfl | hC₁ <;> rcases hC₂ with rfl | hC₂
      · exact (hne rfl).elim
      · exact hC₂.elim (· ▸ hdisj12') (fun h ↦ hdisj1_in (Or.inl rfl) (Or.inr h) hne)
      · exact hC₁.elim (· ▸ hdisj12'.symm) (fun h ↦ hdisj1_in (Or.inr h) (Or.inl rfl) hne)
      · exact hdisj2 hC₁ hC₂ hne
    · rcases hcase with hCS | hndC
      · obtain ⟨C', hC', hCe⟩ := h𝒞'_lift C hC hCS
        exact ⟨C', Or.inr (Or.inr hC'), liftInside_rep hCe⟩
      · exact ((huniq C hC).mp hndC).elim (· ▸ ⟨D₁', Or.inl rfl, closeSameBool_rep hD₁e hw₁_e⟩)
          (· ▸ ⟨D₂', Or.inr (Or.inl rfl), closeSameBool_rep hD₂e hw₂_e⟩)
  · obtain ⟨p, q, w, hpq, _, _, hw_p, hw_S, hw_D, hw_e⟩ :=
      exists_side_path_of_crossing hw''_out hadj hcut (hsub (by rw [hcut]; exact ⟨0, rfl⟩))
    exact fourCutGlue_singleCrossing_avoiding_ft hv'_inj h𝒞 hD huniq hpq w hw_p hw_S hw_D
      fun _ _ h ↦ hw_e _ h

end FourCutCycleSplitting

/-! ### 2. Combining Perfect Matchings Across a 4-Edge-Cut -/

section FourCutPMCombine

variable {V : Type*}

private lemma inl_partner_eq_of_mem_fc {G : SimpleGraph V} {S : Set V} {a b c d : {x : V // x ∈ S}}
    {M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))}
    (hM' : IsPerfectMatchingSet (fourCutGlue G S a b c d) M')
    {z y₀ : {x : V // x ∈ S}} (hp : s(Sum.inl z, Sum.inl y₀) ∈ M') {w : V}
    (h : ∃ x y : {v : V // v ∈ S}, s(z.1, w) = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M') :
    w = y₀.1 := by
  obtain ⟨x, y, heq, hMxy⟩ := h
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2.trans (congrArg Subtype.val
      (Sum.inl.inj (hM'.eq_of_mem_left hp ((Subtype.ext h1 : z = x) ▸ hMxy))).symm)
  · exact h2.trans (congrArg Subtype.val
      (Sum.inl.inj (hM'.eq_of_mem_left hp ((Subtype.ext h1 : z = y) ▸ (Sym2.eq_swap ▸ hMxy)))).symm)

private def combineFourCutPMZero {S : Set V}
    (M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool)))
    (M'' : Set (Sym2 ({x : V // x ∈ Sᶜ} ⊕ Bool))) : Set (Sym2 V) :=
  {e | (∃ x y : {z : V // z ∈ S}, e = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M') ∨
       (∃ x y : {z : V // z ∈ Sᶜ}, e = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M'')}

private lemma isPerfectMatchingSet_combineFourCutPMZero {G : SimpleGraph V} {S : Set V}
    {a b c d : {x : V // x ∈ S}} {a' b' c' d' : {x : V // x ∈ Sᶜ}}
    {M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))} {M'' : Set (Sym2 ({x : V // x ∈ Sᶜ} ⊕ Bool))}
    (hM' : IsPerfectMatchingSet (fourCutGlue G S a b c d) M')
    (hM'' : IsPerfectMatchingSet (fourCutGlue G Sᶜ a' b' c' d') M'')
    (hft' : s(Sum.inr false, Sum.inr true) ∈ M')
    (hft'' : s(Sum.inr false, Sum.inr true) ∈ M'') :
    IsPerfectMatchingSet G (combineFourCutPMZero M' M'') := by
  refine ⟨fun e he ↦ he.elim (fun ⟨_, _, h1, h2⟩ ↦ h1 ▸ hM'.1 h2)
    (fun ⟨_, _, h1, h2⟩ ↦ h1 ▸ hM''.1 h2), fun z ↦ ?_⟩
  by_cases hz : z ∈ S
  · obtain ⟨t, ht, _⟩ := hM'.2 (Sum.inl ⟨z, hz⟩)
    rcases t with y₀ | q
    · refine ⟨y₀.1, Or.inl ⟨⟨z, hz⟩, y₀, rfl, ht⟩, fun w hw ↦ hw.elim
        (inl_partner_eq_of_mem_fc hM' ht)
        (fun ⟨x, y, heq, _⟩ ↦ (Sym2.eq_iff.mp heq).elim
          (fun h ↦ (x.2 (h.1 ▸ hz)).elim) (fun h ↦ (y.2 (h.1 ▸ hz)).elim))⟩
    · cases q <;> [cases hM'.eq_of_mem_left (Sym2.eq_swap ▸ ht) hft';
        cases hM'.eq_of_mem_left (Sym2.eq_swap ▸ ht) (Sym2.eq_swap ▸ hft')]
  · obtain ⟨t, ht, _⟩ := hM''.2 (Sum.inl ⟨z, hz⟩)
    rcases t with y₀ | q
    · refine ⟨y₀.1, Or.inr ⟨⟨z, hz⟩, y₀, rfl, ht⟩, fun w hw ↦ hw.elim
        (fun ⟨x, y, heq, _⟩ ↦ (Sym2.eq_iff.mp heq).elim
          (fun h ↦ (hz (h.1 ▸ x.2)).elim) (fun h ↦ (hz (h.1 ▸ y.2)).elim))
        (inl_partner_eq_of_mem_fc hM'' ht)⟩
    · cases q <;> [cases hM''.eq_of_mem_left (Sym2.eq_swap ▸ ht) hft'';
        cases hM''.eq_of_mem_left (Sym2.eq_swap ▸ ht) (Sym2.eq_swap ▸ hft'')]

private def combineFourCutPMTwo {S : Set V}
    (v' : Fin 4 → {x : V // x ∈ S}) (v'' : Fin 4 → {x : V // x ∈ Sᶜ})
    (M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool)))
    (M'' : Set (Sym2 ({x : V // x ∈ Sᶜ} ⊕ Bool))) (p q : Fin 4) : Set (Sym2 V) :=
  {e | (∃ x y : {z : V // z ∈ S}, e = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M') ∨
       (∃ x y : {z : V // z ∈ Sᶜ}, e = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M'') ∨
       e = s((v' p).1, (v'' p).1) ∨ e = s((v' q).1, (v'' q).1)}

private lemma combineFourCutPMTwo_side_unique {G : SimpleGraph V} {T : Set V}
    {u' : Fin 4 → {x : V // x ∈ T}} {w'' : Fin 4 → V} (hu'_inj : Function.Injective u')
    (hw''_out : ∀ k : Fin 4, w'' k ∉ T) {a b c d : {x : V // x ∈ T}}
    {M₁ : Set (Sym2 ({x : V // x ∈ T} ⊕ Bool))}
    (hM₁ : IsPerfectMatchingSet (fourCutGlue G T a b c d) M₁)
    {M₂ : Set (Sym2 V)} (hM₂_out : ∀ e ∈ M₂, ∀ z ∈ T, z ∉ e)
    {p q : Fin 4} (hpq : p ≠ q) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂)
    (hp₁ : s(Sum.inl (u' p), Sum.inr b₁) ∈ M₁) (hq₁ : s(Sum.inl (u' q), Sum.inr b₂) ∈ M₁)
    {z : V} (hz : z ∈ T) :
    ∃! w : V,
      (∃ x y : {v : V // v ∈ T}, s(z, w) = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M₁) ∨
      s(z, w) ∈ M₂ ∨ s(z, w) = s((u' p).1, w'' p) ∨ s(z, w) = s((u' q).1, w'' q) := by
  have hno_inl : ∀ {u : {x : V // x ∈ T}} {b₀ : Bool}, s(Sum.inl u, Sum.inr b₀) ∈ M₁ →
      ∀ w, ¬ ∃ x y : {v : V // v ∈ T}, s(u.1, w) = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M₁ := by
    intro u _ hu w ⟨x, y, heq, hMxy⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · cases hM₁.eq_of_mem_left hu ((Subtype.ext h1 : u = x) ▸ hMxy)
    · cases hM₁.eq_of_mem_left hu ((Subtype.ext h1 : u = y) ▸ (Sym2.eq_swap ▸ hMxy))
  have hno_M₂ : ∀ w, s(z, w) ∉ M₂ := fun w h ↦ hM₂_out _ h z hz (Sym2.mem_mk_left z w)
  let z' : {x : V // x ∈ T} := ⟨z, hz⟩
  have hcut_u : ∀ {i j : Fin 4} {bi : Bool}, i ≠ j → s(Sum.inl (u' i), Sum.inr bi) ∈ M₁ →
      z' = u' i → ∀ w,
        ((∃ x y : {v : V // v ∈ T}, s(z, w) = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M₁) ∨
          s(z, w) ∈ M₂ ∨ s(z, w) = s((u' i).1, w'' i) ∨ s(z, w) = s((u' j).1, w'' j)) →
        w = w'' i := by
    intro i j bi hij hi₁ hzi w hw
    have hzeq : z = (u' i).1 := congrArg Subtype.val hzi
    rcases hw with h | h | h | h
    · exact (hno_inl hi₁ w (hzeq ▸ h)).elim
    · exact (hno_M₂ w h).elim
    · exact (Sym2.eq_iff.mp h).elim And.right (fun h1 ↦ (hw''_out i (h1.1 ▸ hz)).elim)
    · exact (Sym2.eq_iff.mp h).elim
        (fun h1 ↦ (hij (hu'_inj (Subtype.ext (hzeq.symm.trans h1.1)))).elim)
        (fun h1 ↦ (hw''_out j (h1.1 ▸ hz)).elim)
  by_cases hzp : z' = u' p
  · exact ⟨w'' p, Or.inr (Or.inr (Or.inl (by
      rw [show z = (u' p).1 from congrArg Subtype.val hzp]))), hcut_u hpq hp₁ hzp⟩
  · by_cases hzq : z' = u' q
    · refine ⟨w'' q, Or.inr (Or.inr (Or.inr (by
        rw [show z = (u' q).1 from congrArg Subtype.val hzq]))), fun w hw ↦
        hcut_u hpq.symm hq₁ hzq w
          (by rcases hw with h | h | h | h <;> simp only [h, true_or, or_true])⟩
    · obtain ⟨t, ht, _⟩ := hM₁.2 (Sum.inl z')
      rcases t with y₀ | b₀
      · refine ⟨y₀.1, Or.inl ⟨z', y₀, rfl, ht⟩, fun w hw ↦ ?_⟩
        rcases hw with h | h | h | h
        · exact inl_partner_eq_of_mem_fc hM₁ ht h
        · exact (hno_M₂ w h).elim
        · exact ((Sym2.eq_iff.mp h).elim (fun h1 ↦ hzp (Subtype.ext h1.1))
            (fun h1 ↦ hw''_out p (h1.1 ▸ hz))).elim
        · exact ((Sym2.eq_iff.mp h).elim (fun h1 ↦ hzq (Subtype.ext h1.1))
            (fun h1 ↦ hw''_out q (h1.1 ▸ hz))).elim
      · have hb₀ : b₀ = b₁ ∨ b₀ = b₂ := by cases b₁ <;> cases b₂ <;> cases b₀ <;> simp at hb ⊢
        rcases hb₀ with rfl | rfl
        · exact (hzp (Sum.inl.inj (hM₁.eq_of_mem_left
            (Sym2.eq_swap ▸ ht) (Sym2.eq_swap ▸ hp₁)))).elim
        · exact (hzq (Sum.inl.inj (hM₁.eq_of_mem_left
            (Sym2.eq_swap ▸ ht) (Sym2.eq_swap ▸ hq₁)))).elim

private lemma isPerfectMatchingSet_combineFourCutPMTwo {G : SimpleGraph V} {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {v'' : Fin 4 → {x : V // x ∈ Sᶜ}}
    (hv'_inj : Function.Injective v') (hv''_inj : Function.Injective v'')
    (hadj : ∀ k : Fin 4, G.Adj (v' k).1 (v'' k).1)
    {a b c d : {x : V // x ∈ S}} {a' b' c' d' : {x : V // x ∈ Sᶜ}}
    {M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))} {M'' : Set (Sym2 ({x : V // x ∈ Sᶜ} ⊕ Bool))}
    (hM' : IsPerfectMatchingSet (fourCutGlue G S a b c d) M')
    (hM'' : IsPerfectMatchingSet (fourCutGlue G Sᶜ a' b' c' d') M'')
    {p q : Fin 4} (hpq : p ≠ q) {b₁ b₂ c₁ c₂ : Bool} (hb : b₁ ≠ b₂) (hc : c₁ ≠ c₂)
    (hp' : s(Sum.inl (v' p), Sum.inr b₁) ∈ M') (hq' : s(Sum.inl (v' q), Sum.inr b₂) ∈ M')
    (hp'' : s(Sum.inl (v'' p), Sum.inr c₁) ∈ M'') (hq'' : s(Sum.inl (v'' q), Sum.inr c₂) ∈ M'') :
    IsPerfectMatchingSet G (combineFourCutPMTwo v' v'' M' M'' p q) := by
  refine ⟨?_, fun z ↦ ?_⟩
  · rintro e (⟨_, _, rfl, h⟩ | ⟨_, _, rfl, h⟩ | rfl | rfl)
    · exact hM'.1 h
    · exact hM''.1 h
    · exact hadj p
    · exact hadj q
  · by_cases hz : z ∈ S
    · exact combineFourCutPMTwo_side_unique hv'_inj (fun k ↦ (v'' k).2) hM'
        (M₂ := {e | ∃ x y : {v : V // v ∈ Sᶜ}, e = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M''})
        (fun e ⟨x, y, heq, _⟩ u hu hmem ↦ by
          subst heq; rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> [exact x.2 hu; exact y.2 hu])
        hpq hb hp' hq' hz
    · have h := combineFourCutPMTwo_side_unique hv''_inj (fun k ↦ not_not.mpr (v' k).2) hM''
        (M₂ := {e | ∃ x y : {v : V // v ∈ S}, e = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M'})
        (fun e ⟨x, y, heq, _⟩ u hu hmem ↦ by
          subst heq; rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> [exact hu x.2; exact hu y.2])
        hpq hc hp'' hq'' hz
      have hswp : ∀ w,
          ((∃ x y : {v : V // v ∈ Sᶜ}, s(z, w) = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M'') ∨
            (∃ x y : {v : V // v ∈ S}, s(z, w) = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M') ∨
            s(z, w) = s((v'' p).1, (v' p).1) ∨ s(z, w) = s((v'' q).1, (v' q).1)) ↔
          s(z, w) ∈ combineFourCutPMTwo v' v'' M' M'' p q := fun w ↦ by
        rw [show s((v'' p).1, (v' p).1) = s((v' p).1, (v'' p).1) from Sym2.eq_swap,
          show s((v'' q).1, (v' q).1) = s((v' q).1, (v'' q).1) from Sym2.eq_swap]
        exact ⟨by rintro (h | h | h | h) <;> simp only [combineFourCutPMTwo, Set.mem_ofPred_eq, h,
            true_or, or_true],
          by rintro (h | h | h | h) <;> simp only [h, true_or, or_true]⟩
      simpa only [Set.mem_ofPred_eq, hswp] using h

end FourCutPMCombine

/-! ### 3. General 4-Edge-Cut Circuit-Hitting Lifting -/

section FourCutGeneralLifting

variable {V : Type*}

private abbrev HasAllFourCutHits (G : SimpleGraph V) (T : Set V)
    (u' : Fin 4 → {x : V // x ∈ T}) : Prop :=
  ∀ (a b c d : {x : V // x ∈ T}), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (∀ u, (∃ i : Fin 4, u = u' i) ↔ u = a ∨ u = b ∨ u = c ∨ u = d) →
    HasCircuitHitting (fourCutGlue G T a b c d)

private lemma hasCircuitHitting_fourCutGlue_perm {G : SimpleGraph V} {T : Set V}
    {u' : Fin 4 → {x : V // x ∈ T}} (hu'_inj : Function.Injective u')
    (hHit : HasAllFourCutHits G T u') {p s q r : Fin 4}
    (h1 : p ≠ s) (h2 : p ≠ q) (h3 : p ≠ r) (h4 : s ≠ q) (h5 : s ≠ r) (h6 : q ≠ r) :
    HasCircuitHitting (fourCutGlue G T (u' p) (u' s) (u' q) (u' r)) :=
  hHit _ _ _ _ (fun h ↦ h1 (hu'_inj h)) (fun h ↦ h2 (hu'_inj h)) (fun h ↦ h3 (hu'_inj h))
    (fun h ↦ h4 (hu'_inj h)) (fun h ↦ h5 (hu'_inj h)) (fun h ↦ h6 (hu'_inj h)) fun u ↦
      ⟨fun ⟨i, hi⟩ ↦ by
        rcases fin4_cov h1 h2 h3 h4 h5 h6 i with rfl | rfl | rfl | rfl <;> tauto,
       fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩

private lemma fourCutGlue_partners_of_not_ft {G : SimpleGraph V} {S : Set V}
    {u' : Fin 4 → {x : V // x ∈ S}} {a b c d : Fin 4}
    {M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))}
    (hM' : IsPerfectMatchingSet (fourCutGlue G S (u' a) (u' b) (u' c) (u' d)) M')
    (hnft : s(Sum.inr false, Sum.inr true) ∉ M') :
    ∃ x y : Fin 4, (x = a ∨ x = b) ∧ (y = c ∨ y = d) ∧
      s(Sum.inl (u' x), Sum.inr false) ∈ M' ∧ s(Sum.inl (u' y), Sum.inr true) ∈ M' := by
  obtain ⟨zf, hzf⟩ := (hM'.2 (Sum.inr false)).exists
  obtain ⟨zt, hzt⟩ := (hM'.2 (Sum.inr true)).exists
  have hx : ∃ x : Fin 4, (x = a ∨ x = b) ∧ s(Sum.inl (u' x), Sum.inr false) ∈ M' := by
    rcases zf with u | q
    · exact ((fourCutGlue_adj_false_inl G S (u' a) (u' b) (u' c) (u' d) u).mp (hM'.1 hzf)).elim
        (fun h ↦ ⟨a, Or.inl rfl, h ▸ (Sym2.eq_swap ▸ hzf)⟩)
        (fun h ↦ ⟨b, Or.inr rfl, h ▸ (Sym2.eq_swap ▸ hzf)⟩)
    · cases q
      · exfalso; have h := hM'.1 hzf; simp at h
      · exact (hnft hzf).elim
  have hy : ∃ y : Fin 4, (y = c ∨ y = d) ∧ s(Sum.inl (u' y), Sum.inr true) ∈ M' := by
    rcases zt with u | q
    · exact ((fourCutGlue_adj_true_inl G S (u' a) (u' b) (u' c) (u' d) u).mp (hM'.1 hzt)).elim
        (fun h ↦ ⟨c, Or.inl rfl, h ▸ (Sym2.eq_swap ▸ hzt)⟩)
        (fun h ↦ ⟨d, Or.inr rfl, h ▸ (Sym2.eq_swap ▸ hzt)⟩)
    · cases q
      · exact (hnft (Sym2.eq_swap ▸ hzt)).elim
      · exfalso; have h := hM'.1 hzt; simp at h
  obtain ⟨x, hx1, hx2⟩ := hx; obtain ⟨y, hy1, hy2⟩ := hy; exact ⟨x, y, hx1, hy1, hx2, hy2⟩

private lemma fourCutGlue_partner_of_inl {G : SimpleGraph V} {S : Set V}
    {u' : Fin 4 → {x : V // x ∈ S}} {a b c d : Fin 4}
    {M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))}
    (hM' : IsPerfectMatchingSet (fourCutGlue G S (u' a) (u' b) (u' c) (u' d)) M')
    (ha : s(Sum.inl (u' a), Sum.inr false) ∈ M') :
    s(Sum.inr false, Sum.inr true) ∉ M' ∧
    ∃ k : Fin 4, (k = c ∨ k = d) ∧ s(Sum.inl (u' k), Sum.inr true) ∈ M' := by
  have hnft : s(Sum.inr false, Sum.inr true) ∉ M' := fun hft ↦ by
    cases hM'.eq_of_mem_left (Sym2.eq_swap ▸ ha) hft
  obtain ⟨_, k, _, hk, _, hkt⟩ := fourCutGlue_partners_of_not_ft hM' hnft
  exact ⟨hnft, k, hk, hkt⟩

private lemma fin4_pigeonhole_match {k₁' k₂' k₃' k₁'' k₂'' k₃'' : Fin 4}
    (h1' : k₁' = 2 ∨ k₁' = 3) (h2' : k₂' = 1 ∨ k₂' = 3) (h3' : k₃' = 1 ∨ k₃' = 2)
    (h1'' : k₁'' = 2 ∨ k₁'' = 3) (h2'' : k₂'' = 1 ∨ k₂'' = 3) (h3'' : k₃'' = 1 ∨ k₃'' = 2) :
    (k₁' = k₁'' ∨ k₁' = k₂'' ∨ k₁' = k₃'') ∨
    (k₂' = k₁'' ∨ k₂' = k₂'' ∨ k₂' = k₃'') ∨
    (k₃' = k₁'' ∨ k₃' = k₂'' ∨ k₃' = k₃'') := by
  by_contra! h
  rcases h1'' with rfl | rfl
  · have hk1 : k₁' = 3 := h1'.resolve_left h.1.1
    have hk3 : k₃' = 1 := h3'.resolve_right h.2.2.1
    exact h2''.elim (fun h2 ↦ h.2.2.2.1 (hk3.trans h2.symm))
      (fun h2 ↦ h.1.2.1 (hk1.trans h2.symm))
  · have hk1 : k₁' = 2 := h1'.resolve_right h.1.1
    have hk2 : k₂' = 1 := h2'.resolve_right h.2.1.1
    exact h3''.elim (fun h3 ↦ h.2.1.2.2 (hk2.trans h3.symm))
      (fun h3 ↦ h.1.2.2 (hk1.trans h3.symm))

private lemma exists_shared_endpoint_pair {a₁ b₁ a₂ b₂ a₃ b₃ : Fin 4}
    (ha₁ : a₁ = 0 ∨ a₁ = 1) (hb₁ : b₁ = 2 ∨ b₁ = 3)
    (ha₂ : a₂ = 0 ∨ a₂ = 2) (hb₂ : b₂ = 1 ∨ b₂ = 3)
    (ha₃ : a₃ = 0 ∨ a₃ = 3) (hb₃ : b₃ = 1 ∨ b₃ = 2) :
    ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
      ((a₁ = p ∧ b₁ = q) ∨ (a₁ = q ∧ b₁ = p)) ∧
      (((a₂ = p ∧ b₂ = r) ∨ (a₂ = r ∧ b₂ = p)) ∨
       ((a₃ = p ∧ b₃ = r) ∨ (a₃ = r ∧ b₃ = p))) := by
  rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
  · refine ⟨a₂, a₂ + 2, b₂, b₂ + 2, ?_⟩
    rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;> simp
  · refine ⟨a₃, 3 - a₃, b₃, 3 - b₃, ?_⟩
    rcases ha₃ with rfl | rfl <;> rcases hb₃ with rfl | rfl <;> simp
  · refine ⟨b₃, 3 - b₃, a₃, 3 - a₃, ?_⟩
    rcases ha₃ with rfl | rfl <;> rcases hb₃ with rfl | rfl <;> simp
  · refine ⟨b₂, b₂ + 2, a₂, a₂ + 2, ?_⟩
    rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;> simp

private lemma fourCut_solve_side_at_cutEdge {G : SimpleGraph V} (hG : IsCubic G) {T : Set V}
    {u' : Fin 4 → {x : V // x ∈ T}} {w'' : Fin 4 → V} (hu'_inj : Function.Injective u')
    (hw''_out : ∀ k : Fin 4, w'' k ∉ T) (hadj : ∀ k : Fin 4, G.Adj (u' k).1 (w'' k))
    (hcut : edgeCut G T = {e | ∃ k : Fin 4, e = s((u' k).1, w'' k)})
    (hHit : HasAllFourCutHits G T u')
    {𝒞₀ : Set (SimpleCycle G)} (h𝒞₀ : IsDisjointCircuitCollection G 𝒞₀)
    {p s q r : Fin 4} (hdist : p ≠ s ∧ p ≠ q ∧ p ≠ r ∧ s ≠ q ∧ s ≠ r ∧ q ≠ r)
    (havoid : ∀ D ∈ 𝒞₀, s((u' p).1, w'' p) ∉ D.edges) :
    ∃ (M' : Set (Sym2 ({x : V // x ∈ T} ⊕ Bool))) (k : Fin 4),
      IsPerfectMatchingSet (fourCutGlue G T (u' p) (u' s) (u' q) (u' r)) M' ∧
      (k = q ∨ k = r) ∧
      s(Sum.inl (u' p), Sum.inr false) ∈ M' ∧ s(Sum.inl (u' k), Sum.inr true) ∈ M' ∧
      (∀ D ∈ 𝒞₀, cycleVerts D ⊆ T → ∃ x y : {z : V // z ∈ T},
        s(Sum.inl x, Sum.inl y) ∈ M' ∧ s(x.1, y.1) ∈ D.edges) ∧
      (∀ D ∈ 𝒞₀, ¬ Disjoint (D.edges : Set (Sym2 V)) (edgeCut G T) →
        s((u' k).1, w'' k) ∈ D.edges ∨
        ∃ x y : {z : V // z ∈ T}, s(Sum.inl x, Sum.inl y) ∈ M' ∧ s(x.1, y.1) ∈ D.edges) := by
  classical
  obtain ⟨hps, hpq, hpr, hsq, hsr, hqr⟩ := hdist
  have hHitT := hasCircuitHitting_fourCutGlue_perm hu'_inj hHit hps hpq hpr hsq hsr hqr
  have hcov : ∀ u : {x : V // x ∈ T},
      (∃ i : Fin 4, u = u' i) ↔ u = u' p ∨ u = u' s ∨ u = u' q ∨ u = u' r := fun u ↦
    ⟨fun ⟨i, hi⟩ ↦ by
      rcases fin4_cov hps hpq hpr hsq hsr hqr i with rfl | rfl | rfl | rfl <;> tauto,
     fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩
  obtain ⟨𝒞'_in, h𝒞'_in, h𝒞'_v, h𝒞'_lift⟩ :=
    fourCutGlue_liftInsideCircuits (u' p) (u' s) (u' q) (u' r) h𝒞₀
  have hlift_hit : ∀ {M' : Set (Sym2 ({x : V // x ∈ T} ⊕ Bool))},
      (∀ D' ∈ 𝒞'_in, ∃ g ∈ M', g ∈ D'.edges) → ∀ D ∈ 𝒞₀, cycleVerts D ⊆ T →
      ∃ x y : {z : V // z ∈ T}, s(Sum.inl x, Sum.inl y) ∈ M' ∧ s(x.1, y.1) ∈ D.edges :=
    fun hM' D hD hDT ↦ by
      obtain ⟨D', hD', hDe⟩ := h𝒞'_lift D hD hDT; obtain ⟨g, hgM', hgD'⟩ := hM' D' hD'
      obtain ⟨x, y, heq, hxy⟩ := hDe g hgD'; exact ⟨x, y, heq ▸ hgM', hxy⟩
  rcases fourCutGlue_crossing_atMostOne_of_avoid hG hu'_inj hw''_out hcut h𝒞₀ havoid with
    h0 | ⟨DX, hDX, i, j, hij, hip, hjp, huniq, hI⟩
  · obtain ⟨M', hM', hpf, hhit'⟩ := hHitT s(Sum.inl (u' p), Sum.inr false) (Or.inl rfl) 𝒞'_in h𝒞'_in
    obtain ⟨_, k, hk, hkt⟩ := fourCutGlue_partner_of_inl hM' hpf
    exact ⟨M', k, hM', hk, hpf, hkt, hlift_hit hhit', fun D hD hnd ↦ (hnd (h0 D hD)).elim⟩
  · obtain ⟨DX', b₁, b₂, _, _, hDXe, hDXv⟩ :=
      fourCutGlue_liftTwoCrossingCycle_exists hu'_inj hw''_out hadj hcut hcov hij hI
    have h𝒞'_ins := fourCutGlue_insert_crossing_isDisjoint h𝒞₀ h𝒞'_in h𝒞'_v hDX
      ((huniq DX hDX).mpr rfl) fun z hz ↦ (hDXv z hz).elim (fun h ↦ Or.inl ⟨b₁, h⟩)
        (fun h ↦ h.elim (fun h' ↦ Or.inl ⟨b₂, h'⟩) Or.inr)
    obtain ⟨M', hM', hpf, hhit'⟩ :=
      hHitT s(Sum.inl (u' p), Sum.inr false) (Or.inl rfl) (insert DX' 𝒞'_in) h𝒞'_ins
    obtain ⟨hnft, k, hk, hkt⟩ := fourCutGlue_partner_of_inl hM' hpf
    refine ⟨M', k, hM', hk, hpf, hkt, hlift_hit fun D' hD' ↦ hhit' D' (Or.inr hD'),
      fun D hD hnd ↦ ?_⟩
    rw [(huniq D hD).mp hnd]
    obtain ⟨g, hgM', hgDX'⟩ := hhit' DX' (Or.inl rfl)
    have hcut_hit : ∀ {t : Fin 4} {bt : Bool}, t ≠ p → s((u' t).1, w'' t) ∈ DX.edges →
        s(Sum.inl (u' t), Sum.inr bt) ∈ M' → s((u' k).1, w'' k) ∈ DX.edges :=
      fun {t bt} htp htD htM' ↦ by
        cases bt
        · exact (htp (hu'_inj (Sum.inl.inj (hM'.eq_of_mem_left
            (Sym2.eq_swap ▸ htM') (Sym2.eq_swap ▸ hpf))))).elim
        · exact (hu'_inj (Sum.inl.inj (hM'.eq_of_mem_left
            (Sym2.eq_swap ▸ htM') (Sym2.eq_swap ▸ hkt)))) ▸ htD
    rcases hDXe g hgDX' with rfl | rfl | ⟨_, rfl⟩ | ⟨x, y, rfl, hxy⟩
    · exact Or.inl (hcut_hit hip ((Set.mem_inter_iff _ _ _).mp (hI ▸ Set.mem_insert _ _)).1 hgM')
    · exact Or.inl (hcut_hit hjp
        ((Set.mem_inter_iff _ _ _).mp (hI ▸ Set.mem_insert_of_mem _ rfl)).1 hgM')
    · exact (hnft hgM').elim
    · exact Or.inr ⟨x, y, hgM', hxy⟩

private lemma hasCircuitHittingAt_fourCut_edgeCut_zero {G : SimpleGraph V} (hG : IsCubic G)
    {S : Set V} {v' : Fin 4 → {x : V // x ∈ S}} {v'' : Fin 4 → {x : V // x ∈ Sᶜ}}
    (hv'_inj : Function.Injective v') (hv''_inj : Function.Injective v'')
    (hcut : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    (hHit' : HasAllFourCutHits G S v') (hHit'' : HasAllFourCutHits G Sᶜ v'') :
    HasCircuitHittingAt G s((v' 0).1, (v'' 0).1) := by
  classical
  have hcut' : edgeCut G Sᶜ = {e | ∃ i : Fin 4, e = s((v'' i).1, (v' i).1)} := by
    rw [edgeCut_compl, hcut]; ext e; simp [Sym2.eq_swap]
  intro 𝒞 h𝒞
  let 𝒞₀ : Set (SimpleCycle G) := {D ∈ 𝒞 | s((v' 0).1, (v'' 0).1) ∉ D.edges}
  have h𝒞₀ : IsDisjointCircuitCollection G 𝒞₀ := h𝒞.mono fun _ h ↦ h.1
  have hav' : ∀ D ∈ 𝒞₀, s((v'' 0).1, (v' 0).1) ∉ D.edges := fun _ h h' ↦ h.2 (Sym2.eq_swap ▸ h')
  obtain ⟨M'₁, k'₁, hM'₁, hk'₁, h0'₁, hk'₁_m, hin'₁, hcr'₁⟩ :=
    fourCut_solve_side_at_cutEdge hG hv'_inj (fun i ↦ (v'' i).2) hadj hcut hHit' h𝒞₀
      (p := 0) (s := 1) (q := 2) (r := 3) (by decide) fun _ h ↦ h.2
  obtain ⟨M'₂, k'₂, hM'₂, hk'₂, h0'₂, hk'₂_m, hin'₂, hcr'₂⟩ :=
    fourCut_solve_side_at_cutEdge hG hv'_inj (fun i ↦ (v'' i).2) hadj hcut hHit' h𝒞₀
      (p := 0) (s := 2) (q := 1) (r := 3) (by decide) fun _ h ↦ h.2
  obtain ⟨M'₃, k'₃, hM'₃, hk'₃, h0'₃, hk'₃_m, hin'₃, hcr'₃⟩ :=
    fourCut_solve_side_at_cutEdge hG hv'_inj (fun i ↦ (v'' i).2) hadj hcut hHit' h𝒞₀
      (p := 0) (s := 3) (q := 1) (r := 2) (by decide) fun _ h ↦ h.2
  obtain ⟨M''₁, k''₁, hM''₁, hk''₁, h0''₁, hk''₁_m, hin''₁, _⟩ :=
    fourCut_solve_side_at_cutEdge hG hv''_inj (fun i ↦ not_not.mpr (v' i).2)
      (fun i ↦ (hadj i).symm) hcut' hHit'' h𝒞₀ (p := 0) (s := 1) (q := 2) (r := 3) (by decide) hav'
  obtain ⟨M''₂, k''₂, hM''₂, hk''₂, h0''₂, hk''₂_m, hin''₂, _⟩ :=
    fourCut_solve_side_at_cutEdge hG hv''_inj (fun i ↦ not_not.mpr (v' i).2)
      (fun i ↦ (hadj i).symm) hcut' hHit'' h𝒞₀ (p := 0) (s := 2) (q := 1) (r := 3) (by decide) hav'
  obtain ⟨M''₃, k''₃, hM''₃, hk''₃, h0''₃, hk''₃_m, hin''₃, _⟩ :=
    fourCut_solve_side_at_cutEdge hG hv''_inj (fun i ↦ not_not.mpr (v' i).2)
      (fun i ↦ (hadj i).symm) hcut' hHit'' h𝒞₀ (p := 0) (s := 3) (q := 1) (r := 2) (by decide) hav'
  have hcomb : ∀ {a b c d : {x : V // x ∈ S}} {a' b' c' d' : {x : V // x ∈ Sᶜ}}
      {M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))} {M'' : Set (Sym2 ({x : V // x ∈ Sᶜ} ⊕ Bool))}
      {k : Fin 4}, k ≠ 0 →
      IsPerfectMatchingSet (fourCutGlue G S a b c d) M' →
      IsPerfectMatchingSet (fourCutGlue G Sᶜ a' b' c' d') M'' →
      s(Sum.inl (v' 0), Sum.inr false) ∈ M' → s(Sum.inl (v' k), Sum.inr true) ∈ M' →
      s(Sum.inl (v'' 0), Sum.inr false) ∈ M'' → s(Sum.inl (v'' k), Sum.inr true) ∈ M'' →
      (∀ D ∈ 𝒞₀, cycleVerts D ⊆ S → ∃ x y : {z : V // z ∈ S},
        s(Sum.inl x, Sum.inl y) ∈ M' ∧ s(x.1, y.1) ∈ D.edges) →
      (∀ D ∈ 𝒞₀, cycleVerts D ⊆ Sᶜ → ∃ x y : {z : V // z ∈ Sᶜ},
        s(Sum.inl x, Sum.inl y) ∈ M'' ∧ s(x.1, y.1) ∈ D.edges) →
      (∀ D ∈ 𝒞₀, ¬ Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S) →
        s((v' k).1, (v'' k).1) ∈ D.edges ∨
        ∃ x y : {z : V // z ∈ S}, s(Sum.inl x, Sum.inl y) ∈ M' ∧ s(x.1, y.1) ∈ D.edges) →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s((v' 0).1, (v'' 0).1) ∈ M ∧
        ∀ D ∈ 𝒞, ∃ f ∈ M, f ∈ D.edges := by
    intro a b c d a' b' c' d' M' M'' k hk0 hM' hM'' h0' hk' h0'' hk'' hin' hin'' hcr'
    refine ⟨combineFourCutPMTwo v' v'' M' M'' 0 k,
      isPerfectMatchingSet_combineFourCutPMTwo hv'_inj hv''_inj hadj hM' hM'' hk0.symm
        (by decide) (by decide) h0' hk' h0'' hk'',
      Or.inr (Or.inr (Or.inl rfl)), fun D hD ↦ ?_⟩
    by_cases h0D : s((v' 0).1, (v'' 0).1) ∈ D.edges
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h0D⟩
    · by_cases hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)
      · rcases cycle_verts_subset_or_compl_of_disjoint_edgeCut hdisj with hDS | hDSc
        · obtain ⟨x, y, hxyM, hxyD⟩ := hin' D ⟨hD, h0D⟩ hDS
          exact ⟨s(x.1, y.1), Or.inl ⟨x, y, rfl, hxyM⟩, hxyD⟩
        · obtain ⟨x, y, hxyM, hxyD⟩ := hin'' D ⟨hD, h0D⟩ hDSc
          exact ⟨s(x.1, y.1), Or.inr (Or.inl ⟨x, y, rfl, hxyM⟩), hxyD⟩
      · rcases hcr' D ⟨hD, h0D⟩ hdisj with hkD | ⟨x, y, hxyM, hxyD⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), hkD⟩
        · exact ⟨s(x.1, y.1), Or.inl ⟨x, y, rfl, hxyM⟩, hxyD⟩
  have hne0_1 : k'₁ ≠ 0 := by rcases hk'₁ with rfl | rfl <;> decide
  have hne0_2 : k'₂ ≠ 0 := by rcases hk'₂ with rfl | rfl <;> decide
  have hne0_3 : k'₃ ≠ 0 := by rcases hk'₃ with rfl | rfl <;> decide
  rcases fin4_pigeonhole_match hk'₁ hk'₂ hk'₃ hk''₁ hk''₂ hk''₃ with
    (h | h | h) | (h | h | h) | (h | h | h)
  · exact hcomb hne0_1 hM'₁ hM''₁ h0'₁ hk'₁_m h0''₁ (h ▸ hk''₁_m) hin'₁ hin''₁ hcr'₁
  · exact hcomb hne0_1 hM'₁ hM''₂ h0'₁ hk'₁_m h0''₂ (h ▸ hk''₂_m) hin'₁ hin''₂ hcr'₁
  · exact hcomb hne0_1 hM'₁ hM''₃ h0'₁ hk'₁_m h0''₃ (h ▸ hk''₃_m) hin'₁ hin''₃ hcr'₁
  · exact hcomb hne0_2 hM'₂ hM''₁ h0'₂ hk'₂_m h0''₁ (h ▸ hk''₁_m) hin'₂ hin''₁ hcr'₂
  · exact hcomb hne0_2 hM'₂ hM''₂ h0'₂ hk'₂_m h0''₂ (h ▸ hk''₂_m) hin'₂ hin''₂ hcr'₂
  · exact hcomb hne0_2 hM'₂ hM''₃ h0'₂ hk'₂_m h0''₃ (h ▸ hk''₃_m) hin'₂ hin''₃ hcr'₂
  · exact hcomb hne0_3 hM'₃ hM''₁ h0'₃ hk'₃_m h0''₁ (h ▸ hk''₁_m) hin'₃ hin''₁ hcr'₃
  · exact hcomb hne0_3 hM'₃ hM''₂ h0'₃ hk'₃_m h0''₂ (h ▸ hk''₂_m) hin'₃ hin''₂ hcr'₃
  · exact hcomb hne0_3 hM'₃ hM''₃ h0'₃ hk'₃_m h0''₃ (h ▸ hk''₃_m) hin'₃ hin''₃ hcr'₃

private lemma hasCircuitHittingAt_fourCut_side {G : SimpleGraph V} (hG : IsCubic G) {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {v'' : Fin 4 → {x : V // x ∈ Sᶜ}}
    (hv'_inj : Function.Injective v') (hv''_inj : Function.Injective v'')
    (hcut : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    (hHit' : HasAllFourCutHits G S v') (hHit'' : HasAllFourCutHits G Sᶜ v'')
    {x₀ y₀ : {x : V // x ∈ S}} (hxy₀ : G.Adj x₀.1 y₀.1) :
    HasCircuitHittingAt G s(x₀.1, y₀.1) := by
  classical
  have hcut' : edgeCut G Sᶜ = {e | ∃ i : Fin 4, e = s((v'' i).1, (v' i).1)} := by
    rw [edgeCut_compl, hcut]; ext e; simp [Sym2.eq_swap]
  intro 𝒞 h𝒞
  have hsolve_in : ∀ (a b c d : Fin 4), a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d →
      ∃ M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool)),
        IsPerfectMatchingSet (fourCutGlue G S (v' a) (v' b) (v' c) (v' d)) M' ∧
        s(Sum.inl x₀, Sum.inl y₀) ∈ M' ∧
        ∀ D ∈ 𝒞, cycleVerts D ⊆ S → ∃ x y : {z : V // z ∈ S},
          s(Sum.inl x, Sum.inl y) ∈ M' ∧ s(x.1, y.1) ∈ D.edges := by
    intro a b c d ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨𝒞'_in, h𝒞'_in, _, h𝒞'_lift⟩ :=
      fourCutGlue_liftInsideCircuits (v' a) (v' b) (v' c) (v' d) h𝒞
    obtain ⟨M', hM', he', hhit'⟩ :=
      hasCircuitHitting_fourCutGlue_perm hv'_inj hHit' h1 h2 h3 h4 h5 h6
        s(Sum.inl x₀, Sum.inl y₀) hxy₀ 𝒞'_in h𝒞'_in
    refine ⟨M', hM', he', fun D hD hDS ↦ ?_⟩
    obtain ⟨D', hD', hDe⟩ := h𝒞'_lift D hD hDS; obtain ⟨g, hgM', hgD'⟩ := hhit' D' hD'
    obtain ⟨x, y, heq, hxy⟩ := hDe g hgD'; exact ⟨x, y, heq ▸ hgM', hxy⟩
  obtain ⟨M'₁, hM'₁, he'₁, hin'₁⟩ := hsolve_in 0 1 2 3 (by decide)
  obtain ⟨M'₂, hM'₂, he'₂, hin'₂⟩ := hsolve_in 0 2 1 3 (by decide)
  obtain ⟨M'₃, hM'₃, he'₃, hin'₃⟩ := hsolve_in 0 3 1 2 (by decide)
  have hsub2a : ∀ {a b c d : {x : V // x ∈ S}} {M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))},
      IsPerfectMatchingSet (fourCutGlue G S a b c d) M' →
      s(Sum.inl x₀, Sum.inl y₀) ∈ M' → s(Sum.inr false, Sum.inr true) ∈ M' →
      (∀ D ∈ 𝒞, cycleVerts D ⊆ S → ∃ x y : {z : V // z ∈ S},
        s(Sum.inl x, Sum.inl y) ∈ M' ∧ s(x.1, y.1) ∈ D.edges) →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(x₀.1, y₀.1) ∈ M ∧
        ∀ D ∈ 𝒞, ∃ f ∈ M, f ∈ D.edges := by
    intro a b c d M' hM' he' hft' hin'
    obtain ⟨a', b', c', d', 𝒞'', hab', hac', had', hbc', hbd', hcd', hcov'', h𝒞'', hrep''⟩ :=
      fourCutGlue_exists_pairing_avoiding_ft hG hv''_inj (fun i ↦ not_not.mpr (v' i).2)
        (fun i ↦ (hadj i).symm) hcut' h𝒞
    obtain ⟨M'', hM'', hft'', hhit''⟩ :=
      hHit'' a' b' c' d' hab' hac' had' hbc' hbd' hcd' hcov'' s(Sum.inr false, Sum.inr true)
        ((fourCutGlue_adj_inr_inr G Sᶜ a' b' c' d' false true).mpr (by decide)) 𝒞'' h𝒞''
    refine ⟨combineFourCutPMZero M' M'',
      isPerfectMatchingSet_combineFourCutPMZero hM' hM'' hft' hft'',
      Or.inl ⟨x₀, y₀, rfl, he'⟩, fun D hD ↦ ?_⟩
    by_cases hDS : cycleVerts D ⊆ S
    · obtain ⟨x, y, hxyM, hxyD⟩ := hin' D hD hDS
      exact ⟨s(x.1, y.1), Or.inl ⟨x, y, rfl, hxyM⟩, hxyD⟩
    · have hcase : cycleVerts D ⊆ Sᶜ ∨ ¬ Disjoint (D.edges : Set (Sym2 V)) (edgeCut G Sᶜ) := by
        by_cases hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G Sᶜ)
        · exact Or.inl ((cycle_verts_subset_or_compl_of_disjoint_edgeCut hdisj).resolve_right
            fun h ↦ hDS (compl_compl S ▸ h))
        · exact Or.inr hdisj
      obtain ⟨D'', hD'', hnot_ft, hDe''⟩ := hrep'' D hD hcase
      obtain ⟨g, hgM'', hgD''⟩ := hhit'' D'' hD''
      induction g using Sym2.inductionOn with
      | _ z₁ z₂ =>
        rcases z₁ with x | p <;> rcases z₂ with y | q
        · exact ⟨s(x.1, y.1), Or.inr ⟨x, y, rfl, hgM''⟩, hDe'' x y hgD''⟩
        · cases q <;> [cases hM''.eq_of_mem_left (Sym2.eq_swap ▸ hgM'') hft'';
            cases hM''.eq_of_mem_left (Sym2.eq_swap ▸ hgM'') (Sym2.eq_swap ▸ hft'')]
        · cases p <;> [cases hM''.eq_of_mem_left hgM'' hft'';
            cases hM''.eq_of_mem_left hgM'' (Sym2.eq_swap ▸ hft'')]
        · exfalso; have hpq : p ≠ q := hM''.1 hgM''
          have hft_eq : (s(Sum.inr p, Sum.inr q) : Sym2 ({z : V // z ∈ Sᶜ} ⊕ Bool)) =
              s(Sum.inr false, Sum.inr true) := by
            cases p <;> cases q <;> first | exact (hpq rfl).elim | rfl | exact Sym2.eq_swap
          exact hnot_ft (hft_eq ▸ hgD'')
  by_cases hft1 : s(Sum.inr false, Sum.inr true) ∈ M'₁
  · exact hsub2a hM'₁ he'₁ hft1 hin'₁
  by_cases hft2 : s(Sum.inr false, Sum.inr true) ∈ M'₂
  · exact hsub2a hM'₂ he'₂ hft2 hin'₂
  by_cases hft3 : s(Sum.inr false, Sum.inr true) ∈ M'₃
  · exact hsub2a hM'₃ he'₃ hft3 hin'₃
  obtain ⟨a₁, b₁, ha₁, hb₁, ha₁_m, hb₁_m⟩ := fourCutGlue_partners_of_not_ft hM'₁ hft1
  obtain ⟨a₂, b₂, ha₂, hb₂, ha₂_m, hb₂_m⟩ := fourCutGlue_partners_of_not_ft hM'₂ hft2
  obtain ⟨a₃, b₃, ha₃, hb₃, ha₃_m, hb₃_m⟩ := fourCutGlue_partners_of_not_ft hM'₃ hft3
  obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, h1_pq, h23_pr⟩ :=
    exists_shared_endpoint_pair ha₁ hb₁ ha₂ hb₂ ha₃ hb₃
  let 𝒞_no_p : Set (SimpleCycle G) := {D ∈ 𝒞 | s((v'' p).1, (v' p).1) ∉ D.edges}
  obtain ⟨M'', k, hM'', hk_qr, hp'', hk'', hin'', hcr''⟩ :=
    fourCut_solve_side_at_cutEdge hG hv''_inj (fun i ↦ not_not.mpr (v' i).2)
      (fun i ↦ (hadj i).symm) hcut' hHit''
      (h𝒞.mono fun _ h ↦ h.1 : IsDisjointCircuitCollection G 𝒞_no_p)
      ⟨hps, hpq, hpr, hqs.symm, hrs.symm, hqr⟩ fun _ h ↦ h.2
  have hfinish : ∀ {aS bS cS dS : {x : V // x ∈ S}} {M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))}
      {x y : Fin 4}, IsPerfectMatchingSet (fourCutGlue G S aS bS cS dS) M' →
      s(Sum.inl x₀, Sum.inl y₀) ∈ M' →
      s(Sum.inl (v' x), Sum.inr false) ∈ M' → s(Sum.inl (v' y), Sum.inr true) ∈ M' →
      ((x = p ∧ y = k) ∨ (x = k ∧ y = p)) → k ≠ p →
      (∀ D ∈ 𝒞, cycleVerts D ⊆ S → ∃ u w : {z : V // z ∈ S},
        s(Sum.inl u, Sum.inl w) ∈ M' ∧ s(u.1, w.1) ∈ D.edges) →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(x₀.1, y₀.1) ∈ M ∧
        ∀ D ∈ 𝒞, ∃ f ∈ M, f ∈ D.edges := by
    intro aS bS cS dS M' x y hM' he' hx' hy' hxy hkp hin'
    have hpm : IsPerfectMatchingSet G (combineFourCutPMTwo v' v'' M' M'' p k) := hxy.elim
      (fun ⟨h1, h2⟩ ↦ isPerfectMatchingSet_combineFourCutPMTwo hv'_inj hv''_inj hadj hM' hM''
        hkp.symm (by decide) (by decide) (h1 ▸ hx') (h2 ▸ hy') hp'' hk'')
      (fun ⟨h1, h2⟩ ↦ isPerfectMatchingSet_combineFourCutPMTwo hv'_inj hv''_inj hadj hM' hM''
        hkp.symm (by decide) (by decide) (h2 ▸ hy') (h1 ▸ hx') hp'' hk'')
    refine ⟨combineFourCutPMTwo v' v'' M' M'' p k, hpm, Or.inl ⟨x₀, y₀, rfl, he'⟩, fun D hD ↦ ?_⟩
    by_cases hpD : s((v'' p).1, (v' p).1) ∈ D.edges
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), Sym2.eq_swap ▸ hpD⟩
    · by_cases hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G Sᶜ)
      · rcases cycle_verts_subset_or_compl_of_disjoint_edgeCut hdisj with hDSc | hDS
        · obtain ⟨u, w, huwM, huwD⟩ := hin'' D ⟨hD, hpD⟩ hDSc
          exact ⟨s(u.1, w.1), Or.inr (Or.inl ⟨u, w, rfl, huwM⟩), huwD⟩
        · obtain ⟨u, w, huwM, huwD⟩ := hin' D hD (compl_compl S ▸ hDS)
          exact ⟨s(u.1, w.1), Or.inl ⟨u, w, rfl, huwM⟩, huwD⟩
      · rcases hcr'' D ⟨hD, hpD⟩ hdisj with hkD | ⟨u, w, huwM, huwD⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), Sym2.eq_swap ▸ hkD⟩
        · exact ⟨s(u.1, w.1), Or.inr (Or.inl ⟨u, w, rfl, huwM⟩), huwD⟩
  rcases hk_qr with rfl | rfl
  · exact hfinish hM'₁ he'₁ ha₁_m hb₁_m h1_pq hpq.symm hin'₁
  · exact h23_pr.elim (fun h2 ↦ hfinish hM'₂ he'₂ ha₂_m hb₂_m h2 hpr.symm hin'₂)
      (fun h3 ↦ hfinish hM'₃ he'₃ ha₃_m hb₃_m h3 hpr.symm hin'₃)

private def fourCutGlueComplComplIso (G : SimpleGraph V) (S : Set V)
    (a b c d : {x : V // x ∈ Sᶜᶜ}) :
    fourCutGlue G Sᶜᶜ a b c d ≃g
      fourCutGlue G S ⟨a.1, not_not.mp a.2⟩ ⟨b.1, not_not.mp b.2⟩
        ⟨c.1, not_not.mp c.2⟩ ⟨d.1, not_not.mp d.2⟩ where
  toFun := Sum.map (fun x ↦ ⟨x.1, not_not.mp x.2⟩) id
  invFun := Sum.map (fun x ↦ ⟨x.1, not_not.mpr x.2⟩) id
  left_inv := fun z ↦ by cases z <;> rfl
  right_inv := fun z ↦ by cases z <;> rfl
  map_rel_iff' := by
    rintro (x | p) (y | q)
    · rfl
    · cases q <;> simp [fourCutGlue_adj_inl_inr, Subtype.ext_iff]
    · cases p <;> simp [fourCutGlue_adj_inr_inl, Subtype.ext_iff]
    · rfl

/-- Circuit-hitting lifting across a general 4-edge-cut: if `G` is a cubic graph with a 4-edge-cut
`edgeCut G S` having 8 pairwise distinct endpoints `(v', v'')` such that every `fourCutGlue`
reduction on both sides `S` and `Sᶜ` satisfies `HasCircuitHitting`, then `G` satisfies
`HasCircuitHitting`. -/
theorem IsCubic.hasCircuitHitting_of_cyclicFourCut_of_no_fourCycle {G : SimpleGraph V}
    (hG : IsCubic G) {S : Set V}
    {v' : Fin 4 → {x : V // x ∈ S}} {v'' : Fin 4 → {x : V // x ∈ Sᶜ}}
    (hv'_inj : Function.Injective v') (hv''_inj : Function.Injective v'')
    (hcut : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    (hHit' : ∀ (a b c d : {x : V // x ∈ S}),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∀ u, (∃ i : Fin 4, u = v' i) ↔ u = a ∨ u = b ∨ u = c ∨ u = d) →
      HasCircuitHitting (fourCutGlue G S a b c d))
    (hHit'' : ∀ (a b c d : {x : V // x ∈ Sᶜ}),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∀ u, (∃ i : Fin 4, u = v'' i) ↔ u = a ∨ u = b ∨ u = c ∨ u = d) →
      HasCircuitHitting (fourCutGlue G Sᶜ a b c d)) :
    HasCircuitHitting G := by
  classical
  have hcut_rot : ∀ k : Fin 4, HasCircuitHittingAt G s((v' k).1, (v'' k).1) := fun k ↦ by
    let rot : Fin 4 ≃ Fin 4 := Equiv.addRight k
    have hrot_cut : edgeCut G S = {e | ∃ i : Fin 4, e = s((v' (rot i)).1, (v'' (rot i)).1)} := by
      rw [hcut]; ext e
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j - k, by simpa [rot] using hj⟩, fun ⟨i, hi⟩ ↦ ⟨i + k, hi⟩⟩
    simpa [rot] using hasCircuitHittingAt_fourCut_edgeCut_zero hG
      (hv'_inj.comp rot.injective) (hv''_inj.comp rot.injective) hrot_cut (fun i ↦ hadj (rot i))
      (fun a b c d h1 h2 h3 h4 h5 h6 hcov ↦ hHit' a b c d h1 h2 h3 h4 h5 h6 fun u ↦
        ⟨fun ⟨j, hj⟩ ↦ (hcov u).mp ⟨j - k, by simpa [rot] using hj⟩,
         fun hu ↦ let ⟨i, hi⟩ := (hcov u).mpr hu; ⟨rot i, hi⟩⟩)
      (fun a b c d h1 h2 h3 h4 h5 h6 hcov ↦ hHit'' a b c d h1 h2 h3 h4 h5 h6 fun u ↦
        ⟨fun ⟨j, hj⟩ ↦ (hcov u).mp ⟨j - k, by simpa [rot] using hj⟩,
         fun hu ↦ let ⟨i, hi⟩ := (hcov u).mpr hu; ⟨rot i, hi⟩⟩)
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : G.Adj x y := he
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact hasCircuitHittingAt_fourCut_side hG hv'_inj hv''_inj hcut hadj hHit' hHit''
        (x₀ := ⟨x, hx⟩) (y₀ := ⟨y, hy⟩) hxy
    · have hcr : s(x, y) ∈ edgeCut G S := ⟨hxy, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hx, hy⟩)⟩
      rw [hcut] at hcr; obtain ⟨k, hk⟩ := hcr; exact hk ▸ hcut_rot k
    · have hcr : s(x, y) ∈ edgeCut G S := ⟨hxy, Sym2.crosses_mk_iff.mpr (Or.inr ⟨hy, hx⟩)⟩
      rw [hcut] at hcr; obtain ⟨k, hk⟩ := hcr; exact hk ▸ hcut_rot k
    · let w'' : Fin 4 → {z : V // z ∈ Sᶜᶜ} := fun i ↦ ⟨(v' i).1, not_not.mpr (v' i).2⟩
      have hw''_inj : Function.Injective w'' := fun i j h ↦ hv'_inj (Subtype.ext (Subtype.mk.inj h))
      have hcut' : edgeCut G Sᶜ = {e | ∃ i : Fin 4, e = s((v'' i).1, (w'' i).1)} := by
        rw [edgeCut_compl, hcut]; ext f; simp [w'', Sym2.eq_swap]
      have inj : ∀ {u w : {z : V // z ∈ Sᶜᶜ}}, u ≠ w →
          (⟨u.1, not_not.mp u.2⟩ : {z : V // z ∈ S}) ≠ ⟨w.1, not_not.mp w.2⟩ :=
        fun h heq ↦ h (Subtype.ext (Subtype.mk.inj heq))
      have hHit''' : HasAllFourCutHits G Sᶜᶜ w'' := fun a b c d h1 h2 h3 h4 h5 h6 hcov ↦
        (iso_hasCircuitHitting_iff (fourCutGlueComplComplIso G S a b c d)).mpr
          (hHit' ⟨a.1, not_not.mp a.2⟩ ⟨b.1, not_not.mp b.2⟩ ⟨c.1, not_not.mp c.2⟩
            ⟨d.1, not_not.mp d.2⟩ (inj h1) (inj h2) (inj h3) (inj h4) (inj h5) (inj h6) fun u ↦ by
              simpa [w'', Subtype.ext_iff] using hcov ⟨u.1, not_not.mpr u.2⟩)
      exact hasCircuitHittingAt_fourCut_side hG hv''_inj hw''_inj hcut' (fun i ↦ (hadj i).symm)
        hHit'' hHit''' (x₀ := ⟨x, hx⟩) (y₀ := ⟨y, hy⟩) hxy

end FourCutGeneralLifting

end Papers.arxiv_2309_06944
