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

public import Papers.arxiv_2309_06944.ThreeCutOps

import Mathlib.Tactic.FinCases

/-!
# Cyclic 3-Edge-Cut Circuit-Hitting Lifting (Claim 2)

Formalization of cycle cut-parity, circuit splitting across a 3-edge-cut, and circuit-hitting
lifting across general cyclic 3-edge-cuts (Case A) and triangle 3-edge-cuts (Case B) from Claim 2
of Section 3 of arXiv:2309.06944.

## Main declarations
- `cycle_even_ncard_inter_edgeCut`
- `IsCubic.hasCircuitHitting_of_threeCut_of_sides`,
  `IsCubic.hasCircuitHitting_of_triangle_contraction`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (Claim 2, lines 275–320): cycle-cutting parity, circuit splitting and lifting, and
  circuit-hitting lifting for Case A (`hasCircuitHitting_of_threeCut_of_sides`) and Case B
  (`hasCircuitHitting_of_triangle_contraction`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 3. Cycle Parity and Circuit Splitting Across a 3-Edge-Cut -/

section CycleSplitting

variable {V : Type*}

private lemma walk_even_count_crosses_iff {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (S : Set V) [DecidablePred fun e : Sym2 V ↦ e.Crosses S] :
    Even (p.edges.filter fun e ↦ e.Crosses S).length ↔ (a ∈ S ↔ b ∈ S) := by
  induction p with
  | nil => simp
  | @cons x y _ _ q ih =>
    rw [Walk.edges_cons, List.filter_cons]
    by_cases hxy : s(x, y).Crosses S
    · simp only [hxy, decide_true, ↓reduceIte, List.length_cons, Nat.even_add_one]
      have hne : ¬ (x ∈ S ↔ y ∈ S) := by
        rw [Sym2.crosses_mk_iff] at hxy; tauto
      rw [ih]; tauto
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]
      have heq : x ∈ S ↔ y ∈ S := by
        rw [Sym2.crosses_mk_iff] at hxy; tauto
      rw [ih]; tauto

/-- Every simple cycle intersects every edge-cut in an even number of edges. -/
theorem cycle_even_ncard_inter_edgeCut {G : SimpleGraph V} (C : SimpleCycle G)
    (S : Set V) : Even ((C.edges : Set (Sym2 V)) ∩ edgeCut G S).ncard := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have hev : Even (c.edges.filter fun e ↦ e.Crosses S).length :=
    (walk_even_count_crosses_iff c S).mpr Iff.rfl
  let l := c.edges.filter fun e ↦ e.Crosses S
  have hnodup : l.Nodup := hc.isTrail.edges_nodup.filter _
  have hset : ((SimpleCycle.ofWalk c hc).edges : Set (Sym2 V)) ∩ edgeCut G S =
      (l.toFinset : Set (Sym2 V)) := by
    ext e
    simp only [Set.mem_inter_iff, Finset.mem_coe, SimpleCycle.mem_edges_ofWalk_iff,
      mem_edgeCut_iff, List.mem_toFinset, l, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨he, _, hcr⟩ ↦ ⟨he, hcr⟩,
      fun ⟨he, hcr⟩ ↦ ⟨he, c.edges_subset_edgeSet he, hcr⟩⟩
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]
  exact hev

private lemma disjoint_or_two_inter_edgeCut_of_ncard_eq_three {G : SimpleGraph V} {S : Set V}
    (hcut_card : (edgeCut G S).ncard = 3) (hcut_fin : (edgeCut G S).Finite)
    (C : SimpleCycle G) :
    Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S) ∨
      ((C.edges : Set (Sym2 V)) ∩ edgeCut G S).ncard = 2 := by
  have hev := cycle_even_ncard_inter_edgeCut C S
  have hle : ((C.edges : Set (Sym2 V)) ∩ edgeCut G S).ncard ≤ 3 := by
    have := Set.ncard_le_ncard (s := (C.edges : Set (Sym2 V)) ∩ edgeCut G S)
      Set.inter_subset_right hcut_fin
    omega
  obtain ⟨k, hk⟩ := hev
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · left
    rw [Set.disjoint_iff_inter_eq_empty]
    have h0 : ((C.edges : Set (Sym2 V)) ∩ edgeCut G S).ncard = 0 := by omega
    exact ((Set.ncard_eq_zero (C.edges.finite_toSet.inter_of_left _)).mp h0)
  · right; omega

private lemma atMostOne_cycle_inter_edgeCut {G : SimpleGraph V} (hG : IsCubic G) {S : Set V}
    (hcut_card : (edgeCut G S).ncard = 3) (hcut_fin : (edgeCut G S).Finite)
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞)
    {C₁ C₂ : SimpleCycle G} (hC₁ : C₁ ∈ 𝒞) (hC₂ : C₂ ∈ 𝒞)
    (h1 : ¬ Disjoint (C₁.edges : Set (Sym2 V)) (edgeCut G S))
    (h2 : ¬ Disjoint (C₂.edges : Set (Sym2 V)) (edgeCut G S)) : C₁ = C₂ := by
  by_contra hne
  have hc1 :=
    (disjoint_or_two_inter_edgeCut_of_ncard_eq_three hcut_card hcut_fin C₁).resolve_left h1
  have hc2 :=
    (disjoint_or_two_inter_edgeCut_of_ncard_eq_three hcut_card hcut_fin C₂).resolve_left h2
  have hdisj_edges : Disjoint (C₁.edges : Set (Sym2 V)) (C₂.edges : Set (Sym2 V)) :=
    (hG.disjoint_verts_iff_disjoint_edges C₁ C₂).mp (h𝒞 hC₁ hC₂ hne)
  have hdisj_inter :
      Disjoint ((C₁.edges : Set (Sym2 V)) ∩ edgeCut G S)
        ((C₂.edges : Set (Sym2 V)) ∩ edgeCut G S) :=
    hdisj_edges.mono Set.inter_subset_left Set.inter_subset_left
  have hunion_sub :
      ((C₁.edges : Set (Sym2 V)) ∩ edgeCut G S) ∪ ((C₂.edges : Set (Sym2 V)) ∩ edgeCut G S) ⊆
        edgeCut G S :=
    Set.union_subset Set.inter_subset_right Set.inter_subset_right
  have hle := Set.ncard_le_ncard hunion_sub hcut_fin
  rw [Set.ncard_union_eq hdisj_inter] at hle
  omega

private lemma mem_support_of_mem_verts_ofWalk {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) {v : V} (hv : v ∈ (cycleVerts (SimpleCycle.ofWalk c hc))) : v ∈ c.support := by
  obtain ⟨e, he, hve⟩ := hv
  induction e using Sym2.inductionOn with
  | _ a b =>
    exact (Sym2.mem_iff.mp hve).elim (· ▸ c.fst_mem_support_of_mem_edges he)
      (· ▸ c.snd_mem_support_of_mem_edges he)

private lemma walk_mem_of_no_crosses {G : SimpleGraph V} {T : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ T) (hno : ∀ e ∈ p.edges, ¬ e.Crosses T) :
    ∀ z ∈ p.support, z ∈ T := by
  induction p with
  | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | @cons x y _ _ q ih =>
    intro z hz
    have hxy : ¬ s(x, y).Crosses T := hno _ (by simp)
    have hy : y ∈ T := by
      rw [Sym2.crosses_mk_iff] at hxy
      by_contra hy; exact hxy (Or.inl ⟨ha, hy⟩)
    rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hz) with rfl | hzq
    · exact ha
    · exact ih hy (fun e he ↦ hno e (by simp [he])) z hzq

private lemma cycle_verts_subset_of_disjoint_edgeCut {G : SimpleGraph V} {T : Set V}
    {C : SimpleCycle G} (hdisj : Disjoint (C.edges : Set (Sym2 V)) (edgeCut G T))
    {v₀ : V} (hv₀C : v₀ ∈ cycleVerts C) (hv₀T : v₀ ∈ T) : (cycleVerts C) ⊆ T := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have hv₀_supp : v₀ ∈ c.support := mem_support_of_mem_verts_ofWalk c hc hv₀C
  let c' := c.rotate v₀ hv₀_supp
  have hc' : c'.IsCycle := hc.rotate hv₀_supp
  have hc'_eq : SimpleCycle.ofWalk c' hc' = SimpleCycle.ofWalk c hc :=
    SimpleCycle.ofWalk_rotate c hc hv₀_supp
  have hno : ∀ e ∈ c'.edges, ¬ e.Crosses T := fun e he hcr ↦ by
    have he_edges : e ∈ ((SimpleCycle.ofWalk c hc).edges : Set (Sym2 V)) := by
      rw [← hc'_eq]; exact he
    exact Set.disjoint_left.mp hdisj he_edges
      ⟨(SimpleCycle.ofWalk c hc).edges_subset_edgeSet he_edges, hcr⟩
  intro v hv
  have hv' : v ∈ (cycleVerts (SimpleCycle.ofWalk c' hc')) := hc'_eq ▸ hv
  exact walk_mem_of_no_crosses c' hv₀T hno v (mem_support_of_mem_verts_ofWalk c' hc' hv')

private def liftWalkInSet {G : SimpleGraph V} {T : Set V} (w : Fin 3 → {x : V // x ∈ T}) :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ T),
      (contractThreeCut G T w).Walk
        (Sum.inl ⟨a, hp a p.start_mem_support⟩)
        (Sum.inl ⟨b, hp b p.end_mem_support⟩)
  | _, _, .nil, _ => .nil
  | x, _, @Walk.cons _ _ _ y _ hadj q, hp =>
    Walk.cons (show (contractThreeCut G T w).Adj (Sum.inl ⟨x, hp x (by simp)⟩)
        (Sum.inl ⟨y, hp y (by simp [q.start_mem_support])⟩) from hadj)
      (liftWalkInSet w q fun z hz ↦ hp z (by simp [hz]))

private lemma liftWalkInSet_edges {G : SimpleGraph V} {T : Set V} (w : Fin 3 → {x : V // x ∈ T})
    (v₀ : V) {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ T) :
    (liftWalkInSet w p hp).edges.map (Sym2.map (Sum.elim Subtype.val (fun _ ↦ v₀))) =
      p.edges := by
  induction p with
  | nil => rfl
  | @cons x y _ hadj q ih =>
    simp only [liftWalkInSet, Walk.edges_cons, List.map_cons, Sym2.map_mk, Sum.elim_inl]
    congr 1
    exact ih (fun z hz ↦ hp z (by simp [hz]))

private lemma liftWalkInSet_mem_edges_iff {G : SimpleGraph V} {T : Set V}
    (w : Fin 3 → {x : V // x ∈ T}) {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ T)
    (e : Sym2 ({x : V // x ∈ T} ⊕ Unit)) :
    e ∈ (liftWalkInSet w p hp).edges ↔
      ∃ x y : {z : V // z ∈ T}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ p.edges := by
  induction p with
  | nil => simp [liftWalkInSet]
  | @cons x y _ hadj q ih =>
    simp only [liftWalkInSet, Walk.edges_cons, List.mem_cons]
    refine ⟨fun h ↦ h.elim (fun he ↦ ⟨⟨x, hp x (by simp)⟩, ⟨y, hp y (by simp)⟩, he, Or.inl rfl⟩)
        (fun hq ↦ ?_), fun ⟨x', y', he, hmem⟩ ↦ ?_⟩
    · obtain ⟨x', y', he, hmem⟩ := (ih (fun z hz ↦ hp z (by simp [hz]))).mp hq
      exact ⟨x', y', he, Or.inr hmem⟩
    · rcases hmem with hhead | htail
      · left
        rw [he]
        rcases Sym2.eq_iff.mp hhead with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hx' : x' = ⟨x, hp x (by simp)⟩ := Subtype.ext h1
          have hy' : y' = ⟨y, hp y (by simp)⟩ := Subtype.ext h2
          rw [hx', hy']
        · have hx' : x' = ⟨y, hp y (by simp)⟩ := Subtype.ext h1
          have hy' : y' = ⟨x, hp x (by simp)⟩ := Subtype.ext h2
          rw [hx', hy', Sym2.eq_swap]
      · right
        exact (ih (fun z hz ↦ hp z (by simp [hz]))).mpr ⟨x', y', he, htail⟩

private lemma liftWalkInSet_support {G : SimpleGraph V} {T : Set V}
    (w : Fin 3 → {x : V // x ∈ T}) (v₀ : V) {a b : V} (p : G.Walk a b)
    (hp : ∀ z ∈ p.support, z ∈ T) :
    (liftWalkInSet w p hp).support.map (Sum.elim Subtype.val (fun _ ↦ v₀)) = p.support := by
  induction p with
  | nil => rfl
  | @cons x y _ _ q ih =>
    simp only [liftWalkInSet, Walk.support_cons, List.map_cons, Sum.elim_inl]
    congr 1
    exact ih (fun z hz ↦ hp z (by simp [hz]))

private lemma liftWalkInSet_isPath {G : SimpleGraph V} {T : Set V}
    (w : Fin 3 → {x : V // x ∈ T}) {a b : V} {p : G.Walk a b} (hp_path : p.IsPath)
    (hp : ∀ z ∈ p.support, z ∈ T) : (liftWalkInSet w p hp).IsPath := by
  refine Walk.IsPath.mk' (List.Nodup.of_map (Sum.elim Subtype.val (fun _ ↦ a)) ?_)
  rw [liftWalkInSet_support]
  exact hp_path.support_nodup

private lemma liftWalkInSet_inr_notMem_support {G : SimpleGraph V} {T : Set V}
    (w : Fin 3 → {x : V // x ∈ T}) {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ T) :
    Sum.inr () ∉ (liftWalkInSet w p hp).support := by
  intro hmem
  induction p with
  | nil => simp [liftWalkInSet] at hmem
  | @cons x y _ _ q ih =>
    simp only [liftWalkInSet, Walk.support_cons, List.mem_cons, reduceCtorEq, false_or] at hmem
    exact ih (fun z hz ↦ hp z (by simp [hz])) hmem

private lemma mem_verts_of_mem_support_cycle {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) {v : V} (hv : v ∈ c.support) : v ∈ (cycleVerts (SimpleCycle.ofWalk c hc)) := by
  have hinc : ∀ {a b : V} (r : G.Walk a b),
      v ∈ r.support → v = a ∨ ∃ e ∈ r.edges, v ∈ e := fun r ↦ by
    induction r with
    | nil => intro h; exact Or.inl (by simpa using h)
    | @cons a₁ b₁ _ _ s ih =>
      intro h; rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ h) with rfl | hs
      · exact Or.inl rfl
      · rcases ih hs with hvb | ⟨e, he, hve⟩
        · exact Or.inr ⟨s(a₁, b₁), by simp, hvb ▸ Sym2.mem_mk_right a₁ b₁⟩
        · exact Or.inr ⟨e, by simp [he], hve⟩
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ w _ hadj q =>
    rcases hinc (Walk.cons hadj q) hv with rfl | ⟨e, he, hve⟩
    · exact ⟨s(v, w), by simp, Sym2.mem_mk_left v w⟩
    · exact ⟨e, he, hve⟩

private lemma liftCycle_exists {G : SimpleGraph V} {T : Set V} (w : Fin 3 → {x : V // x ∈ T})
    {C : SimpleCycle G} (hCT : (cycleVerts C) ⊆ T) :
    ∃ C' : SimpleCycle (contractThreeCut G T w),
      (∀ e, e ∈ C'.edges ↔ ∃ x y : {z : V // z ∈ T}, e = s(Sum.inl x, Sum.inl y) ∧
        s(x.1, y.1) ∈ C.edges) ∧
      (cycleVerts C') = Sum.inl '' {x : {z : V // z ∈ T} | x.1 ∈ cycleVerts C} := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have hsupp : ∀ z ∈ c.support, z ∈ T := fun z hz ↦
    hCT (mem_verts_of_mem_support_cycle c hc hz)
  have hc'_cyc : (liftWalkInSet w c hsupp).IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨Walk.IsTrail.mk ?_, ?_, ?_⟩
    · refine List.Nodup.of_map (Sym2.map (Sum.elim Subtype.val (fun _ ↦ u))) ?_
      rw [liftWalkInSet_edges]; exact hc.isTrail.edges_nodup
    · cases c with | nil => exact (hc.ne_nil rfl).elim | cons _ _ => simp [liftWalkInSet]
    · have hmap_tail : (liftWalkInSet w c hsupp).support.tail.map
          (Sum.elim Subtype.val (fun _ ↦ u)) = c.support.tail := by
        have hs := liftWalkInSet_support w u c hsupp
        cases h1 : (liftWalkInSet w c hsupp).support with
        | nil => simp [Walk.support_ne_nil] at h1
        | cons _ tl =>
          cases h2 : c.support with
          | nil => simp [Walk.support_ne_nil] at h2
          | cons _ tl' => rw [h1, h2, List.map_cons, List.cons.injEq] at hs; simpa using hs.2
      exact List.Nodup.of_map (Sum.elim Subtype.val (fun _ ↦ u))
        (by rw [hmap_tail]; exact hc.support_nodup)
  let C' := SimpleCycle.ofWalk (liftWalkInSet w c hsupp) hc'_cyc
  have hedge : ∀ e, e ∈ C'.edges ↔ ∃ x y : {z : V // z ∈ T}, e = s(Sum.inl x, Sum.inl y) ∧
      s(x.1, y.1) ∈ (SimpleCycle.ofWalk c hc).edges := fun e ↦ by
    simp only [C', SimpleCycle.mem_edges_ofWalk_iff]
    exact liftWalkInSet_mem_edges_iff w c hsupp e
  have hverts : (cycleVerts C') =
      Sum.inl '' {x : {z : V // z ∈ T} | x.1 ∈ (cycleVerts (SimpleCycle.ofWalk c hc))} := by
    ext v; simp only [mem_cycleVerts_iff, hedge, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, ⟨x, y, rfl, hxy⟩, hv⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨x, ⟨s(x.1, y.1), hxy, Sym2.mem_mk_left x.1 y.1⟩, rfl⟩
      · exact ⟨y, ⟨s(x.1, y.1), hxy, Sym2.mem_mk_right x.1 y.1⟩, rfl⟩
    · rintro ⟨x, ⟨e, he, hxe⟩, rfl⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · have hb : b ∈ T := hCT ⟨s(x.1, b), he, Sym2.mem_mk_right x.1 b⟩
          exact ⟨s(Sum.inl x, Sum.inl ⟨b, hb⟩), ⟨x, ⟨b, hb⟩, rfl, he⟩, Sym2.mem_mk_left _ _⟩
        · have ha : a ∈ T := hCT ⟨s(a, x.1), he, Sym2.mem_mk_left a x.1⟩
          exact ⟨s(Sum.inl ⟨a, ha⟩, Sum.inl x), ⟨⟨a, ha⟩, x, rfl, he⟩, Sym2.mem_mk_right _ _⟩
  exact ⟨C', hedge, hverts⟩

private lemma exists_cycle_walk_starting_edge_aux {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) (c₁ : G.Walk x x) (hc₁ : c₁.IsCycle) (hmem₁ : s(x, y) ∈ c₁.edges) :
    ∃ (q : G.Walk y x) (hc : (Walk.cons hxy q).IsCycle),
      SimpleCycle.ofWalk (Walk.cons hxy q) hc = SimpleCycle.ofWalk c₁ hc₁ := by
  classical
  cases c₁ with
  | nil => exact (hc₁.ne_nil rfl).elim
  | @cons _ z _ hxz q₁ =>
    by_cases hzy : z = y
    · subst hzy
      exact ⟨q₁, hc₁, rfl⟩
    · have hq₁_path : q₁.IsPath := ((Walk.cons_isCycle_iff q₁ hxz).mp hc₁).1
      have hmem_q₁ : s(x, y) ∈ q₁.edges := by
        simp only [Walk.edges_cons, List.mem_cons] at hmem₁
        refine hmem₁.resolve_left fun h ↦ ?_
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hzy h2.symm
        · exact hxz.ne h1
      have hmem_rev : s(x, y) ∈ q₁.reverse.edges := by rwa [Walk.edges_reverse, List.mem_reverse]
      have hrev_path : q₁.reverse.IsPath := hq₁_path.reverse
      cases hqr : q₁.reverse with
      | nil => exact (hxz.ne rfl).elim
      | @cons _ w _ hxw r =>
        have hr_supp : x ∉ r.support := by
          have := hrev_path.support_nodup
          rw [hqr, Walk.support_cons, List.nodup_cons] at this
          exact this.1
        have hr_edges : s(x, y) ∉ r.edges := fun h ↦ hr_supp (r.fst_mem_support_of_mem_edges h)
        rw [hqr, Walk.edges_cons, List.mem_cons] at hmem_rev
        have hwy : w = y := by
          rcases hmem_rev.resolve_right hr_edges with h
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2.symm
          · exact (hxw.ne h1).elim
        subst hwy
        have hrev_cyc : (Walk.cons hxz q₁).reverse.IsCycle := hc₁.reverse
        have hrev_eq : (Walk.cons hxz q₁).reverse = Walk.cons hxw (r.concat hxz.symm) := by
          rw [Walk.reverse_cons, hqr, Walk.concat_eq_append]
          rfl
        have hcons_cyc : (Walk.cons hxw (r.concat hxz.symm)).IsCycle := hrev_eq ▸ hrev_cyc
        refine ⟨r.concat hxz.symm, hcons_cyc, ?_⟩
        rw [← SimpleCycle.ofWalk_reverse (Walk.cons hxz q₁) hc₁]
        ext e
        simp only [SimpleCycle.mem_edges_ofWalk_iff, hrev_eq]

private lemma exists_cycle_walk_starting_edge {G : SimpleGraph V} {C : SimpleCycle G}
    {x y : V} (hxy : G.Adj x y) (hmem : s(x, y) ∈ C.edges) :
    ∃ (q : G.Walk y x) (hc : (Walk.cons hxy q).IsCycle),
      SimpleCycle.ofWalk (Walk.cons hxy q) hc = C := by
  classical
  obtain ⟨u, c₀, hc₀, rfl⟩ := C.exists_ofWalk_eq
  have hx_supp : x ∈ c₀.support := c₀.fst_mem_support_of_mem_edges hmem
  let c₁ := c₀.rotate x hx_supp
  have hc₁ : c₁.IsCycle := hc₀.rotate hx_supp
  have hC₁ : SimpleCycle.ofWalk c₁ hc₁ = SimpleCycle.ofWalk c₀ hc₀ :=
    SimpleCycle.ofWalk_rotate c₀ hc₀ hx_supp
  have hmem₁ : s(x, y) ∈ c₁.edges := by
    rw [← SimpleCycle.mem_edges_ofWalk_iff _ hc₁, hC₁, SimpleCycle.mem_edges_ofWalk_iff]
    exact hmem
  obtain ⟨q, hc, heq⟩ := exists_cycle_walk_starting_edge_aux hxy c₁ hc₁ hmem₁
  exact ⟨q, hc, heq.trans hC₁⟩

private lemma exists_crosses_of_walk {G : SimpleGraph V} {T : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∉ T) (hb : b ∈ T) : ∃ e ∈ p.edges, e.Crosses T := by
  classical
  by_contra! hno
  have hfilt : (p.edges.filter fun e ↦ e.Crosses T) = [] :=
    List.filter_eq_nil_iff.mpr fun e he ↦ by simp [hno e he]
  have hiff := (walk_even_count_crosses_iff p T).mp
    (by rw [hfilt, List.length_nil]; exact Even.zero)
  exact ha (hiff.mpr hb)

private lemma splitCycle_exists {G : SimpleGraph V} {T : Set V}
    (w : Fin 3 → {x : V // x ∈ T}) (u : Fin 3 → {x : V // x ∉ T})
    (hw_inj : Function.Injective w) (hadj : ∀ i : Fin 3, G.Adj (w i).1 (u i).1)
    {C : SimpleCycle G} {a b : Fin 3} (hab : a ≠ b)
    (hinter : (C.edges : Set (Sym2 V)) ∩ edgeCut G T =
      {s((w a).1, (u a).1), s((w b).1, (u b).1)}) :
    ∃ C' : SimpleCycle (contractThreeCut G T w),
      (∀ e, e ∈ C'.edges ↔ e = s(Sum.inl (w a), Sum.inr ()) ∨
        e = s(Sum.inl (w b), Sum.inr ()) ∨
        ∃ x y : {z : V // z ∈ T}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ C.edges) ∧
      (∀ z ∈ cycleVerts C',
        z = Sum.inr () ∨ ∃ x : {v : V // v ∈ T}, z = Sum.inl x ∧ x.1 ∈ cycleVerts C) := by
  classical
  have hmem_a : s((w a).1, (u a).1) ∈ C.edges :=
    (by rw [hinter]; simp : s((w a).1, (u a).1) ∈ (C.edges : Set (Sym2 V)) ∩ edgeCut G T).1
  obtain ⟨q, hc, hC_eq⟩ := exists_cycle_walk_starting_edge (hadj a) hmem_a
  rcases (Walk.cons_isCycle_iff q (hadj a)).mp hc with ⟨hq_path, hnot_a⟩
  have hq_cross : ∀ e ∈ q.edges, e.Crosses T → e = s((w b).1, (u b).1) := fun e he hcr ↦ by
    have heC : e ∈ (C.edges : Set (Sym2 V)) := by
      rw [← hC_eq]; simp [SimpleCycle.mem_edges_ofWalk_iff, he]
    have he_in : e ∈ (C.edges : Set (Sym2 V)) ∩ edgeCut G T :=
      ⟨heC, q.edges_subset_edgeSet he, hcr⟩
    rw [hinter] at he_in
    exact he_in.elim (fun h ↦ (hnot_a (h ▸ he)).elim) id
  obtain ⟨ec, hec_q, hec_cr⟩ := exists_crosses_of_walk q (u a).2 (w a).2
  have hwb_supp : (w b).1 ∈ q.support :=
    q.fst_mem_support_of_mem_edges (hq_cross ec hec_q hec_cr ▸ hec_q)
  let q₁ := q.takeUntil (w b).1 hwb_supp
  let q₂ := q.dropUntil (w b).1 hwb_supp
  have hq_edges : q₁.edges ++ q₂.edges = q.edges := by
    rw [← Walk.edges_append, q.take_spec hwb_supp]
  have hnot_b_q₂ : s((w b).1, (u b).1) ∉ q₂.edges := fun hmem₂ ↦ by
    have hnot₁ : s((w b).1, (u b).1) ∉ q₁.edges := fun hmem₁ ↦
      List.disjoint_left.mp (hq_path.isTrail.disjoint_edges_takeUntil_dropUntil hwb_supp)
        hmem₁ hmem₂
    obtain ⟨et, het, hcr⟩ := exists_crosses_of_walk q₁ (u a).2 (w b).2
    exact hnot₁ (hq_cross et (hq_edges ▸ List.mem_append_left _ het) hcr ▸ het)
  have hq₂_mem : ∀ z ∈ q₂.support, z ∈ T := walk_mem_of_no_crosses q₂ (w b).2 fun e he hcr ↦
    hnot_b_q₂ (hq_cross e (hq_edges ▸ List.mem_append_right _ he) hcr ▸ he)
  have hq₁_mem : ∀ z ∈ q₁.support, z ∈ T → z = (w b).1 := fun z hz hzT ↦ by
    by_contra hzne
    obtain ⟨et, het_t, het_cr⟩ := exists_crosses_of_walk (q₁.takeUntil z hz) (u a).2 hzT
    have het_eq := hq_cross et
      (hq_edges ▸ List.mem_append_left _ (q₁.edges_takeUntil_subset_edges hz het_t)) het_cr
    exact Walk.endpoint_notMem_support_takeUntil (hq_path.takeUntil hwb_supp) hz (Ne.symm hzne)
      ((q₁.takeUntil z hz).fst_mem_support_of_mem_edges (het_eq ▸ het_t))
  have hq₁_no_both : ∀ x y : {z : V // z ∈ T}, s(x.1, y.1) ∉ q₁.edges := fun x y hxy ↦
    (q₁.edges_subset_edgeSet hxy).ne ((hq₁_mem x.1 (q₁.fst_mem_support_of_mem_edges hxy) x.2).trans
      (hq₁_mem y.1 (q₁.snd_mem_support_of_mem_edges hxy) y.2).symm)
  let G' := contractThreeCut G T w
  let q₂' := liftWalkInSet w q₂ hq₂_mem
  let q₂'' : G'.Walk (Sum.inl (w b)) (Sum.inl (w a)) :=
    q₂'.copy (congrArg Sum.inl (Subtype.eta (w b) _)) (congrArg Sum.inl (Subtype.eta (w a) _))
  have ha_adj : G'.Adj (Sum.inl (w a)) (Sum.inr ()) := ⟨a, rfl⟩
  have hb_adj : G'.Adj (Sum.inr ()) (Sum.inl (w b)) := ⟨b, rfl⟩
  let p' : G'.Walk (Sum.inl (w b)) (Sum.inr ()) := q₂''.concat ha_adj
  have hq₂''_path : q₂''.IsPath := by
    simpa [q₂''] using liftWalkInSet_isPath w (hq_path.dropUntil hwb_supp) hq₂_mem
  have hp'_path : p'.IsPath := by
    refine Walk.IsPath.mk' ?_; rw [Walk.support_concat, List.nodup_append]
    refine ⟨hq₂''_path.support_nodup, List.nodup_singleton _, fun z hz y hy heq ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst heq
    have hnot : Sum.inr () ∉ q₂''.support := by
      simpa [q₂''] using liftWalkInSet_inr_notMem_support w q₂ hq₂_mem
    exact hnot hz
  have hnot_b_p' : s(Sum.inr (), Sum.inl (w b)) ∉ p'.edges := by
    simp only [p', Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · obtain ⟨x, y, heq, _⟩ := (liftWalkInSet_mem_edges_iff w q₂ hq₂_mem _).mp
        (by simpa [q₂''] using h)
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · exact hab (hw_inj (Sum.inl.inj h2.symm))
  let C' := SimpleCycle.ofWalk (Walk.cons hb_adj p')
    ((Walk.cons_isCycle_iff p' hb_adj).mpr ⟨hp'_path, hnot_b_p'⟩)
  have hedge : ∀ e, e ∈ C'.edges ↔ e = s(Sum.inl (w a), Sum.inr ()) ∨
      e = s(Sum.inl (w b), Sum.inr ()) ∨
      ∃ x y : {z : V // z ∈ T}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ C.edges := fun e ↦ by
    dsimp only [C', p']
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, Walk.edges_concat, Walk.edges_copy,
      List.mem_cons, List.concat_eq_append, List.mem_append, List.mem_singleton,
      Sym2.eq_swap (a := Sum.inr ())]
    change e = s(Sum.inl (w b), Sum.inr ()) ∨
        e ∈ (liftWalkInSet w q₂ hq₂_mem).edges ∨ e = s(Sum.inl (w a), Sum.inr ()) ↔ _
    rw [liftWalkInSet_mem_edges_iff w q₂ hq₂_mem]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨x, y, rfl, hxy⟩ | rfl)
      · right; left; rfl
      · right; right; refine ⟨x, y, rfl, ?_⟩
        rw [← hC_eq, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, List.mem_cons]
        right; rw [← hq_edges, List.mem_append]; exact Or.inr hxy
      · left; rfl
    · rintro (rfl | rfl | ⟨x, y, rfl, hxy⟩)
      · right; right; rfl
      · left; rfl
      · right; left; refine ⟨x, y, rfl, ?_⟩
        rw [← hC_eq, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, List.mem_cons] at hxy
        rcases hxy with hhead | htail
        · exfalso; rcases Sym2.eq_iff.mp hhead with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (u a).2 (h2 ▸ y.2)
          · exact (u a).2 (h1 ▸ x.2)
        · rw [← hq_edges, List.mem_append] at htail; exact htail.resolve_left (hq₁_no_both x y)
  refine ⟨C', hedge, fun z ⟨e, he, hze⟩ ↦ ?_⟩
  have hbC : s((w b).1, (u b).1) ∈ C.edges :=
    (by rw [hinter]; simp : s((w b).1, (u b).1) ∈ (C.edges : Set (Sym2 V)) ∩ edgeCut G T).1
  rcases (hedge e).mp he with rfl | rfl | ⟨x, y, rfl, hxy⟩
  · rcases Sym2.mem_iff.mp hze with rfl | rfl
    · exact Or.inr ⟨w a, rfl, ⟨s((w a).1, (u a).1), hmem_a, Sym2.mem_mk_left _ _⟩⟩
    · exact Or.inl rfl
  · rcases Sym2.mem_iff.mp hze with rfl | rfl
    · exact Or.inr ⟨w b, rfl, ⟨s((w b).1, (u b).1), hbC, Sym2.mem_mk_left _ _⟩⟩
    · exact Or.inl rfl
  · rcases Sym2.mem_iff.mp hze with rfl | rfl
    · exact Or.inr ⟨x, rfl, ⟨s(x.1, y.1), hxy, Sym2.mem_mk_left _ _⟩⟩
    · exact Or.inr ⟨y, rfl, ⟨s(x.1, y.1), hxy, Sym2.mem_mk_right _ _⟩⟩

end CycleSplitting

/-! ### 4. Matching Combination and Circuit-Hitting Lifting (Claim 2) -/

section CircuitHittingLifting

variable {V : Type*}

private def combineThreeCutPM (S : Set V)
    (v' : Fin 3 → {x : V // x ∈ S}) (v'' : Fin 3 → {x : V // x ∈ Sᶜ})
    (M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Unit)))
    (M'' : Set (Sym2 ({x : V // x ∈ Sᶜ} ⊕ Unit))) (k : Fin 3) : Set (Sym2 V) :=
  {e | e = s((v' k).1, (v'' k).1) ∨
    (∃ x y : {z : V // z ∈ S}, e = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M') ∨
    (∃ x y : {z : V // z ∈ Sᶜ}, e = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M'')}

private lemma combinePM_side_unique {G : SimpleGraph V} {T : Set V}
    {w : Fin 3 → {x : V // x ∈ T}} {u : Fin 3 → {x : V // x ∉ T}}
    {M' : Set (Sym2 ({x : V // x ∈ T} ⊕ Unit))}
    (hM' : IsPerfectMatchingSet (contractThreeCut G T w) M')
    {k : Fin 3} (hk' : s(Sum.inl (w k), Sum.inr ()) ∈ M') (z : {x : V // x ∈ T}) :
    ∃! y : V, s(z.1, y) = s((w k).1, (u k).1) ∨
      ∃ a b : {x : V // x ∈ T}, s(z.1, y) = s(a.1, b.1) ∧ s(Sum.inl a, Sum.inl b) ∈ M' := by
  by_cases hzw : z = w k
  · refine ⟨(u k).1, Or.inl (by rw [hzw]), fun y' hy' ↦ ?_⟩
    rcases hy' with hcut | ⟨a, b, heq, hMab⟩
    · exact (Sym2.eq_iff.mp hcut).elim And.right (fun ⟨h1, _⟩ ↦ ((u k).2 (h1 ▸ z.2)).elim)
    · exfalso; rcases Sym2.eq_iff.mp heq with ⟨hza, _⟩ | ⟨hzb, _⟩
      · cases hM'.eq_of_mem_left hk' ((hzw.symm.trans (Subtype.ext hza)) ▸ hMab)
      · cases hM'.eq_of_mem_left hk' ((hzw.symm.trans (Subtype.ext hzb)) ▸ (Sym2.eq_swap ▸ hMab))
  · obtain ⟨p, hp, hp_uniq⟩ := hM'.2 (Sum.inl z)
    rcases p with y₀ | ⟨⟩
    · refine ⟨y₀.1, Or.inr ⟨z, y₀, rfl, hp⟩, fun y' hy' ↦ ?_⟩
      rcases hy' with hcut | ⟨a, b, heq, hMab⟩
      · exfalso; exact (Sym2.eq_iff.mp hcut).elim (fun ⟨h1, _⟩ ↦ hzw (Subtype.ext h1))
          (fun ⟨h1, _⟩ ↦ (u k).2 (h1 ▸ z.2))
      · have hzy' : ∃ hy' : y' ∈ T, s(Sum.inl z, Sum.inl ⟨y', hy'⟩) ∈ M' := by
          rcases Sym2.eq_iff.mp heq with ⟨hza, hyb⟩ | ⟨hzb, hya⟩
          · refine ⟨hyb ▸ b.2, ?_⟩
            have h1 : z = a := Subtype.ext hza
            have h2 : (⟨y', hyb ▸ b.2⟩ : {x : V // x ∈ T}) = b := Subtype.ext hyb
            rw [h1, h2]; exact hMab
          · refine ⟨hya ▸ a.2, ?_⟩
            have h1 : z = b := Subtype.ext hzb
            have h2 : (⟨y', hya ▸ a.2⟩ : {x : V // x ∈ T}) = a := Subtype.ext hya
            rw [h1, h2, Sym2.eq_swap]; exact hMab
        obtain ⟨hy', hzy'⟩ := hzy'
        exact congrArg Subtype.val (Sum.inl.inj (hp_uniq (Sum.inl ⟨y', hy'⟩) hzy'))
    · exact (hzw (Sum.inl.inj (hM'.eq_of_mem_left (Sym2.eq_swap ▸ hp) (Sym2.eq_swap ▸ hk')))).elim

private lemma isPerfectMatchingSet_combineThreeCutPM {G : SimpleGraph V} {S : Set V}
    {v' : Fin 3 → {x : V // x ∈ S}} {v'' : Fin 3 → {x : V // x ∈ Sᶜ}}
    (hadj : ∀ i : Fin 3, G.Adj (v' i).1 (v'' i).1)
    {M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Unit))}
    {M'' : Set (Sym2 ({x : V // x ∈ Sᶜ} ⊕ Unit))}
    (hM' : IsPerfectMatchingSet (contractThreeCut G S v') M')
    (hM'' : IsPerfectMatchingSet (contractThreeCut G Sᶜ v'') M'')
    {k : Fin 3} (hk' : s(Sum.inl (v' k), Sum.inr ()) ∈ M')
    (hk'' : s(Sum.inl (v'' k), Sum.inr ()) ∈ M'') :
    IsPerfectMatchingSet G (combineThreeCutPM S v' v'' M' M'' k) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · rintro e (rfl | ⟨x, y, rfl, hxy⟩ | ⟨x, y, rfl, hxy⟩)
    · exact hadj k
    · exact hM'.1 hxy
    · exact hM''.1 hxy
  · by_cases hv : v ∈ S
    · obtain ⟨y, hy, hy_uniq⟩ := combinePM_side_unique hM' hk' ⟨v, hv⟩
      refine ⟨y, hy.elim Or.inl (fun h ↦ Or.inr (Or.inl h)), fun y' hy' ↦ hy_uniq y' ?_⟩
      rcases hy' with h1 | h2 | ⟨a, b, heq, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · exfalso; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact a.2 (h1 ▸ hv)
        · exact b.2 (h1 ▸ hv)
    · let u'' : Fin 3 → {x : V // x ∉ Sᶜ} := fun i ↦ ⟨(v' i).1, not_not.mpr (v' i).2⟩
      obtain ⟨y, hy, hy_uniq⟩ := combinePM_side_unique (u := u'') hM'' hk'' ⟨v, hv⟩
      refine ⟨y, hy.elim (fun h ↦ Or.inl (h.trans Sym2.eq_swap)) (fun h ↦ Or.inr (Or.inr h)),
        fun y' hy' ↦ hy_uniq y' ?_⟩
      rcases hy' with h1 | ⟨a, b, heq, _⟩ | h3
      · exact Or.inl (h1.trans Sym2.eq_swap)
      · exfalso; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv (h1 ▸ a.2)
        · exact hv (h1 ▸ b.2)
      · exact Or.inr h3

private lemma buildSideCircuits {G : SimpleGraph V} (hG : IsCubic G) {T : Set V}
    (w : Fin 3 → {x : V // x ∈ T}) (u : Fin 3 → {x : V // x ∉ T})
    (hw_inj : Function.Injective w) (hadj : ∀ i : Fin 3, G.Adj (w i).1 (u i).1)
    (hcut_eq : edgeCut G T = {e | ∃ i : Fin 3, e = s((w i).1, (u i).1)})
    (hcut_card : (edgeCut G T).ncard = 3)
    {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞) :
    ∃ 𝒞' : Set (SimpleCycle (contractThreeCut G T w)),
      IsDisjointCircuitCollection (contractThreeCut G T w) 𝒞' ∧
      (∀ C ∈ 𝒞, Disjoint (C.edges : Set (Sym2 V)) (edgeCut G T) → (cycleVerts C) ⊆ T →
        ∃ C' ∈ 𝒞', ∀ e ∈ C'.edges,
          ∃ x y : {z : V // z ∈ T}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ C.edges) ∧
      (∀ C ∈ 𝒞, ¬ Disjoint (C.edges : Set (Sym2 V)) (edgeCut G T) →
        ∃ (a b : Fin 3) (C' : SimpleCycle (contractThreeCut G T w)),
          a ≠ b ∧ C' ∈ 𝒞' ∧
          s((w a).1, (u a).1) ∈ C.edges ∧ s((w b).1, (u b).1) ∈ C.edges ∧
          (∀ e ∈ C'.edges, e = s(Sum.inl (w a), Sum.inr ()) ∨
            e = s(Sum.inl (w b), Sum.inr ()) ∨
            ∃ x y : {z : V // z ∈ T}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ C.edges)) := by
  classical
  have hcut_fin : (edgeCut G T).Finite := by
    have : edgeCut G T = Set.range (fun i : Fin 3 ↦ s((w i).1, (u i).1)) := by
      rw [hcut_eq]; ext e; simp [eq_comm]
    rw [this]; exact Set.finite_range _
  have hsplit_pair : ∀ C : SimpleCycle G, ¬ Disjoint (C.edges : Set (Sym2 V)) (edgeCut G T) →
      ∃ a b : Fin 3, a ≠ b ∧ (C.edges : Set (Sym2 V)) ∩ edgeCut G T =
        {s((w a).1, (u a).1), s((w b).1, (u b).1)} := fun C hnd ↦ by
    have h2 :=
      (disjoint_or_two_inter_edgeCut_of_ncard_eq_three hcut_card hcut_fin C).resolve_left hnd
    obtain ⟨f₁, f₂, hf12, hf_eq⟩ := Set.ncard_eq_two.mp h2
    have hf₁_cut := (by rw [hf_eq]; simp : f₁ ∈ (C.edges : Set (Sym2 V)) ∩ edgeCut G T).2
    have hf₂_cut := (by rw [hf_eq]; simp : f₂ ∈ (C.edges : Set (Sym2 V)) ∩ edgeCut G T).2
    rw [hcut_eq] at hf₁_cut hf₂_cut
    obtain ⟨a, ha⟩ := hf₁_cut; obtain ⟨b, hb⟩ := hf₂_cut
    exact ⟨a, b, fun h ↦ hf12 (ha.trans (h ▸ hb.symm)), by rw [hf_eq, ha, hb]⟩
  let 𝒞'_lift : Set (SimpleCycle (contractThreeCut G T w)) :=
    {C' | ∃ (C : SimpleCycle G) (h : C ∈ 𝒞 ∧ Disjoint (C.edges : Set (Sym2 V)) (edgeCut G T) ∧
      (cycleVerts C) ⊆ T), C' = (liftCycle_exists w h.2.2).choose}
  let 𝒞'_split : Set (SimpleCycle (contractThreeCut G T w)) :=
    {C' | ∃ (C : SimpleCycle G) (h : C ∈ 𝒞 ∧ ¬ Disjoint (C.edges : Set (Sym2 V)) (edgeCut G T)),
      let hab_ex := hsplit_pair C h.2
      C' = (splitCycle_exists w u hw_inj hadj hab_ex.choose_spec.choose_spec.1
        hab_ex.choose_spec.choose_spec.2).choose}
  have hdisj_ls : ∀ {C₁ C₂ : SimpleCycle G}
      (h₁ : C₁ ∈ 𝒞 ∧ Disjoint (C₁.edges : Set (Sym2 V)) (edgeCut G T) ∧ (cycleVerts C₁) ⊆ T)
      (h₂ : C₂ ∈ 𝒞 ∧ ¬ Disjoint (C₂.edges : Set (Sym2 V)) (edgeCut G T)),
      Disjoint (cycleVerts (liftCycle_exists w h₁.2.2).choose)
        (cycleVerts (splitCycle_exists w u hw_inj hadj
          (hsplit_pair C₂ h₂.2).choose_spec.choose_spec.1
          (hsplit_pair C₂ h₂.2).choose_spec.choose_spec.2).choose) := by
    intro C₁ C₂ h₁ h₂
    have hneC : C₁ ≠ C₂ := fun heq ↦ by subst heq; exact h₂.2 h₁.2.1
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    rw [(liftCycle_exists w h₁.2.2).choose_spec.2] at hz₁
    obtain ⟨x₁, hx₁, rfl⟩ := hz₁
    rcases (splitCycle_exists w u hw_inj hadj (hsplit_pair C₂ h₂.2).choose_spec.choose_spec.1
      (hsplit_pair C₂ h₂.2).choose_spec.choose_spec.2).choose_spec.2 _ hz₂ with
      heq | ⟨x₂, heq, hx₂⟩
    · cases heq
    · exact Set.disjoint_left.mp (h𝒞 h₁.1 h₂.1 hneC) hx₁
        ((congrArg Subtype.val (Sum.inl.inj heq)) ▸ hx₂)
  refine ⟨𝒞'_lift ∪ 𝒞'_split, ?_, ?_, ?_⟩
  · intro C'₁ h₁ C'₂ h₂ hne
    rcases h₁ with ⟨C₁, h₁', rfl⟩ | ⟨C₁, h₁', rfl⟩ <;>
      rcases h₂ with ⟨C₂, h₂', rfl⟩ | ⟨C₂, h₂', rfl⟩
    · have hneC : C₁ ≠ C₂ := fun heq ↦ by subst heq; exact hne rfl
      rw [Set.disjoint_left]; intro z hz₁ hz₂
      rw [(liftCycle_exists w h₁'.2.2).choose_spec.2] at hz₁
      rw [(liftCycle_exists w h₂'.2.2).choose_spec.2] at hz₂
      obtain ⟨x₁, hx₁, rfl⟩ := hz₁; obtain ⟨x₂, hx₂, heq⟩ := hz₂
      exact Set.disjoint_left.mp (h𝒞 h₁'.1 h₂'.1 hneC) hx₁
        ((congrArg Subtype.val (Sum.inl.inj heq)) ▸ hx₂)
    · exact hdisj_ls h₁' h₂'
    · exact (hdisj_ls h₂' h₁').symm
    · exfalso; apply hne
      have heqC := atMostOne_cycle_inter_edgeCut hG hcut_card hcut_fin h𝒞 h₁'.1 h₂'.1 h₁'.2 h₂'.2
      subst heqC; rfl
  · intro C hC hdisj hCT
    exact ⟨_, Or.inl ⟨C, ⟨hC, hdisj, hCT⟩, rfl⟩,
      fun e he ↦ ((liftCycle_exists w hCT).choose_spec.1 e).mp he⟩
  · intro C hC hnd
    let hab_ex := hsplit_pair C hnd
    let a := hab_ex.choose; let b := hab_ex.choose_spec.choose
    have hab := hab_ex.choose_spec.choose_spec.1
    have hinter := hab_ex.choose_spec.choose_spec.2
    have ha_in : s((w a).1, (u a).1) ∈ (C.edges : Set (Sym2 V)) ∩ edgeCut G T := by
      rw [hinter]; exact Set.mem_insert _ _
    have hb_in : s((w b).1, (u b).1) ∈ (C.edges : Set (Sym2 V)) ∩ edgeCut G T := by
      rw [hinter]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    refine ⟨a, b, _, hab, Or.inr ⟨C, ⟨hC, hnd⟩, rfl⟩, ha_in.1, hb_in.1,
      fun e he ↦ ((splitCycle_exists w u hw_inj hadj hab hinter).choose_spec.1 e).mp he⟩

private lemma hit_left_or_crossing_of_M' {G : SimpleGraph V} {S : Set V}
    {v' : Fin 3 → {x : V // x ∈ S}} {v'' : Fin 3 → {x : V // x ∈ Sᶜ}}
    (hv'_inj : Function.Injective v')
    {M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Unit))}
    {M'' : Set (Sym2 ({x : V // x ∈ Sᶜ} ⊕ Unit))}
    (hM' : IsPerfectMatchingSet (contractThreeCut G S v') M')
    {k : Fin 3} (hk' : s(Sum.inl (v' k), Sum.inr ()) ∈ M')
    {𝒞' : Set (SimpleCycle (contractThreeCut G S v'))}
    (hhit' : ∀ C' ∈ 𝒞', ∃ g ∈ M', g ∈ C'.edges)
    {C : SimpleCycle G}
    (h_lift : Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S) → (cycleVerts C) ⊆ S →
      ∃ C' ∈ 𝒞', ∀ e ∈ C'.edges,
        ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ C.edges)
    (h_split : ¬ Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S) →
      ∃ (a b : Fin 3) (C' : SimpleCycle (contractThreeCut G S v')),
        a ≠ b ∧ C' ∈ 𝒞' ∧
        s((v' a).1, (v'' a).1) ∈ C.edges ∧ s((v' b).1, (v'' b).1) ∈ C.edges ∧
        (∀ e ∈ C'.edges, e = s(Sum.inl (v' a), Sum.inr ()) ∨
          e = s(Sum.inl (v' b), Sum.inr ()) ∨
          ∃ x y : {z : V // z ∈ S}, e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ C.edges))
    (h_side : Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S) → ¬ (cycleVerts C) ⊆ S →
      ∃ f ∈ combineThreeCutPM S v' v'' M' M'' k, f ∈ C.edges) :
    ∃ f ∈ combineThreeCutPM S v' v'' M' M'' k, f ∈ C.edges := by
  by_cases hdisj : Disjoint (C.edges : Set (Sym2 V)) (edgeCut G S)
  · by_cases hCS : (cycleVerts C) ⊆ S
    · obtain ⟨C', hC', hC'_edges⟩ := h_lift hdisj hCS
      obtain ⟨g, hgM, hgC⟩ := hhit' C' hC'
      obtain ⟨x, y, rfl, hxy⟩ := hC'_edges g hgC
      exact ⟨s(x.1, y.1), Or.inr (Or.inl ⟨x, y, rfl, hgM⟩), hxy⟩
    · exact h_side hdisj hCS
  · obtain ⟨a, b, C', _, hC', haC, hbC, hC'_edges⟩ := h_split hdisj
    by_cases hka : k = a
    · exact ⟨s((v' k).1, (v'' k).1), Or.inl rfl, hka ▸ haC⟩
    · by_cases hkb : k = b
      · exact ⟨s((v' k).1, (v'' k).1), Or.inl rfl, hkb ▸ hbC⟩
      · obtain ⟨g, hgM, hgC⟩ := hhit' C' hC'
        rcases hC'_edges g hgC with rfl | rfl | ⟨x, y, rfl, hxy⟩
        · exact absurd (hv'_inj (Sum.inl.inj (hM'.eq_of_mem_left
            (Sym2.eq_swap ▸ hk') (Sym2.eq_swap ▸ hgM)))) hka
        · exact absurd (hv'_inj (Sum.inl.inj (hM'.eq_of_mem_left
            (Sym2.eq_swap ▸ hk') (Sym2.eq_swap ▸ hgM)))) hkb
        · exact ⟨s(x.1, y.1), Or.inr (Or.inl ⟨x, y, rfl, hgM⟩), hxy⟩

private lemma threeCut_edges_card_three {G : SimpleGraph V} {S : Set V}
    {v' : Fin 3 → {x : V // x ∈ S}} {v'' : Fin 3 → {x : V // x ∈ Sᶜ}}
    (hv'_inj : Function.Injective v')
    (hcut : edgeCut G S = {e | ∃ i : Fin 3, e = s((v' i).1, (v'' i).1)}) :
    (edgeCut G S).ncard = 3 := by
  have himg : edgeCut G S = Set.range (fun i : Fin 3 ↦ s((v' i).1, (v'' i).1)) := by
    rw [hcut]; ext e; simp [eq_comm]
  rw [himg, Set.ncard_range_of_injective fun i j h ↦ ?_]
  · exact Nat.card_fin 3
  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hv'_inj (Subtype.ext h1)
    · exact ((v'' j).2 (h1 ▸ (v' i).2)).elim

private lemma cycle_some_vert {G : SimpleGraph V} (C : SimpleCycle G) : ∃ v : V,
    v ∈ cycleVerts C := by
  have h3 := C.three_le_length
  rw [SimpleCycle.length_def] at h3
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < C.edges.card)
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨a, s(a, b), he, Sym2.mem_mk_left a b⟩

private lemma hasCircuitHittingAt_of_threeCut_left {G : SimpleGraph V} (hG : IsCubic G) {S : Set V}
    {v' : Fin 3 → {x : V // x ∈ S}} {v'' : Fin 3 → {x : V // x ∈ Sᶜ}}
    (hv'_inj : Function.Injective v') (hv''_inj : Function.Injective v'')
    (hadj : ∀ i : Fin 3, G.Adj (v' i).1 (v'' i).1)
    (hcut : edgeCut G S = {e | ∃ i : Fin 3, e = s((v' i).1, (v'' i).1)})
    (hHit' : HasCircuitHitting (contractThreeCut G S v'))
    (hHit'' : HasCircuitHitting (contractThreeCut G Sᶜ v''))
    {e : Sym2 V} (he : e ∈ edgeCut G S ∨
      ∃ x y : {z : V // z ∈ S}, e = s(x.1, y.1) ∧ G.Adj x.1 y.1) :
    HasCircuitHittingAt G e := by
  classical
  intro 𝒞 h𝒞
  have hcut_3 : (edgeCut G S).ncard = 3 := threeCut_edges_card_three hv'_inj hcut
  let u' : Fin 3 → {x : V // x ∉ Sᶜ} := fun i ↦ ⟨(v' i).1, not_not.mpr (v' i).2⟩
  have hcut_c : edgeCut G Sᶜ = {e | ∃ i : Fin 3, e = s((v'' i).1, (u' i).1)} := by
    rw [edgeCut_compl, hcut]; ext f; simp [u', Sym2.eq_swap]
  have hcut_c_3 : (edgeCut G Sᶜ).ncard = 3 := by rw [edgeCut_compl]; exact hcut_3
  obtain ⟨𝒞', h𝒞', h𝒞'_lift, h𝒞'_split⟩ :=
    buildSideCircuits hG v' v'' hv'_inj hadj hcut hcut_3 h𝒞
  obtain ⟨𝒞'', h𝒞'', h𝒞''_lift, _⟩ :=
    buildSideCircuits hG v'' u' hv''_inj (fun i ↦ (hadj i).symm) hcut_c hcut_c_3 h𝒞
  have hex_k : ∃ (k : Fin 3) (M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Unit))),
      IsPerfectMatchingSet (contractThreeCut G S v') M' ∧
      s(Sum.inl (v' k), Sum.inr ()) ∈ M' ∧ (∀ C' ∈ 𝒞', ∃ g ∈ M', g ∈ C'.edges) ∧
      (e = s((v' k).1, (v'' k).1) ∨
        ∃ x y : {z : V // z ∈ S}, e = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M') := by
    rcases he with he_cut | ⟨x₀, y₀, rfl, hxy₀⟩
    · rw [hcut] at he_cut; obtain ⟨k, rfl⟩ := he_cut
      obtain ⟨M', hM', hk', hhit'⟩ := hHit' s(Sum.inl (v' k), Sum.inr ()) ⟨k, rfl⟩ 𝒞' h𝒞'
      exact ⟨k, M', hM', hk', hhit', Or.inl rfl⟩
    · obtain ⟨M', hM', he', hhit'⟩ := hHit' s(Sum.inl x₀, Sum.inl y₀) hxy₀ 𝒞' h𝒞'
      obtain ⟨z, hz⟩ := (hM'.2 (Sum.inr ())).exists
      rcases z with w | ⟨⟩
      · obtain ⟨k, hk⟩ := (hM'.1 hz : w ∈ Set.range v')
        exact ⟨k, M', hM', hk ▸ Sym2.eq_swap ▸ hz, hhit', Or.inr ⟨x₀, y₀, rfl, he'⟩⟩
      · exact ((contractThreeCut G S v').loopless.irrefl (Sum.inr ()) (hM'.1 hz)).elim
  obtain ⟨k, M', hM', hk', hhit', heM'⟩ := hex_k
  obtain ⟨M'', hM'', hk'', hhit''⟩ := hHit'' s(Sum.inl (v'' k), Sum.inr ()) ⟨k, rfl⟩ 𝒞'' h𝒞''
  refine ⟨combineThreeCutPM S v' v'' M' M'' k,
    isPerfectMatchingSet_combineThreeCutPM hadj hM' hM'' hk' hk'',
    heM'.elim (· ▸ Or.inl rfl) (fun ⟨x, y, h1, h2⟩ ↦ h1 ▸ Or.inr (Or.inl ⟨x, y, rfl, h2⟩)),
    fun C hC ↦ hit_left_or_crossing_of_M' hv'_inj hM' hk' hhit' (h𝒞'_lift C hC) (h𝒞'_split C hC)
      fun hdisj hnotS ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := cycle_some_vert C
  have hz₀S : z₀ ∉ S := fun hz₀S ↦ hnotS (cycle_verts_subset_of_disjoint_edgeCut hdisj hz₀ hz₀S)
  have hdisj_c : Disjoint (C.edges : Set (Sym2 V)) (edgeCut G Sᶜ) := by rwa [edgeCut_compl]
  obtain ⟨C'', hC'', hC''_edges⟩ :=
    h𝒞''_lift C hC hdisj_c (cycle_verts_subset_of_disjoint_edgeCut hdisj_c hz₀ hz₀S)
  obtain ⟨g, hgM, hgC⟩ := hhit'' C'' hC''
  obtain ⟨x, y, rfl, hxy⟩ := hC''_edges g hgC
  exact ⟨s(x.1, y.1), Or.inr (Or.inr ⟨x, y, rfl, hgM⟩), hxy⟩

/-- **Circuit-hitting lifting across a 3-edge-cut (Case A)**: if both 3-cut contractions of a
cubic graph satisfy `HasCircuitHitting`, then `G` satisfies `HasCircuitHitting`. -/
theorem IsCubic.hasCircuitHitting_of_threeCut_of_sides {G : SimpleGraph V} (hG : IsCubic G)
    {S : Set V} {v' : Fin 3 → {x : V // x ∈ S}} {v'' : Fin 3 → {x : V // x ∈ Sᶜ}}
    (hv'_inj : Function.Injective v') (hv''_inj : Function.Injective v'')
    (hadj : ∀ i : Fin 3, G.Adj (v' i).1 (v'' i).1)
    (hcut : edgeCut G S = {e | ∃ i : Fin 3, e = s((v' i).1, (v'' i).1)})
    (hHit' : HasCircuitHitting (contractThreeCut G S v'))
    (hHit'' : HasCircuitHitting (contractThreeCut G Sᶜ v'')) : HasCircuitHitting G := by
  classical
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : G.Adj x y := he
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact hasCircuitHittingAt_of_threeCut_left hG hv'_inj hv''_inj hadj hcut hHit' hHit''
        (Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, hxy⟩)
    · exact hasCircuitHittingAt_of_threeCut_left hG hv'_inj hv''_inj hadj hcut hHit' hHit''
        (Or.inl ⟨hxy, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hx, hy⟩)⟩)
    · exact hasCircuitHittingAt_of_threeCut_left hG hv'_inj hv''_inj hadj hcut hHit' hHit''
        (Or.inl ⟨hxy, Sym2.crosses_mk_iff.mpr (Or.inr ⟨hy, hx⟩)⟩)
    · let u' : Fin 3 → {z : V // z ∈ Sᶜᶜ} := fun i ↦ ⟨(v' i).1, not_not.mpr (v' i).2⟩
      have hcut_c : edgeCut G Sᶜ = {e | ∃ i : Fin 3, e = s((v'' i).1, (u' i).1)} := by
        rw [edgeCut_compl, hcut]; ext f; simp [u', Sym2.eq_swap]
      have hu'_inj : Function.Injective u' := fun i j hij ↦
        hv'_inj (Subtype.ext (congrArg (fun z : {v : V // v ∈ Sᶜᶜ} ↦ z.1) hij))
      have hHit'_c : HasCircuitHitting (contractThreeCut G Sᶜᶜ u') := by
        let eqv : {z : V // z ∈ S} ⊕ Unit ≃ {z : V // z ∈ Sᶜᶜ} ⊕ Unit :=
          Equiv.sumCongr
            { toFun := fun z ↦ ⟨z.1, not_not.mpr z.2⟩,
              invFun := fun z ↦ ⟨z.1, not_not.mp z.2⟩,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
            (Equiv.refl _)
        let iso : contractThreeCut G S v' ≃g contractThreeCut G Sᶜᶜ u' :=
          { toEquiv := eqv, map_rel_iff' := fun {a b} ↦ by
              rcases a with p | ⟨⟩ <;> rcases b with q | ⟨⟩ <;> simp [eqv, u', Subtype.ext_iff] }
        exact (iso_hasCircuitHitting_iff iso).mp hHit'
      exact hasCircuitHittingAt_of_threeCut_left hG hv''_inj hu'_inj (fun i ↦ (hadj i).symm)
        hcut_c hHit'' hHit'_c (Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, hxy⟩)

private def triangleOppPM {T : Set V} (v'' : Fin 3 → {x : V // x ∈ T}) (k : Fin 3) :
    Set (Sym2 ({x : V // x ∈ T} ⊕ Unit)) :=
  {s(Sum.inl (v'' k), Sum.inr ()), s(Sum.inl (v'' (k + 1)), Sum.inl (v'' (k + 2)))}

private lemma isPerfectMatchingSet_triangleOppPM {G : SimpleGraph V} {T : Set V}
    {v'' : Fin 3 → {x : V // x ∈ T}} (hv''_inj : Function.Injective v'')
    (hv''_surj : Function.Surjective v'')
    (ht_adj : ∀ i j : Fin 3, i ≠ j → G.Adj (v'' i).1 (v'' j).1) (k : Fin 3) :
    IsPerfectMatchingSet (contractThreeCut G T v'') (triangleOppPM v'' k) := by
  have hk1 : k ≠ k + 1 := by fin_cases k <;> decide
  have hk2 : k ≠ k + 2 := by fin_cases k <;> decide
  have h12 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have hmem_k : ∀ i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := fun i ↦ by
    fin_cases k <;> fin_cases i <;> decide
  refine ⟨fun e he ↦ he.elim (fun h ↦ h ▸ ⟨k, rfl⟩) (fun h ↦ h ▸ ht_adj (k + 1) (k + 2) h12),
    fun z ↦ ?_⟩
  rcases z with x | ⟨⟩
  · obtain ⟨i, rfl⟩ := hv''_surj x
    rcases hmem_k i with rfl | rfl | rfl
    · refine ⟨Sum.inr (), Or.inl rfl, fun w hw ↦ hw.elim
        (fun h ↦ (Sym2.eq_iff.mp h).elim And.right (fun ⟨h1, _⟩ ↦ by cases h1))
        (fun h ↦ by exfalso; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hk1 (hv''_inj (Sum.inl.inj h1))
                    · exact hk2 (hv''_inj (Sum.inl.inj h1)))⟩
    · refine ⟨Sum.inl (v'' (k + 2)), Or.inr rfl, fun w hw ↦ hw.elim
        (fun h ↦ by exfalso; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hk1.symm (hv''_inj (Sum.inl.inj h1))
                    · cases h1)
        (fun h ↦ (Sym2.eq_iff.mp h).elim And.right
          (fun ⟨h1, _⟩ ↦ absurd (hv''_inj (Sum.inl.inj h1)) h12))⟩
    · refine ⟨Sum.inl (v'' (k + 1)), Or.inr Sym2.eq_swap, fun w hw ↦ hw.elim
        (fun h ↦ by exfalso; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hk2.symm (hv''_inj (Sum.inl.inj h1))
                    · cases h1)
        (fun h ↦ (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ absurd (hv''_inj (Sum.inl.inj h1)) h12.symm)
          And.right)⟩
  · refine ⟨Sum.inl (v'' k), Or.inl Sym2.eq_swap, fun w hw ↦ hw.elim
      (fun h ↦ (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ by cases h1) And.right)
      (fun h ↦ by exfalso; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1)⟩

/-- **Circuit-hitting lifting across a triangle 3-edge-cut (Case B)**: if the triangle contraction
`contractThreeCut G (cycleVerts T)ᶜ v'` of a cubic graph satisfies `HasCircuitHitting`,
    then `G` satisfies
`HasCircuitHitting`. -/
theorem IsCubic.hasCircuitHitting_of_triangle_contraction {G : SimpleGraph V} (hG : IsCubic G)
    {T : SimpleCycle G} (hT : T.length = 3)
    {v' : Fin 3 → {x : V // x ∈ (cycleVerts T)ᶜ}} {v'' : Fin 3 → {x : V // x ∈ cycleVerts T}}
    (hv'_inj : Function.Injective v') (hv''_inj : Function.Injective v'')
    (hv''_surj : Function.Surjective v'')
    (hadj : ∀ i : Fin 3, G.Adj (v' i).1 (v'' i).1)
    (hcut : edgeCut G (cycleVerts T)ᶜ = {e | ∃ i : Fin 3, e = s((v' i).1, (v'' i).1)})
    (hHit' : HasCircuitHitting (contractThreeCut G (cycleVerts T)ᶜ v')) : HasCircuitHitting G := by
  classical
  obtain ⟨ht_adj, hT_all⟩ := triangle_all_edges_adj hT hv''_inj
  let w'' : Fin 3 → {x : V // x ∈ (cycleVerts T)ᶜᶜ} := fun i ↦ ⟨(v'' i).1, not_not.mpr (v'' i).2⟩
  have hw''_inj : Function.Injective w'' := fun i j hij ↦
    hv''_inj (Subtype.ext (congrArg (fun z : {v : V // v ∈ (cycleVerts T)ᶜᶜ} ↦ z.1) hij))
  have hw''_surj : Function.Surjective w'' := fun ⟨x, hx⟩ ↦
    let ⟨i, hi⟩ := hv''_surj ⟨x, not_not.mp hx⟩
    ⟨i, Subtype.ext (congrArg (fun z : {v : V // v ∈ cycleVerts T} ↦ z.1) hi)⟩
  have hcut_w : edgeCut G (cycleVerts T)ᶜ = {e | ∃ i : Fin 3, e = s((v' i).1, (w'' i).1)} := hcut
  have hcut_3 : (edgeCut G (cycleVerts T)ᶜ).ncard = 3 := threeCut_edges_card_three hv'_inj hcut_w
  intro e he 𝒞 h𝒞
  obtain ⟨𝒞', h𝒞', h𝒞'_lift, h𝒞'_split⟩ :=
    buildSideCircuits hG v' w'' hv'_inj hadj hcut_w hcut_3 h𝒞
  have hex_k : ∃ (k : Fin 3) (M' : Set (Sym2 ({x : V // x ∈ (cycleVerts T)ᶜ} ⊕ Unit))),
      IsPerfectMatchingSet (contractThreeCut G (cycleVerts T)ᶜ v') M' ∧
      s(Sum.inl (v' k), Sum.inr ()) ∈ M' ∧ (∀ C' ∈ 𝒞', ∃ g ∈ M', g ∈ C'.edges) ∧
      (e = s((v' k).1, (w'' k).1) ∨ e = s((w'' (k + 1)).1, (w'' (k + 2)).1) ∨
        ∃ x y : {z : V // z ∈ (cycleVerts T)ᶜ}, e = s(x.1, y.1) ∧ s(Sum.inl x,
    Sum.inl y) ∈ M') := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := he
      by_cases hx : x ∈ (cycleVerts T)ᶜ <;> by_cases hy : y ∈ (cycleVerts T)ᶜ
      · obtain ⟨M', hM', he', hhit'⟩ := hHit' s(Sum.inl ⟨x, hx⟩, Sum.inl ⟨y, hy⟩) hxy 𝒞' h𝒞'
        obtain ⟨z, hz⟩ := (hM'.2 (Sum.inr ())).exists
        rcases z with w | ⟨⟩
        · obtain ⟨k, hk⟩ := (hM'.1 hz : w ∈ Set.range v')
          exact ⟨k, M', hM', hk ▸ Sym2.eq_swap ▸ hz, hhit',
            Or.inr (Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, he'⟩)⟩
        · exact ((contractThreeCut G (cycleVerts T)ᶜ v').loopless.irrefl (Sum.inr ())
            (hM'.1 hz)).elim
      · have he_cut : s(x, y) ∈ edgeCut G (cycleVerts T)ᶜ :=
          ⟨hxy, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hx, hy⟩)⟩
        rw [hcut_w] at he_cut; obtain ⟨k, hk⟩ := he_cut
        obtain ⟨M', hM', hk', hhit'⟩ := hHit' s(Sum.inl (v' k), Sum.inr ()) ⟨k, rfl⟩ 𝒞' h𝒞'
        exact ⟨k, M', hM', hk', hhit', Or.inl hk⟩
      · have he_cut : s(x, y) ∈ edgeCut G (cycleVerts T)ᶜ :=
          ⟨hxy, Sym2.crosses_mk_iff.mpr (Or.inr ⟨hy, hx⟩)⟩
        rw [hcut_w] at he_cut; obtain ⟨k, hk⟩ := he_cut
        obtain ⟨M', hM', hk', hhit'⟩ := hHit' s(Sum.inl (v' k), Sum.inr ()) ⟨k, rfl⟩ 𝒞' h𝒞'
        exact ⟨k, M', hM', hk', hhit', Or.inl hk⟩
      · obtain ⟨i, hi⟩ := hw''_surj ⟨x, hx⟩; obtain ⟨j, hj⟩ := hw''_surj ⟨y, hy⟩
        have hxi : x = (w'' i).1 :=
    (congrArg (fun z : {v : V // v ∈ (cycleVerts T)ᶜᶜ} ↦ z.1) hi).symm
        have hyj : y = (w'' j).1 :=
    (congrArg (fun z : {v : V // v ∈ (cycleVerts T)ᶜᶜ} ↦ z.1) hj).symm
        have hij : i ≠ j := fun h ↦ hxy.ne (by rw [hxi, hyj, h])
        have hex_3 : ∃ k : Fin 3, (i = k + 1 ∧ j = k + 2) ∨ (i = k + 2 ∧ j = k + 1) := by
          fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
        obtain ⟨k, hpair⟩ := hex_3
        obtain ⟨M', hM', hk', hhit'⟩ := hHit' s(Sum.inl (v' k), Sum.inr ()) ⟨k, rfl⟩ 𝒞' h𝒞'
        have he_eq : s(x, y) = s((w'' (k + 1)).1, (w'' (k + 2)).1) := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rw [hxi, hyj]; rw [hxi, hyj, Sym2.eq_swap]]
        exact ⟨k, M', hM', hk', hhit', Or.inr (Or.inl he_eq)⟩
  obtain ⟨k, M', hM', hk', hhit', heM'⟩ := hex_k
  let M'' := triangleOppPM w'' k
  have hM'' : IsPerfectMatchingSet (contractThreeCut G (cycleVerts T)ᶜᶜ w'') M'' :=
    isPerfectMatchingSet_triangleOppPM hw''_inj hw''_surj ht_adj k
  refine ⟨combineThreeCutPM (cycleVerts T)ᶜ v' w'' M' M'' k,
    isPerfectMatchingSet_combineThreeCutPM hadj hM' hM'' hk' (Or.inl rfl), ?_, fun C hC ↦ ?_⟩
  · rcases heM' with rfl | rfl | ⟨x, y, rfl, hxy⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨w'' (k + 1), w'' (k + 2), rfl, Or.inr rfl⟩)
    · exact Or.inr (Or.inl ⟨x, y, rfl, hxy⟩)
  · refine hit_left_or_crossing_of_M' hv'_inj hM' hk' hhit' (h𝒞'_lift C hC) (h𝒞'_split C hC)
      fun hdisj hnotS ↦ ?_
    obtain ⟨z₀, hz₀⟩ := cycle_some_vert C
    have hz₀S : z₀ ∉ (cycleVerts T)ᶜ := fun hz₀S ↦
      hnotS (cycle_verts_subset_of_disjoint_edgeCut hdisj hz₀ hz₀S)
    have hCT : (cycleVerts C) ⊆ (cycleVerts T) := fun z hz ↦ not_not.mp
      (cycle_verts_subset_of_disjoint_edgeCut
        (by rwa [edgeCut_compl] : Disjoint (C.edges : Set (Sym2 V)) (edgeCut G (cycleVerts T)ᶜᶜ))
        hz₀ hz₀S hz)
    have hC_sub_T : C.edges ⊆ T.edges := fun f hf ↦ by
      induction f using Sym2.inductionOn with
      | _ p q =>
        obtain ⟨i, hi⟩ := hv''_surj ⟨p, hCT ⟨s(p, q), hf, Sym2.mem_mk_left p q⟩⟩
        obtain ⟨j, hj⟩ := hv''_surj ⟨q, hCT ⟨s(p, q), hf, Sym2.mem_mk_right p q⟩⟩
        have hp : p = (v'' i).1 := (congrArg (fun z : {v : V // v ∈ cycleVerts T} ↦ z.1) hi).symm
        have hq : q = (v'' j).1 := (congrArg (fun z : {v : V // v ∈ cycleVerts T} ↦ z.1) hj).symm
        have hij : i ≠ j := fun h ↦ (C.edges_subset_edgeSet hf).ne (by rw [hp, hq, h])
        rw [hp, hq]; exact hT_all i j hij
    have hC_eq_T : C = T := SimpleCycle.ext (Finset.eq_of_subset_of_card_le hC_sub_T (by
      have h3 := C.three_le_length
      change T.edges.card ≤ C.edges.card; rw [← T.length_def, hT]; exact h3))
    have h12 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
    refine ⟨s((w'' (k + 1)).1, (w'' (k + 2)).1),
      Or.inr (Or.inr ⟨w'' (k + 1), w'' (k + 2), rfl, Or.inr rfl⟩), ?_⟩
    rw [hC_eq_T]; exact hT_all (k + 1) (k + 2) h12

end CircuitHittingLifting

end Papers.arxiv_2309_06944



