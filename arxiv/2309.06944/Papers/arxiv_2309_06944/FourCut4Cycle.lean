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

public import Papers.arxiv_2309_06944.FourCutGeneral

import Mathlib.Tactic.FinCases

/-!
# 4-Cycle Cyclic 4-Edge-Cut Setup and Circuit-Hitting Lifting

Formalization of the 4-cycle cyclic 4-edge-cut setup and circuit-hitting lifting across a 4-cycle
cut (all three edge-location cases: edge on the 4-cycle, edge in the 4-edge-cut, and edge in the
complement side) from Section 3 of arXiv:2309.06944.

## Main declarations
- `exists_fourCycle_cut_setup`
- `IsCubic.hasCircuitHitting_of_fourCycle`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (4-cycle case, lines 324–356): `exists_fourCycle_cut_setup`,
  `IsCubic.hasCircuitHitting_of_fourCycle`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. 4-Cycle Cyclic 4-Edge-Cut Setup -/

section FourCycleSetup

variable {V : Type*}

private lemma fin4_cov {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (k : Fin 4) :
    k = p ∨ k = q ∨ k = r ∨ k = s := by
  have huniv : ({p, q, r, s} : Finset (Fin 4)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hpq, hpr, hps, hqr, hqs, hrs])
  simpa using (huniv.symm ▸ Finset.mem_univ k : k ∈ ({p, q, r, s} : Finset (Fin 4)))

private lemma no_triangle_adj {G : SimpleGraph V} (htri : ∀ C : SimpleCycle G, C.length ≠ 3)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) : ¬ G.Adj x z := fun hxz ↦ by
  let cyc : G.Walk x x := Walk.cons hxy (Walk.cons hyz (Walk.cons hxz.symm Walk.nil))
  have hcyc : cyc.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, by simp [cyc], by simp [cyc, hxy.ne.symm, hyz.ne, hxz.ne.symm]⟩
    simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hxy.ne h'.1) (fun h' ↦ hxz.ne h'.1),
      fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hxz.ne h'.1) (fun h' ↦ hyz.ne h'.2)⟩,
      fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hyz.ne h'.1) (fun h' ↦ hxy.ne h'.1.symm)⟩
  exact htri (SimpleCycle.ofWalk cyc hcyc) (by simp [cyc])

/-- In a finite cyclically 4-edge-connected cubic graph on at least 8 vertices, any 4-cycle `C`
defines a cyclic 4-edge-cut `edgeCut G (cycleVerts C)ᶜ` of size 4 whose 4 boundary vertices
outside `C` are pairwise distinct and each joined to a distinct vertex of `C`. -/
theorem exists_fourCycle_cut_setup [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h4 : IsCyclicallyEdgeConnected G 4) (h8 : 8 ≤ Fintype.card V)
    {C : SimpleCycle G} (hC : C.length = 4) :
    ∃ (v'' : Fin 4 → {x : V // x ∈ cycleVerts C})
      (v' : Fin 4 → {x : V // x ∈ (cycleVerts C)ᶜ}),
      Function.Bijective v'' ∧ Function.Injective v' ∧
      (∀ i : Fin 4, G.Adj (v'' i).1 (v'' (i + 1)).1) ∧
      (C.edges : Set (Sym2 V)) =
        {s((v'' 0).1, (v'' 1).1), s((v'' 1).1, (v'' 2).1),
         s((v'' 2).1, (v'' 3).1), s((v'' 3).1, (v'' 0).1)} ∧
      (∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1) ∧
      edgeCut G (cycleVerts C)ᶜ = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)} ∧
      (edgeCut G (cycleVerts C)ᶜ).ncard = 4 ∧
      IsCyclicEdgeCut G (cycleVerts C)ᶜ := by
  classical
  have hno3 := hG.no_triangle_of_isCyclicallyEdgeConnected_four (by omega) h4
  obtain ⟨u₀, w, hw, rfl⟩ := C.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hC
  match w with
  | .cons (v := u₁) h01 (.cons (v := u₂) h12 (.cons (v := u₃) h23 (.cons h30 .nil))) =>
    let C₀ := SimpleCycle.ofWalk
      (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))) hw
    have hnd : [u₁, u₂, u₃, u₀].Nodup := hw.support_nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    have hC₀_edges : (C₀.edges : Set (Sym2 V)) = {s(u₀, u₁), s(u₁, u₂), s(u₂, u₃), s(u₃, u₀)} := by
      ext e; simp [C₀, SimpleCycle.mem_edges_ofWalk_iff]
    have hu_mem : ∀ z : V, z ∈ cycleVerts C₀ ↔ z = u₀ ∨ z = u₁ ∨ z = u₂ ∨ z = u₃ := fun z ↦ by
      simp only [mem_cycleVerts_iff, ← Finset.mem_coe, hC₀_edges, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨e, he, hze⟩ ↦ ?_, fun hz ↦ ?_⟩
      · rcases he with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hze with h | h <;> simp [h]
      · rcases hz with h | h | h | h <;> rw [h]
        · exact ⟨s(u₀, u₁), Or.inl rfl, Sym2.mem_mk_left _ _⟩
        · exact ⟨s(u₀, u₁), Or.inl rfl, Sym2.mem_mk_right _ _⟩
        · exact ⟨s(u₁, u₂), Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _⟩
        · exact ⟨s(u₂, u₃), Or.inr (Or.inr (Or.inl rfl)), Sym2.mem_mk_right _ _⟩
    let v'' : Fin 4 → {x : V // x ∈ cycleVerts C₀} := fun i ↦ match i with
      | ⟨0, _⟩ => ⟨u₀, (hu_mem u₀).mpr (Or.inl rfl)⟩
      | ⟨1, _⟩ => ⟨u₁, (hu_mem u₁).mpr (Or.inr (Or.inl rfl))⟩
      | ⟨2, _⟩ => ⟨u₂, (hu_mem u₂).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
      | ⟨3, _⟩ => ⟨u₃, (hu_mem u₃).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
    have hv''_inj : Function.Injective v'' := fun i j h ↦ by
      have hv := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;> simp [v''] at hv ⊢ <;> tauto
    have hv''_surj : Function.Surjective v'' := fun ⟨z, hz⟩ ↦ by
      rcases (hu_mem z).mp hz with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    have hv''_adj : ∀ i : Fin 4, G.Adj (v'' i).1 (v'' (i + 1)).1 := fun i ↦ by
      fin_cases i <;> assumption
    have hno_chord : ∀ i : Fin 4, ¬ G.Adj (v'' i).1 (v'' (i + 2)).1 := fun i ↦ by
      have h2 := hv''_adj (i + 1)
      rw [show i + 1 + 1 = i + 2 by fin_cases i <;> decide] at h2
      exact no_triangle_adj hno3 (hv''_adj i) h2
    have hnbr_in : ∀ i : Fin 4,
        G.neighborSet (v'' i).1 ∩ cycleVerts C₀ = {(v'' (i + 1)).1, (v'' (i + 3)).1} := fun i ↦ by
      ext z; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hiz, hzC⟩ ↦ ?_, ?_⟩
      · obtain ⟨j, hj⟩ := hv''_surj ⟨z, hzC⟩
        have hzj : z = (v'' j).1 := (congrArg Subtype.val hj).symm; subst hzj
        rcases (by fin_cases i <;> fin_cases j <;> decide :
            j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3) with rfl | rfl | rfl | rfl
        · exact (hiz.ne rfl).elim
        · exact Or.inl rfl
        · exact (hno_chord i hiz).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hv''_adj i, (v'' (i + 1)).2⟩
        · have h31 : (v'' (i + 3 + 1)).1 = (v'' i).1 :=
            congrArg (fun k ↦ (v'' k).1) (by fin_cases i <;> decide)
          exact ⟨h31 ▸ (hv''_adj (i + 3)).symm, (v'' (i + 3)).2⟩
    have hex_v' : ∀ i : Fin 4, ∃! w : V, G.Adj (v'' i).1 w ∧ w ∈ (cycleVerts C₀)ᶜ := fun i ↦ by
      have hne13 : (v'' (i + 1)).1 ≠ (v'' (i + 3)).1 := fun h ↦ by
        have := hv''_inj (Subtype.ext h); revert this; fin_cases i <;> decide
      have hdisj : Disjoint (G.neighborSet (v'' i).1 ∩ cycleVerts C₀)
          (G.neighborSet (v'' i).1 ∩ (cycleVerts C₀)ᶜ) :=
        Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
      have hunion : (G.neighborSet (v'' i).1 ∩ cycleVerts C₀) ∪
          (G.neighborSet (v'' i).1 ∩ (cycleVerts C₀)ᶜ) = G.neighborSet (v'' i).1 := by
        ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      have hsum : (G.neighborSet (v'' i).1 ∩ cycleVerts C₀).ncard +
          (G.neighborSet (v'' i).1 ∩ (cycleVerts C₀)ᶜ).ncard = 3 := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion,
          hG.ncard_neighborSet]
      have h2 : (G.neighborSet (v'' i).1 ∩ cycleVerts C₀).ncard = 2 := by
        rw [hnbr_in i, Set.ncard_pair hne13]
      obtain ⟨w₀, hw₀⟩ := Set.ncard_eq_one.mp (by omega :
        (G.neighborSet (v'' i).1 ∩ (cycleVerts C₀)ᶜ).ncard = 1)
      have hw₀_mem : w₀ ∈ G.neighborSet (v'' i).1 ∩ (cycleVerts C₀)ᶜ := by rw [hw₀]; exact rfl
      exact ⟨w₀, hw₀_mem, fun w hw ↦ Set.mem_singleton_iff.mp (hw₀ ▸ hw)⟩
    choose v'_val hv'_adj hv'_uniq using hex_v'
    let v' : Fin 4 → {x : V // x ∈ (cycleVerts C₀)ᶜ} := fun i ↦ ⟨v'_val i, (hv'_adj i).2⟩
    have hcut_eq : edgeCut G (cycleVerts C₀)ᶜ = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)} := by
      ext e
      refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ ⟨(hv'_adj i).1.symm,
        Sym2.crosses_mk_iff.mpr (Or.inl ⟨(v' i).2, not_not.mpr (v'' i).2⟩)⟩⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [mem_edgeCut_iff, mem_edgeSet, Sym2.crosses_mk_iff, Set.mem_compl_iff,
          not_not] at h
        rcases h with ⟨hxy, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
        · obtain ⟨i, hi⟩ := hv''_surj ⟨y, hy⟩
          have hyi : y = (v'' i).1 := (congrArg Subtype.val hi).symm
          exact ⟨i, by rw [hv'_uniq i x ⟨hyi ▸ hxy.symm, hx⟩, hyi]⟩
        · obtain ⟨i, hi⟩ := hv''_surj ⟨x, hx⟩
          have hxi : x = (v'' i).1 := (congrArg Subtype.val hi).symm
          exact ⟨i, by rw [hv'_uniq i y ⟨hxi ▸ hxy, hy⟩, hxi, Sym2.eq_swap]⟩
    have hcut_card : (edgeCut G (cycleVerts C₀)ᶜ).ncard = 4 := by
      have hrange : edgeCut G (cycleVerts C₀)ᶜ =
          Set.range (fun i : Fin 4 ↦ s((v' i).1, (v'' i).1)) := by
        rw [hcut_eq]; ext e; simp [eq_comm]
      have hinj : Function.Injective (fun i : Fin 4 ↦ s((v' i).1, (v'' i).1)) := fun i j h ↦
        (Sym2.eq_iff.mp h).elim (fun h1 ↦ hv''_inj (Subtype.ext h1.2))
          (fun h1 ↦ ((v' i).2 (h1.1 ▸ (v'' j).2)).elim)
      rw [hrange, Set.ncard_range_of_injective hinj]; exact Nat.card_fin 4
    have hcyc : IsCyclicEdgeCut G (cycleVerts C₀)ᶜ := by
      refine ⟨fun hacyc ↦ ?_, fun hacyc ↦ ?_⟩
      · let Sc : Set V := (cycleVerts C₀)ᶜ
        have hCcard : (cycleVerts C₀).ncard = 4 := by rw [card_verts_eq_length]; simp [C₀]
        have hScard : 4 ≤ Sc.ncard := by
          have := ncard_add_ncard_compl (cycleVerts C₀); dsimp [Sc]; omega
        have hcut_Sc : (edgeCut G Sc).ncard = 4 := hcut_card
        have : Nonempty Sc := (Set.nonempty_of_ncard_ne_zero (by omega)).to_subtype
        have hle : (G.induce Sc).edgeSet.ncard + 1 ≤ Nat.card Sc :=
          hacyc.ncard_edgeSet_add_one_le_card
        rw [Nat.card_coe_set_eq] at hle
        have := hG.sum_degree_induce_add_edgeCut Sc; omega
      · rw [compl_compl] at hacyc
        let w₀ : G.Walk u₀ u₀ :=
          Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))
        exact hacyc (w₀.induce _ fun z hz ↦ (hu_mem z).mpr (by
            simp only [w₀, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp))
          (Walk.IsCycle.of_map (f := (Embedding.induce _).toHom) (by simpa using hw))
    have hv'_inj : Function.Injective v' := by
      obtain ⟨w', w'', hw'_inj, _, hw_cut, _⟩ :=
        hG.exists_four_cut_edges_of_isCyclicEdgeCut h4 hcyc hcut_card
      have hmatch : ∀ i : Fin 4, ∃ k : Fin 4, v' i = w' k ∧ (v'' i).1 = (w'' k).1 := fun i ↦ by
        have he : s((v' i).1, (v'' i).1) ∈ edgeCut G (cycleVerts C₀)ᶜ := by
          rw [hcut_eq]; exact ⟨i, rfl⟩
        rw [hw_cut] at he; obtain ⟨k, hk⟩ := he
        exact (Sym2.eq_iff.mp hk).elim (fun h ↦ ⟨k, Subtype.ext h.1, h.2⟩)
          (fun h ↦ absurd (h.1 ▸ (v' i).2) (w'' k).2)
      intro i j hij
      obtain ⟨k₁, h1a, h1b⟩ := hmatch i; obtain ⟨k₂, h2a, h2b⟩ := hmatch j
      exact hv''_inj (Subtype.ext
        (h1b.trans ((hw'_inj (h1a.symm.trans (hij.trans h2a))) ▸ h2b.symm)))
    exact ⟨v'', v', ⟨hv''_inj, hv''_surj⟩, hv'_inj, hv''_adj, hC₀_edges,
      fun i ↦ (hv'_adj i).1.symm, hcut_eq, hcut_card, hcyc⟩
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at hC

end FourCycleSetup

/-! ### 2. 4-Cycle Matching Extensions and Circuit-Hitting Lifting -/

section FourCycleLifting

variable {V : Type*}

private lemma inl_partner_eq_of_mem {G : SimpleGraph V} {S : Set V} {a b c d : {x : V // x ∈ S}}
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

private def extendPMTwo {S : Set V} (M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool)))
    (a₁ a₂ b₁ b₂ : V) : Set (Sym2 V) :=
  {e | (∃ x y : {z : V // z ∈ S}, e = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M') ∨
    e = s(a₁, a₂) ∨ e = s(b₁, b₂)}

private lemma isPerfectMatchingSet_extendPMTwo {G : SimpleGraph V} {C : SimpleCycle G}
    {v'' : Fin 4 → {x : V // x ∈ cycleVerts C}} (hv''_bij : Function.Bijective v'')
    {a b c d : {x : V // x ∈ (cycleVerts C)ᶜ}}
    {M' : Set (Sym2 ({x : V // x ∈ (cycleVerts C)ᶜ} ⊕ Bool))}
    (hM' : IsPerfectMatchingSet (fourCutGlue G (cycleVerts C)ᶜ a b c d) M')
    (hft : s(Sum.inr false, Sum.inr true) ∈ M')
    {i₁ i₂ j₁ j₂ : Fin 4} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ j₁) (h14 : i₁ ≠ j₂)
    (h23 : i₂ ≠ j₁) (h24 : i₂ ≠ j₂) (h34 : j₁ ≠ j₂)
    (ha : G.Adj (v'' i₁).1 (v'' i₂).1) (hb : G.Adj (v'' j₁).1 (v'' j₂).1) :
    IsPerfectMatchingSet G (extendPMTwo M' (v'' i₁).1 (v'' i₂).1 (v'' j₁).1 (v'' j₂).1) := by
  let S := (cycleVerts C)ᶜ
  refine ⟨fun e he ↦ by
      rcases he with ⟨_, _, rfl, h⟩ | rfl | rfl <;> [exact hM'.1 h; exact ha; exact hb],
    fun z ↦ ?_⟩
  by_cases hzS : z ∈ S
  · obtain ⟨p, hp, _⟩ := hM'.2 (Sum.inl ⟨z, hzS⟩)
    rcases p with y₀ | q
    · refine ⟨y₀.1, Or.inl ⟨⟨z, hzS⟩, y₀, rfl, hp⟩, fun w hw ↦ hw.elim
        (inl_partner_eq_of_mem hM' hp) (fun hc ↦ False.elim (hzS (by
          rcases hc with h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            exact h1 ▸ (v'' _).2)))⟩
    · cases q <;> [cases hM'.eq_of_mem_left (Sym2.eq_swap ▸ hp) hft;
        cases hM'.eq_of_mem_left (Sym2.eq_swap ▸ hp) (Sym2.eq_swap ▸ hft)]
  · obtain ⟨i, hi⟩ := hv''_bij.2 ⟨z, not_not.mp hzS⟩
    have hzi : z = (v'' i).1 := (congrArg Subtype.val hi).symm; subst hzi
    have hni : ∀ w, ¬ ∃ x y : {v : V // v ∈ S}, s((v'' i).1, w) = s(x.1, y.1) ∧
        s(Sum.inl x, Sum.inl y) ∈ M' := fun w ⟨x, y, heq, _⟩ ↦
      (Sym2.eq_iff.mp heq).elim (fun h ↦ x.2 (h.1 ▸ (v'' i).2)) (fun h ↦ y.2 (h.1 ▸ (v'' i).2))
    have huniq : ∀ (p₁ p₂ q₁ q₂ : Fin 4), p₁ ≠ p₂ → p₁ ≠ q₁ → p₁ ≠ q₂ →
        (∀ w, s((v'' i).1, w) ∈ extendPMTwo M' (v'' i₁).1 (v'' i₂).1 (v'' j₁).1 (v'' j₂).1 ↔
          s((v'' p₁).1, w) = s((v'' p₁).1, (v'' p₂).1) ∨
          s((v'' p₁).1, w) = s((v'' q₁).1, (v'' q₂).1)) →
        ∃! w : V, s((v'' i).1, w) ∈ extendPMTwo M' (v'' i₁).1 (v'' i₂).1 (v'' j₁).1 (v'' j₂).1 := by
      intro p₁ p₂ q₁ q₂ hp hpq1 hpq2 hiff'; simp only [hiff']
      refine ⟨(v'' p₂).1, Or.inl rfl, fun w hw ↦ hw.elim
        (fun h ↦ (Sym2.eq_iff.mp h).elim And.right
          fun h1 ↦ (hp (hv''_bij.1 (Subtype.ext h1.1))).elim)
        (fun h ↦ (Sym2.eq_iff.mp h).elim (fun h1 ↦ (hpq1 (hv''_bij.1 (Subtype.ext h1.1))).elim)
          (fun h1 ↦ (hpq2 (hv''_bij.1 (Subtype.ext h1.1))).elim))⟩
    have hiff : ∀ w, s((v'' i).1, w) ∈ extendPMTwo M' (v'' i₁).1 (v'' i₂).1 (v'' j₁).1 (v'' j₂).1 ↔
        s((v'' i).1, w) = s((v'' i₁).1, (v'' i₂).1) ∨
        s((v'' i).1, w) = s((v'' j₁).1, (v'' j₂).1) :=
      fun w ↦ ⟨fun h ↦ h.resolve_left (hni w), Or.inr⟩
    rcases fin4_cov h12 h13 h14 h23 h24 h34 i with h | h | h | h
    · exact huniq i₁ i₂ j₁ j₂ h12 h13 h14 fun w ↦ by rw [hiff w, h]
    · exact huniq i₂ i₁ j₁ j₂ h12.symm h23 h24 fun w ↦ by
        rw [hiff w, h, show s((v'' i₁).1, (v'' i₂).1) = s((v'' i₂).1, (v'' i₁).1) from Sym2.eq_swap]
    · exact huniq j₁ j₂ i₁ i₂ h34 h13.symm h23.symm fun w ↦ by rw [hiff w, h, or_comm]
    · exact huniq j₂ j₁ i₁ i₂ h34.symm h14.symm h24.symm fun w ↦ by
        rw [hiff w, h, or_comm,
          show s((v'' j₁).1, (v'' j₂).1) = s((v'' j₂).1, (v'' j₁).1) from Sym2.eq_swap]

private def extendPMFourCycleCut {G : SimpleGraph V} {C : SimpleCycle G}
    (v' : Fin 4 → {x : V // x ∈ (cycleVerts C)ᶜ}) (v'' : Fin 4 → {x : V // x ∈ cycleVerts C})
    (M' : Set (Sym2 ({x : V // x ∈ (cycleVerts C)ᶜ} ⊕ Bool))) (p q r s : Fin 4) : Set (Sym2 V) :=
  {e | (∃ x y : {z : V // z ∈ (cycleVerts C)ᶜ}, e = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M') ∨
    e = s((v' p).1, (v'' p).1) ∨ e = s((v' q).1, (v'' q).1) ∨ e = s((v'' r).1, (v'' s).1)}

private lemma isPerfectMatchingSet_extendPMFourCycleCut {G : SimpleGraph V} {C : SimpleCycle G}
    {v' : Fin 4 → {x : V // x ∈ (cycleVerts C)ᶜ}} {v'' : Fin 4 → {x : V // x ∈ cycleVerts C}}
    (hv''_bij : Function.Bijective v'') (hv'_inj : Function.Injective v')
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    {a b c d : {x : V // x ∈ (cycleVerts C)ᶜ}}
    {M' : Set (Sym2 ({x : V // x ∈ (cycleVerts C)ᶜ} ⊕ Bool))}
    (hM' : IsPerfectMatchingSet (fourCutGlue G (cycleVerts C)ᶜ a b c d) M')
    {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hadj_rs : G.Adj (v'' r).1 (v'' s).1)
    (hp' : s(Sum.inl (v' p), Sum.inr false) ∈ M') (hq' : s(Sum.inl (v' q), Sum.inr true) ∈ M') :
    IsPerfectMatchingSet G (extendPMFourCycleCut v' v'' M' p q r s) := by
  let S := (cycleVerts C)ᶜ
  have hno_inl : ∀ {u : {x : V // x ∈ S}} {b₀ : Bool}, s(Sum.inl u, Sum.inr b₀) ∈ M' →
      ∀ w, ¬ ∃ x y : {v : V // v ∈ S}, s(u.1, w) = s(x.1, y.1) ∧ s(Sum.inl x, Sum.inl y) ∈ M' := by
    intro u _ hu w ⟨x, y, heq, hMxy⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · cases hM'.eq_of_mem_left hu ((Subtype.ext h1 : u = x) ▸ hMxy)
    · cases hM'.eq_of_mem_left hu ((Subtype.ext h1 : u = y) ▸ (Sym2.eq_swap ▸ hMxy))
  have h3_ext : ∀ {z₀ : V} (x y a₁ b₁ a₂ b₂ : V),
      (∀ w, s(z₀, w) ∈ extendPMFourCycleCut v' v'' M' p q r s ↔
        s(x, w) = s(x, y) ∨ s(x, w) = s(a₁, b₁) ∨ s(x, w) = s(a₂, b₂)) →
      x ≠ y → x ≠ a₁ → x ≠ b₁ → x ≠ a₂ → x ≠ b₂ →
      ∃! w : V, s(z₀, w) ∈ extendPMFourCycleCut v' v'' M' p q r s := by
    intro z₀ x y a₁ b₁ a₂ b₂ hiff hxy ha1 hb1 ha2 hb2
    simp only [hiff]; refine ⟨y, Or.inl rfl, fun w hw ↦ ?_⟩
    rcases hw with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact (hxy h1).elim
    · exact (ha1 h1).elim
    · exact (hb1 h1).elim
    · exact (ha2 h1).elim
    · exact (hb2 h1).elim
  have hneq'' : ∀ {j k : Fin 4}, j ≠ k → (v'' j).1 ≠ (v'' k).1 := fun hjk h ↦
    hjk (hv''_bij.1 (Subtype.ext h))
  have hneq' : ∀ {j k : Fin 4}, j ≠ k → (v' j).1 ≠ (v' k).1 := fun hjk h ↦
    hjk (hv'_inj (Subtype.ext h))
  have hvc : ∀ j k : Fin 4, (v'' j).1 ≠ (v' k).1 := fun j k h ↦ (v' k).2 (h ▸ (v'' j).2)
  refine ⟨?_, fun z ↦ ?_⟩
  · rintro e (⟨_, _, rfl, h⟩ | rfl | rfl | rfl)
    · exact hM'.1 h
    · exact hadj p
    · exact hadj q
    · exact hadj_rs
  · by_cases hzS : z ∈ S
    · let z' : {x : V // x ∈ S} := ⟨z, hzS⟩
      by_cases hzp : z' = v' p
      · have hzeq : z = (v' p).1 := congrArg Subtype.val hzp; subst hzeq
        exact h3_ext (v' p).1 (v'' p).1 (v' q).1 (v'' q).1 (v'' r).1 (v'' s).1
          (fun w ↦ ⟨fun h ↦ h.resolve_left (hno_inl hp' w), Or.inr⟩)
          (hvc p p).symm (hneq' hpq) (hvc q p).symm (hvc r p).symm (hvc s p).symm
      · by_cases hzq : z' = v' q
        · have hzeq : z = (v' q).1 := congrArg Subtype.val hzq; subst hzeq
          refine h3_ext (v' q).1 (v'' q).1 (v' p).1 (v'' p).1 (v'' r).1 (v'' s).1 (fun w ↦ ?_)
            (hvc q q).symm (hneq' hpq.symm) (hvc p q).symm (hvc r q).symm (hvc s q).symm
          exact ⟨fun hw ↦ by
              rcases hw with h' | h' | h' | h' <;>
                [exact (hno_inl hq' w h').elim; exact Or.inr (Or.inl h'); exact Or.inl h';
                  exact Or.inr (Or.inr h')],
            fun hw ↦ by
              rcases hw with h' | h' | h' <;>
                [exact Or.inr (Or.inr (Or.inl h')); exact Or.inr (Or.inl h');
                  exact Or.inr (Or.inr (Or.inr h'))]⟩
        · obtain ⟨t, ht, _⟩ := hM'.2 (Sum.inl z')
          rcases t with y₀ | b₀
          · refine ⟨y₀.1, Or.inl ⟨z', y₀, rfl, ht⟩, fun w hw ↦ ?_⟩
            rcases hw with hinl | h | h | h
            · exact inl_partner_eq_of_mem hM' ht hinl
            · exfalso; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hzp (Subtype.ext h1)
              · exact hzS (h1 ▸ (v'' p).2)
            · exfalso; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hzq (Subtype.ext h1)
              · exact hzS (h1 ▸ (v'' q).2)
            · exfalso; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hzS (h1 ▸ (v'' _).2)
          · cases b₀
            · exact (hzp (Sum.inl.inj (hM'.eq_of_mem_left
                (Sym2.eq_swap ▸ ht) (Sym2.eq_swap ▸ hp')))).elim
            · exact (hzq (Sum.inl.inj (hM'.eq_of_mem_left
                (Sym2.eq_swap ▸ ht) (Sym2.eq_swap ▸ hq')))).elim
    · obtain ⟨i, hi⟩ := hv''_bij.2 ⟨z, not_not.mp hzS⟩
      have hzi : z = (v'' i).1 := (congrArg Subtype.val hi).symm; subst hzi
      have hni : ∀ w, ¬ ∃ x y : {v : V // v ∈ S}, s((v'' i).1, w) = s(x.1, y.1) ∧
          s(Sum.inl x, Sum.inl y) ∈ M' := fun w ⟨x, y, heq, _⟩ ↦
        (Sym2.eq_iff.mp heq).elim (fun h ↦ x.2 (h.1 ▸ (v'' i).2)) (fun h ↦ y.2 (h.1 ▸ (v'' i).2))
      have hiff : ∀ w, s((v'' i).1, w) ∈ extendPMFourCycleCut v' v'' M' p q r s ↔
          s((v'' i).1, w) = s((v'' p).1, (v' p).1) ∨ s((v'' i).1, w) = s((v'' q).1, (v' q).1) ∨
          s((v'' i).1, w) = s((v'' r).1, (v'' s).1) := fun w ↦ by
        rw [show s((v'' p).1, (v' p).1) = s((v' p).1, (v'' p).1) from Sym2.eq_swap,
          show s((v'' q).1, (v' q).1) = s((v' q).1, (v'' q).1) from Sym2.eq_swap]
        exact ⟨fun h ↦ h.resolve_left (hni w), Or.inr⟩
      rcases fin4_cov hpq hpr hps hqr hqs hrs i with h | h | h | h
      · exact h3_ext (v'' p).1 (v' p).1 (v'' q).1 (v' q).1 (v'' r).1 (v'' s).1
          (fun w ↦ by rw [hiff w, h]) (hvc p p) (hneq'' hpq) (hvc p q) (hneq'' hpr) (hneq'' hps)
      · exact h3_ext (v'' q).1 (v' q).1 (v'' p).1 (v' p).1 (v'' r).1 (v'' s).1
          (fun w ↦ by rw [hiff w, h]; tauto)
          (hvc q q) (hneq'' hpq.symm) (hvc q p) (hneq'' hqr) (hneq'' hqs)
      · exact h3_ext (v'' r).1 (v'' s).1 (v'' p).1 (v' p).1 (v'' q).1 (v' q).1
          (fun w ↦ by rw [hiff w, h]; tauto)
          (hneq'' hrs) (hneq'' hpr.symm) (hvc r p) (hneq'' hqr.symm) (hvc r q)
      · exact h3_ext (v'' s).1 (v'' r).1 (v'' p).1 (v' p).1 (v'' q).1 (v' q).1
          (fun w ↦ by
            rw [hiff w, h, show s((v'' r).1, (v'' s).1) = s((v'' s).1, (v'' r).1) from Sym2.eq_swap]
            tauto)
          (hneq'' hrs.symm) (hneq'' hps.symm) (hvc s p) (hneq'' hqs.symm) (hvc s q)

private lemma fourCycle_no_chords [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h4 : IsCyclicallyEdgeConnected G 4) (h8 : 8 ≤ Fintype.card V)
    {C : SimpleCycle G} {v'' : Fin 4 → {x : V // x ∈ cycleVerts C}}
    (hC_adj : ∀ i : Fin 4, G.Adj (v'' i).1 (v'' (i + 1)).1) (i : Fin 4) :
    ¬ G.Adj (v'' i).1 (v'' (i + 2)).1 := by
  have hno3 := hG.no_triangle_of_isCyclicallyEdgeConnected_four (by omega) h4
  have h2 := hC_adj (i + 1)
  rw [show i + 1 + 1 = i + 2 by fin_cases i <;> decide] at h2
  exact no_triangle_adj hno3 (hC_adj i) h2

private lemma eq_fourCycle_of_verts_subset [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h4 : IsCyclicallyEdgeConnected G 4) (h8 : 8 ≤ Fintype.card V)
    {C : SimpleCycle G} (hC : C.length = 4)
    {v'' : Fin 4 → {x : V // x ∈ cycleVerts C}} (hv''_bij : Function.Bijective v'')
    (hC_adj : ∀ i : Fin 4, G.Adj (v'' i).1 (v'' (i + 1)).1)
    (hC_edges : (C.edges : Set (Sym2 V)) =
      {s((v'' 0).1, (v'' 1).1), s((v'' 1).1, (v'' 2).1),
       s((v'' 2).1, (v'' 3).1), s((v'' 3).1, (v'' 0).1)})
    {D : SimpleCycle G} (hDC : cycleVerts D ⊆ cycleVerts C) : D = C := by
  have hno3 := hG.no_triangle_of_isCyclicallyEdgeConnected_four (by omega) h4
  have hD4 : 4 ≤ D.length := by have := D.three_le_length; have := hno3 D; omega
  have hsub : D.edges ⊆ C.edges := fun e he ↦ by
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨i, hi⟩ := hv''_bij.2 ⟨x, hDC ⟨s(x, y), he, Sym2.mem_mk_left x y⟩⟩
      obtain ⟨j, hj⟩ := hv''_bij.2 ⟨y, hDC ⟨s(x, y), he, Sym2.mem_mk_right x y⟩⟩
      have hxi : x = (v'' i).1 := (congrArg Subtype.val hi).symm
      have hyj : y = (v'' j).1 := (congrArg Subtype.val hj).symm
      have hxy : G.Adj (v'' i).1 (v'' j).1 := hxi ▸ hyj ▸ D.edges_subset_edgeSet he
      have hmem : s((v'' i).1, (v'' j).1) ∈ (C.edges : Set (Sym2 V)) := by
        rw [hC_edges]
        rcases (by fin_cases i <;> fin_cases j <;> decide :
            j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3) with rfl | rfl | rfl | rfl
        · exact (hxy.ne rfl).elim
        · fin_cases i <;> simp
        · exact (fourCycle_no_chords hG h4 h8 hC_adj i hxy).elim
        · fin_cases i <;> simp [Sym2.eq_swap]
      rwa [hxi, hyj]
  exact SimpleCycle.ext (Finset.eq_of_subset_of_card_le hsub
    (by rw [← C.length_def, hC]; exact hD4))

private lemma fourCycle_adj_neighbor_of_crossing [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h4 : IsCyclicallyEdgeConnected G 4) (h8 : 8 ≤ Fintype.card V)
    {C : SimpleCycle G} {v'' : Fin 4 → {x : V // x ∈ cycleVerts C}}
    {v' : Fin 4 → {x : V // x ∈ (cycleVerts C)ᶜ}} (hv''_bij : Function.Bijective v'')
    (hC_adj : ∀ i : Fin 4, G.Adj (v'' i).1 (v'' (i + 1)).1)
    (hcut : edgeCut G (cycleVerts C)ᶜ = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    {D : SimpleCycle G} {i : Fin 4} (hfi : s((v' i).1, (v'' i).1) ∈ D.edges) :
    s((v'' i).1, (v'' (i + 1)).1) ∈ D.edges ∨ s((v'' i).1, (v'' (i + 3)).1) ∈ D.edges := by
  classical
  have hcard2 := D.card_edges_incident_of_mem ⟨s((v' i).1, (v'' i).1), hfi, Sym2.mem_mk_right _ _⟩
  obtain ⟨e, he_in, he_ne⟩ := Finset.exists_mem_ne (by omega :
    1 < (D.edges.filter (fun e ↦ (v'' i).1 ∈ e)).card) s((v' i).1, (v'' i).1)
  obtain ⟨heD, hve⟩ := Finset.mem_filter.mp he_in
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  have hw_adj : G.Adj (v'' i).1 w := D.edges_subset_edgeSet heD
  by_cases hwC : w ∈ cycleVerts C
  · obtain ⟨j, hj⟩ := hv''_bij.2 ⟨w, hwC⟩
    have hwj : w = (v'' j).1 := (congrArg Subtype.val hj).symm; subst hwj
    rcases (by fin_cases i <;> fin_cases j <;> decide :
        j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3) with rfl | rfl | rfl | rfl
    · exact (hw_adj.ne rfl).elim
    · exact Or.inl heD
    · exact (fourCycle_no_chords hG h4 h8 hC_adj i hw_adj).elim
    · exact Or.inr heD
  · exfalso
    have hcr : s((v'' i).1, w) ∈ edgeCut G (cycleVerts C)ᶜ :=
      ⟨hw_adj, Sym2.crosses_mk_iff.mpr (Or.inr ⟨hwC, not_not.mpr (v'' i).2⟩)⟩
    rw [hcut] at hcr; obtain ⟨k, hk⟩ := hcr
    rcases Sym2.eq_iff.mp hk with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact (v' k).2 (h1 ▸ (v'' i).2)
    · have hik : i = k := hv''_bij.1 (Subtype.ext h1)
      subst hik; exact he_ne (by rw [h2, Sym2.eq_swap])

private lemma fourCycle_extend_of_not_ft {G : SimpleGraph V} {C : SimpleCycle G}
    {v'' : Fin 4 → {x : V // x ∈ cycleVerts C}} {v' : Fin 4 → {x : V // x ∈ (cycleVerts C)ᶜ}}
    (hv''_bij : Function.Bijective v'') (hv'_inj : Function.Injective v')
    (hC_adj : ∀ i : Fin 4, G.Adj (v'' i).1 (v'' (i + 1)).1)
    (hC_edges : (C.edges : Set (Sym2 V)) =
      {s((v'' 0).1, (v'' 1).1), s((v'' 1).1, (v'' 2).1),
       s((v'' 2).1, (v'' 3).1), s((v'' 3).1, (v'' 0).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    {M' : Set (Sym2 ({x : V // x ∈ (cycleVerts C)ᶜ} ⊕ Bool))}
    (hM' : IsPerfectMatchingSet (fourCutGlue G (cycleVerts C)ᶜ (v' 0) (v' 2) (v' 1) (v' 3)) M')
    (hnft : s(Sum.inr false, Sum.inr true) ∉ M') :
    ∃ p q r s : Fin 4,
      ((p = 0 ∧ q = 1 ∧ r = 2 ∧ s = 3) ∨ (p = 0 ∧ q = 3 ∧ r = 1 ∧ s = 2) ∨
       (p = 2 ∧ q = 1 ∧ r = 3 ∧ s = 0) ∨ (p = 2 ∧ q = 3 ∧ r = 0 ∧ s = 1)) ∧
      IsPerfectMatchingSet G (extendPMFourCycleCut v' v'' M' p q r s) ∧
      s((v'' r).1, (v'' s).1) ∈ C.edges ∧
      s(Sum.inl (v' p), Sum.inr false) ∈ M' ∧ s(Sum.inl (v' q), Sum.inr true) ∈ M' := by
  let S := (cycleVerts C)ᶜ
  obtain ⟨zf, hzf⟩ := (hM'.2 (Sum.inr false)).exists
  obtain ⟨zt, hzt⟩ := (hM'.2 (Sum.inr true)).exists
  have hpf : s(Sum.inl (v' 0), Sum.inr false) ∈ M' ∨ s(Sum.inl (v' 2), Sum.inr false) ∈ M' := by
    rcases zf with u | b
    · rcases (fourCutGlue_adj_false_inl G S (v' 0) (v' 2) (v' 1) (v' 3) u).mp (hM'.1 hzf) with
        rfl | rfl
      · exact Or.inl (Sym2.eq_swap ▸ hzf)
      · exact Or.inr (Sym2.eq_swap ▸ hzf)
    · cases b
      · exfalso; have h := hM'.1 hzf; simp at h
      · exact (hnft hzf).elim
  have hqt : s(Sum.inl (v' 1), Sum.inr true) ∈ M' ∨ s(Sum.inl (v' 3), Sum.inr true) ∈ M' := by
    rcases zt with u | b
    · rcases (fourCutGlue_adj_true_inl G S (v' 0) (v' 2) (v' 1) (v' 3) u).mp (hM'.1 hzt) with
        rfl | rfl
      · exact Or.inl (Sym2.eq_swap ▸ hzt)
      · exact Or.inr (Sym2.eq_swap ▸ hzt)
    · cases b
      · exact (hnft (Sym2.eq_swap ▸ hzt)).elim
      · exfalso; have h := hM'.1 hzt; simp at h
  rcases hpf with h0f | h2f <;> rcases hqt with h1t | h3t
  · exact ⟨0, 1, 2, 3, Or.inl ⟨rfl, rfl, rfl, rfl⟩,
      isPerfectMatchingSet_extendPMFourCycleCut hv''_bij hv'_inj hadj hM' (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (hC_adj 2) h0f h1t,
      by change _ ∈ (C.edges : Set (Sym2 V)); rw [hC_edges]; simp, h0f, h1t⟩
  · exact ⟨0, 3, 1, 2, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩),
      isPerfectMatchingSet_extendPMFourCycleCut hv''_bij hv'_inj hadj hM' (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (hC_adj 1) h0f h3t,
      by change _ ∈ (C.edges : Set (Sym2 V)); rw [hC_edges]; simp, h0f, h3t⟩
  · exact ⟨2, 1, 3, 0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)),
      isPerfectMatchingSet_extendPMFourCycleCut hv''_bij hv'_inj hadj hM' (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (hC_adj 3) h2f h1t,
      by change _ ∈ (C.edges : Set (Sym2 V)); rw [hC_edges]; simp, h2f, h1t⟩
  · exact ⟨2, 3, 0, 1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)),
      isPerfectMatchingSet_extendPMFourCycleCut hv''_bij hv'_inj hadj hM' (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (hC_adj 0) h2f h3t,
      by change _ ∈ (C.edges : Set (Sym2 V)); rw [hC_edges]; simp, h2f, h3t⟩

private lemma fourCycle_hit_disj [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h4 : IsCyclicallyEdgeConnected G 4) (h8 : 8 ≤ Fintype.card V)
    {C : SimpleCycle G} (hC : C.length = 4)
    {v'' : Fin 4 → {x : V // x ∈ cycleVerts C}} (hv''_bij : Function.Bijective v'')
    (hC_adj : ∀ i : Fin 4, G.Adj (v'' i).1 (v'' (i + 1)).1)
    (hC_edges : (C.edges : Set (Sym2 V)) =
      {s((v'' 0).1, (v'' 1).1), s((v'' 1).1, (v'' 2).1),
       s((v'' 2).1, (v'' 3).1), s((v'' 3).1, (v'' 0).1)})
    {a b c d : {x : V // x ∈ (cycleVerts C)ᶜ}}
    {𝒞 : Set (SimpleCycle G)} {𝒞'_in : Set (SimpleCycle (fourCutGlue G (cycleVerts C)ᶜ a b c d))}
    (h𝒞'_lift : ∀ D ∈ 𝒞, cycleVerts D ⊆ (cycleVerts C)ᶜ →
      ∃ D' ∈ 𝒞'_in, ∀ e ∈ D'.edges, ∃ x y : {z : V // z ∈ (cycleVerts C)ᶜ},
        e = s(Sum.inl x, Sum.inl y) ∧ s(x.1, y.1) ∈ D.edges)
    {M' : Set (Sym2 ({x : V // x ∈ (cycleVerts C)ᶜ} ⊕ Bool))} {M : Set (Sym2 V)}
    (hhit_in : ∀ C' ∈ 𝒞'_in, ∃ g ∈ M', g ∈ C'.edges)
    (hSM : ∀ x y : {z : V // z ∈ (cycleVerts C)ᶜ}, s(Sum.inl x, Sum.inl y) ∈ M' → s(x.1, y.1) ∈ M)
    (hCM : ∃ f ∈ M, f ∈ C.edges) {D : SimpleCycle G} (hD : D ∈ 𝒞)
    (hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G (cycleVerts C)ᶜ)) :
    ∃ f ∈ M, f ∈ D.edges :=
  (cycle_verts_subset_or_compl_of_disjoint_edgeCut hdisj).elim
    (fun hDS ↦ let ⟨D', hD', hDe⟩ := h𝒞'_lift D hD hDS
      let ⟨g, hgM', hgD'⟩ := hhit_in D' hD'
      let ⟨x, y, hxy_eq, hxy⟩ := hDe g hgD'; ⟨s(x.1, y.1), hSM x y (hxy_eq ▸ hgM'), hxy⟩)
    (fun hDSc ↦ (eq_fourCycle_of_verts_subset hG h4 h8 hC hv''_bij hC_adj hC_edges
      (compl_compl (cycleVerts C) ▸ hDSc)).symm ▸ hCM)

private lemma fourCycle_two_crossing_structure [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h4 : IsCyclicallyEdgeConnected G 4) (h8 : 8 ≤ Fintype.card V)
    {C : SimpleCycle G} {v'' : Fin 4 → {x : V // x ∈ cycleVerts C}}
    {v' : Fin 4 → {x : V // x ∈ (cycleVerts C)ᶜ}} (hv''_bij : Function.Bijective v'')
    (hv'_inj : Function.Injective v') (hC_adj : ∀ i : Fin 4, G.Adj (v'' i).1 (v'' (i + 1)).1)
    (hcut : edgeCut G (cycleVerts C)ᶜ = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    {D₁ D₂ : SimpleCycle G} (hdisj : Disjoint (cycleVerts D₁) (cycleVerts D₂))
    {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hI₁ : (D₁.edges : Set (Sym2 V)) ∩ edgeCut G (cycleVerts C)ᶜ =
      {s((v' p).1, (v'' p).1), s((v' q).1, (v'' q).1)})
    (hI₂ : (D₂.edges : Set (Sym2 V)) ∩ edgeCut G (cycleVerts C)ᶜ =
      {s((v' r).1, (v'' r).1), s((v' s).1, (v'' s).1)})
    (h0_in : s((v' 0).1, (v'' 0).1) ∈ D₁.edges) :
    (s((v' 0).1, (v'' 0).1) ∈ D₁.edges ∧ s((v' 1).1, (v'' 1).1) ∈ D₁.edges ∧
      s((v'' 0).1, (v'' 1).1) ∈ D₁.edges ∧ s((v' 2).1, (v'' 2).1) ∈ D₂.edges ∧
      s((v' 3).1, (v'' 3).1) ∈ D₂.edges ∧ s((v'' 2).1, (v'' 3).1) ∈ D₂.edges) ∨
    (s((v' 0).1, (v'' 0).1) ∈ D₁.edges ∧ s((v' 3).1, (v'' 3).1) ∈ D₁.edges ∧
      s((v'' 3).1, (v'' 0).1) ∈ D₁.edges ∧ s((v' 1).1, (v'' 1).1) ∈ D₂.edges ∧
      s((v' 2).1, (v'' 2).1) ∈ D₂.edges ∧ s((v'' 1).1, (v'' 2).1) ∈ D₂.edges) := by
  have hf_in_or : ∀ k : Fin 4, s((v' k).1, (v'' k).1) ∈ D₁.edges ∨
      s((v' k).1, (v'' k).1) ∈ D₂.edges := fun k ↦ by
    rcases fin4_cov hpq hpr hps hqr hqs hrs k with rfl | rfl | rfl | rfl
    · exact Or.inl ((Set.mem_inter_iff _ _ _).mp (hI₁ ▸ Set.mem_insert _ _)).1
    · exact Or.inl ((Set.mem_inter_iff _ _ _).mp (hI₁ ▸ Set.mem_insert_of_mem _ rfl)).1
    · exact Or.inr ((Set.mem_inter_iff _ _ _).mp (hI₂ ▸ Set.mem_insert _ _)).1
    · exact Or.inr ((Set.mem_inter_iff _ _ _).mp (hI₂ ▸ Set.mem_insert_of_mem _ rfl)).1
  have h1_excl : ∀ {a b : Fin 4}, a ≠ b → s((v' a).1, (v'' a).1) ∈ D₁.edges →
      s((v' b).1, (v'' b).1) ∈ D₁.edges →
      ∀ c : Fin 4, c ≠ a → c ≠ b → s((v' c).1, (v'' c).1) ∈ D₂.edges :=
    fun {a b} hab ha hb c hca hcb ↦ (hf_in_or c).resolve_left fun hc ↦ by
      have hmem : ∀ k, s((v' k).1, (v'' k).1) ∈ D₁.edges → k = p ∨ k = q := fun k hk ↦ by
        have : s((v' k).1, (v'' k).1) ∈ (D₁.edges : Set (Sym2 V)) ∩ edgeCut G (cycleVerts C)ᶜ :=
          ⟨hk, by rw [hcut]; exact ⟨k, rfl⟩⟩
        rw [hI₁] at this
        exact this.elim
          (fun h ↦ (Sym2.eq_iff.mp h).elim (fun h1 ↦ Or.inl (hv'_inj (Subtype.ext h1.1)))
            (fun h1 ↦ ((v' k).2 (h1.1 ▸ (v'' p).2)).elim))
          (fun h ↦ (Sym2.eq_iff.mp h).elim (fun h1 ↦ Or.inr (hv'_inj (Subtype.ext h1.1)))
            (fun h1 ↦ ((v' k).2 (h1.1 ▸ (v'' q).2)).elim))
      rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with h1 | h1 <;>
        rcases hmem c hc with h2 | h2 <;> simp_all
  have hadjN := fun {D : SimpleCycle G} {k : Fin 4} hfk ↦
    fourCycle_adj_neighbor_of_crossing hG h4 h8 hv''_bij hC_adj hcut (D := D) (i := k) hfk
  rcases hadjN h0_in with h01 | h03
  · have hv1_D1 : (v'' 1).1 ∈ cycleVerts D₁ := ⟨_, h01, Sym2.mem_mk_right _ _⟩
    have hf1_D1 : s((v' 1).1, (v'' 1).1) ∈ D₁.edges := (hf_in_or 1).resolve_right fun h ↦
      Set.disjoint_left.mp hdisj hv1_D1 ⟨_, h, Sym2.mem_mk_right _ _⟩
    have hf2_D2 := h1_excl (by decide) h0_in hf1_D1 2 (by decide) (by decide)
    have hf3_D2 := h1_excl (by decide) h0_in hf1_D1 3 (by decide) (by decide)
    have h23 : s((v'' 2).1, (v'' 3).1) ∈ D₂.edges := (hadjN hf2_D2).resolve_right fun h ↦
      Set.disjoint_left.mp hdisj hv1_D1 ⟨_, h, Sym2.mem_mk_right _ _⟩
    exact Or.inl ⟨h0_in, hf1_D1, h01, hf2_D2, hf3_D2, h23⟩
  · have hv3_D1 : (v'' 3).1 ∈ cycleVerts D₁ := ⟨_, h03, Sym2.mem_mk_right _ _⟩
    have hf3_D1 : s((v' 3).1, (v'' 3).1) ∈ D₁.edges := (hf_in_or 3).resolve_right fun h ↦
      Set.disjoint_left.mp hdisj hv3_D1 ⟨_, h, Sym2.mem_mk_right _ _⟩
    have hf1_D2 := h1_excl (by decide) h0_in hf3_D1 1 (by decide) (by decide)
    have hf2_D2 := h1_excl (by decide) h0_in hf3_D1 2 (by decide) (by decide)
    have h12 : s((v'' 1).1, (v'' 2).1) ∈ D₂.edges := (hadjN hf1_D2).resolve_right fun h ↦
      Set.disjoint_left.mp hdisj ⟨_, h0_in, Sym2.mem_mk_right _ _⟩ ⟨_, h, Sym2.mem_mk_right _ _⟩
    exact Or.inr ⟨h0_in, hf3_D1, Sym2.eq_swap ▸ h03, hf1_D2, hf2_D2, h12⟩

private lemma hasCircuitHittingAt_fourCycle_caseB_zero [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h4 : IsCyclicallyEdgeConnected G 4) (h8 : 8 ≤ Fintype.card V)
    {C : SimpleCycle G} (hC : C.length = 4)
    {v'' : Fin 4 → {x : V // x ∈ cycleVerts C}} {v' : Fin 4 → {x : V // x ∈ (cycleVerts C)ᶜ}}
    (hv''_bij : Function.Bijective v'') (hv'_inj : Function.Injective v')
    (hC_adj : ∀ i : Fin 4, G.Adj (v'' i).1 (v'' (i + 1)).1)
    (hC_edges : (C.edges : Set (Sym2 V)) =
      {s((v'' 0).1, (v'' 1).1), s((v'' 1).1, (v'' 2).1),
       s((v'' 2).1, (v'' 3).1), s((v'' 3).1, (v'' 0).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    (hcut : edgeCut G (cycleVerts C)ᶜ = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    (hHit13 : HasCircuitHitting (fourCutGlue G (cycleVerts C)ᶜ (v' 0) (v' 2) (v' 1) (v' 3))) :
    HasCircuitHittingAt G s((v' 0).1, (v'' 0).1) := by
  classical
  let S := (cycleVerts C)ᶜ
  let H := fourCutGlue G S (v' 0) (v' 2) (v' 1) (v' 3)
  have hcov : ∀ u : {x : V // x ∈ S},
      (∃ i : Fin 4, u = v' i) ↔ u = v' 0 ∨ u = v' 2 ∨ u = v' 1 ∨ u = v' 3 := fun u ↦
    ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto,
     fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩
  intro 𝒞 h𝒞
  let 𝒞₀ : Set (SimpleCycle G) := {D ∈ 𝒞 | s((v' 0).1, (v'' 0).1) ∉ D.edges}
  have h𝒞₀ : IsDisjointCircuitCollection G 𝒞₀ := h𝒞.mono fun _ h ↦ h.1
  obtain ⟨𝒞'_in, h𝒞'_in, h𝒞'_v, h𝒞'_lift⟩ :=
    fourCutGlue_liftInsideCircuits (v' 0) (v' 2) (v' 1) (v' 3) h𝒞₀
  have hex_ext : ∀ (𝒞' : Set (SimpleCycle H)), IsDisjointCircuitCollection H 𝒞' →
      ∃ (M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))) (q r s : Fin 4),
        IsPerfectMatchingSet H M' ∧ s(Sum.inl (v' 0), Sum.inr false) ∈ M' ∧
        s(Sum.inl (v' q), Sum.inr true) ∈ M' ∧ (∀ C' ∈ 𝒞', ∃ g ∈ M', g ∈ C'.edges) ∧
        IsPerfectMatchingSet G (extendPMFourCycleCut v' v'' M' 0 q r s) ∧
        s((v'' r).1, (v'' s).1) ∈ C.edges := fun 𝒞' h𝒞' ↦ by
    obtain ⟨M', hM', h0f, hhit'⟩ := hHit13 s(Sum.inl (v' 0), Sum.inr false) (Or.inl rfl) 𝒞' h𝒞'
    have hnft : s(Sum.inr false, Sum.inr true) ∉ M' := fun hft ↦ by
      cases hM'.eq_of_mem_left (Sym2.eq_swap ▸ h0f) hft
    obtain ⟨p, q, r, s, _, hM, hrsC, hpf, hqt⟩ :=
      fourCycle_extend_of_not_ft hv''_bij hv'_inj hC_adj hC_edges hadj hM' hnft
    have hp0 : p = 0 := hv'_inj (Sum.inl.inj (hM'.eq_of_mem_left
      (Sym2.eq_swap ▸ hpf) (Sym2.eq_swap ▸ h0f)))
    subst hp0; exact ⟨M', q, r, s, hM', h0f, hqt, hhit', hM, hrsC⟩
  rcases fourCutGlue_crossing_atMostOne_of_avoid hG hv'_inj (fun i ↦ not_not.mpr (v'' i).2) hcut
      h𝒞₀ (p := 0) (fun _ h ↦ h.2) with h0 | ⟨DX, hDX, i, j, hij, hi0, hj0, huniq, hI⟩
  · obtain ⟨M', q, r, s, _, _, _, hhit', hM, hrsC⟩ := hex_ext 𝒞'_in h𝒞'_in
    refine ⟨extendPMFourCycleCut v' v'' M' 0 q r s, hM, Or.inr (Or.inl rfl), fun D hD ↦ ?_⟩
    by_cases h0D : s((v' 0).1, (v'' 0).1) ∈ D.edges
    · exact ⟨_, Or.inr (Or.inl rfl), h0D⟩
    · exact fourCycle_hit_disj hG h4 h8 hC hv''_bij hC_adj hC_edges h𝒞'_lift hhit'
        (fun x y h ↦ Or.inl ⟨x, y, rfl, h⟩) ⟨_, Or.inr (Or.inr (Or.inr rfl)), hrsC⟩
        ⟨hD, h0D⟩ (h0 D ⟨hD, h0D⟩)
  · obtain ⟨DX', b₁, b₂, _, _, hDXe, hDXv⟩ := fourCutGlue_liftTwoCrossingCycle_exists hv'_inj
      (fun k ↦ not_not.mpr (v'' k).2) hadj hcut hcov hij hI
    have h𝒞'_ins := fourCutGlue_insert_crossing_isDisjoint h𝒞₀ h𝒞'_in h𝒞'_v hDX
      ((huniq DX hDX).mpr rfl) fun z hz ↦ (hDXv z hz).elim (fun h ↦ Or.inl ⟨b₁, h⟩)
        (fun h ↦ h.elim (fun h' ↦ Or.inl ⟨b₂, h'⟩) Or.inr)
    obtain ⟨M', q, r, s, hM', h0f, hqt, hhit', hM, hrsC⟩ := hex_ext (insert DX' 𝒞'_in) h𝒞'_ins
    refine ⟨extendPMFourCycleCut v' v'' M' 0 q r s, hM, Or.inr (Or.inl rfl), fun D hD ↦ ?_⟩
    by_cases h0D : s((v' 0).1, (v'' 0).1) ∈ D.edges
    · exact ⟨_, Or.inr (Or.inl rfl), h0D⟩
    · by_cases hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)
      · exact fourCycle_hit_disj hG h4 h8 hC hv''_bij hC_adj hC_edges h𝒞'_lift
          (fun C' hC' ↦ hhit' C' (Or.inr hC')) (fun x y h ↦ Or.inl ⟨x, y, rfl, h⟩)
          ⟨_, Or.inr (Or.inr (Or.inr rfl)), hrsC⟩ ⟨hD, h0D⟩ hdisj
      · rw [(huniq D ⟨hD, h0D⟩).mp hdisj]
        obtain ⟨g, hgM', hgDX'⟩ := hhit' DX' (Or.inl rfl)
        have hcut_hit : ∀ {k : Fin 4} {bk : Bool}, k ≠ 0 → s((v' k).1, (v'' k).1) ∈ DX.edges →
            s(Sum.inl (v' k), Sum.inr bk) ∈ M' →
            ∃ f ∈ extendPMFourCycleCut v' v'' M' 0 q r s, f ∈ DX.edges :=
          fun {k bk} hk0 hkD hkM' ↦ by
            cases bk
            · exact (hk0 (hv'_inj (Sum.inl.inj (hM'.eq_of_mem_left
                (Sym2.eq_swap ▸ hkM') (Sym2.eq_swap ▸ h0f))))).elim
            · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), (hv'_inj (Sum.inl.inj (hM'.eq_of_mem_left
                (Sym2.eq_swap ▸ hkM') (Sym2.eq_swap ▸ hqt)))) ▸ hkD⟩
        rcases hDXe g hgDX' with rfl | rfl | ⟨_, rfl⟩ | ⟨x, y, rfl, hxy⟩
        · exact hcut_hit hi0 ((Set.mem_inter_iff _ _ _).mp (hI ▸ Set.mem_insert _ _)).1 hgM'
        · exact hcut_hit hj0
            ((Set.mem_inter_iff _ _ _).mp (hI ▸ Set.mem_insert_of_mem _ rfl)).1 hgM'
        · cases hM'.eq_of_mem_left (Sym2.eq_swap ▸ h0f) hgM'
        · exact ⟨s(x.1, y.1), Or.inl ⟨x, y, rfl, hgM'⟩, hxy⟩

private lemma hasCircuitHittingAt_fourCycle_caseC [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h4 : IsCyclicallyEdgeConnected G 4) (h8 : 8 ≤ Fintype.card V)
    {C : SimpleCycle G} (hC : C.length = 4)
    {v'' : Fin 4 → {x : V // x ∈ cycleVerts C}} {v' : Fin 4 → {x : V // x ∈ (cycleVerts C)ᶜ}}
    (hv''_bij : Function.Bijective v'') (hv'_inj : Function.Injective v')
    (hC_adj : ∀ i : Fin 4, G.Adj (v'' i).1 (v'' (i + 1)).1)
    (hC_edges : (C.edges : Set (Sym2 V)) =
      {s((v'' 0).1, (v'' 1).1), s((v'' 1).1, (v'' 2).1),
       s((v'' 2).1, (v'' 3).1), s((v'' 3).1, (v'' 0).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    (hcut : edgeCut G (cycleVerts C)ᶜ = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    (hHit13 : HasCircuitHitting (fourCutGlue G (cycleVerts C)ᶜ (v' 0) (v' 2) (v' 1) (v' 3)))
    {x₀ y₀ : {x : V // x ∈ (cycleVerts C)ᶜ}} (hxy₀ : G.Adj x₀.1 y₀.1) :
    HasCircuitHittingAt G s(x₀.1, y₀.1) := by
  classical
  let S := (cycleVerts C)ᶜ
  let H := fourCutGlue G S (v' 0) (v' 2) (v' 1) (v' 3)
  have hcov : ∀ u : {x : V // x ∈ S},
      (∃ i : Fin 4, u = v' i) ↔ u = v' 0 ∨ u = v' 2 ∨ u = v' 1 ∨ u = v' 3 := fun u ↦
    ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto,
     fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩
  have hM01 : ∀ {M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))}, IsPerfectMatchingSet H M' →
      s(Sum.inr false, Sum.inr true) ∈ M' →
      IsPerfectMatchingSet G (extendPMTwo M' (v'' 0).1 (v'' 1).1 (v'' 2).1 (v'' 3).1) :=
    fun hM' hft ↦ isPerfectMatchingSet_extendPMTwo hv''_bij hM' hft (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hC_adj 0) (hC_adj 2)
  have hM12 : ∀ {M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))}, IsPerfectMatchingSet H M' →
      s(Sum.inr false, Sum.inr true) ∈ M' →
      IsPerfectMatchingSet G (extendPMTwo M' (v'' 1).1 (v'' 2).1 (v'' 3).1 (v'' 0).1) :=
    fun hM' hft ↦ isPerfectMatchingSet_extendPMTwo hv''_bij hM' hft (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (hC_adj 1) (hC_adj 3)
  intro 𝒞 h𝒞
  obtain ⟨𝒞'_in, h𝒞'_in, h𝒞'_v, h𝒞'_lift⟩ :=
    fourCutGlue_liftInsideCircuits (v' 0) (v' 2) (v' 1) (v' 3) h𝒞
  have hitDisj := fun {M' M} hhit_in hSM hCM {D} hD hdisj ↦
    fourCycle_hit_disj hG h4 h8 hC hv''_bij hC_adj hC_edges h𝒞'_lift (M' := M') (M := M)
      hhit_in hSM hCM (D := D) hD hdisj
  have h01C : s((v'' 0).1, (v'' 1).1) ∈ C.edges := by
    change _ ∈ (C.edges : Set (Sym2 V)); rw [hC_edges]; simp
  have h12C : s((v'' 1).1, (v'' 2).1) ∈ C.edges := by
    change _ ∈ (C.edges : Set (Sym2 V)); rw [hC_edges]; simp
  have hpair_hit_D : ∀ (M' : Set (Sym2 ({x : V // x ∈ S} ⊕ Bool))), IsPerfectMatchingSet H M' →
      s(Sum.inr false, Sum.inr true) ∈ M' → s(Sum.inl x₀, Sum.inl y₀) ∈ M' →
      (∀ C' ∈ 𝒞'_in, ∃ g ∈ M', g ∈ C'.edges) →
      ∀ (DX : SimpleCycle G), (∀ D ∈ 𝒞, ¬ Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S) →
        D = DX) → ∀ (k : Fin 4), s((v' k).1, (v'' k).1) ∈ DX.edges →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ s(x₀.1, y₀.1) ∈ M ∧
        ∀ D ∈ 𝒞, ∃ f ∈ M, f ∈ D.edges := fun M' hM' hft he' hhit_in DX hDX_uniq k hfk ↦ by
    have hCe : (s((v'' 0).1, (v'' 1).1) ∈ DX.edges ∨ s((v'' 2).1, (v'' 3).1) ∈ DX.edges) ∨
        (s((v'' 1).1, (v'' 2).1) ∈ DX.edges ∨ s((v'' 3).1, (v'' 0).1) ∈ DX.edges) := by
      rcases fourCycle_adj_neighbor_of_crossing hG h4 h8 hv''_bij hC_adj hcut hfk with h | h <;>
        fin_cases k
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inr (Sym2.eq_swap ▸ h))
      · exact Or.inl (Or.inl (Sym2.eq_swap ▸ h))
      · exact Or.inr (Or.inl (Sym2.eq_swap ▸ h))
      · exact Or.inl (Or.inr (Sym2.eq_swap ▸ h))
    rcases hCe with h | h
    · refine ⟨extendPMTwo M' (v'' 0).1 (v'' 1).1 (v'' 2).1 (v'' 3).1, hM01 hM' hft,
        Or.inl ⟨x₀, y₀, rfl, he'⟩, fun D hD ↦ ?_⟩
      by_cases hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)
      · exact hitDisj hhit_in (fun x y h ↦ Or.inl ⟨x, y, rfl, h⟩) ⟨_, Or.inr (Or.inl rfl), h01C⟩
          hD hdisj
      · rw [hDX_uniq D hD hdisj]
        exact h.elim (fun h1 ↦ ⟨_, Or.inr (Or.inl rfl), h1⟩) (fun h2 ↦ ⟨_, Or.inr (Or.inr rfl), h2⟩)
    · refine ⟨extendPMTwo M' (v'' 1).1 (v'' 2).1 (v'' 3).1 (v'' 0).1, hM12 hM' hft,
        Or.inl ⟨x₀, y₀, rfl, he'⟩, fun D hD ↦ ?_⟩
      by_cases hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)
      · exact hitDisj hhit_in (fun x y h ↦ Or.inl ⟨x, y, rfl, h⟩) ⟨_, Or.inr (Or.inl rfl), h12C⟩
          hD hdisj
      · rw [hDX_uniq D hD hdisj]
        exact h.elim (fun h1 ↦ ⟨_, Or.inr (Or.inl rfl), h1⟩) (fun h2 ↦ ⟨_, Or.inr (Or.inr rfl), h2⟩)
  rcases fourCutGlue_crossing_cases hG hv'_inj (fun i ↦ not_not.mpr (v'' i).2) hcut h𝒞 with
    h0 | ⟨DX, hDX, i, j, hij, huniq, hI⟩ |
    ⟨D₁, hD₁, D₂, hD₂, hne12, p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, huniq, hI₁, hI₂⟩ |
    ⟨DX, hDX, huniq, hsub⟩
  · obtain ⟨M', hM', he', hhit'⟩ := hHit13 s(Sum.inl x₀, Sum.inl y₀) hxy₀ 𝒞'_in h𝒞'_in
    by_cases hft : s(Sum.inr false, Sum.inr true) ∈ M'
    · exact ⟨extendPMTwo M' (v'' 0).1 (v'' 1).1 (v'' 2).1 (v'' 3).1, hM01 hM' hft,
        Or.inl ⟨x₀, y₀, rfl, he'⟩, fun D hD ↦ hitDisj hhit' (fun x y h ↦ Or.inl ⟨x, y, rfl, h⟩)
          ⟨_, Or.inr (Or.inl rfl), h01C⟩ hD (h0 D hD)⟩
    · obtain ⟨p, q, r, s, _, hM, hrsC, _, _⟩ :=
        fourCycle_extend_of_not_ft hv''_bij hv'_inj hC_adj hC_edges hadj hM' hft
      exact ⟨extendPMFourCycleCut v' v'' M' p q r s, hM, Or.inl ⟨x₀, y₀, rfl, he'⟩,
        fun D hD ↦ hitDisj hhit' (fun x y h ↦ Or.inl ⟨x, y, rfl, h⟩)
          ⟨_, Or.inr (Or.inr (Or.inr rfl)), hrsC⟩ hD (h0 D hD)⟩
  · obtain ⟨DX', b₁, b₂, _, _, hDXe, hDXv⟩ := fourCutGlue_liftTwoCrossingCycle_exists hv'_inj
      (fun k ↦ not_not.mpr (v'' k).2) hadj hcut hcov hij hI
    have h𝒞'_ins := fourCutGlue_insert_crossing_isDisjoint h𝒞 h𝒞'_in h𝒞'_v hDX
      ((huniq DX hDX).mpr rfl) fun z hz ↦ (hDXv z hz).elim (fun h ↦ Or.inl ⟨b₁, h⟩)
        (fun h ↦ h.elim (fun h' ↦ Or.inl ⟨b₂, h'⟩) Or.inr)
    obtain ⟨M', hM', he', hhit'⟩ := hHit13 s(Sum.inl x₀, Sum.inl y₀) hxy₀ (insert DX' 𝒞'_in) h𝒞'_ins
    by_cases hft : s(Sum.inr false, Sum.inr true) ∈ M'
    · exact hpair_hit_D M' hM' hft he' (fun C' hC' ↦ hhit' C' (Or.inr hC')) DX
        (fun D hD hnd ↦ (huniq D hD).mp hnd) i
        ((Set.mem_inter_iff _ _ _).mp (hI ▸ Set.mem_insert _ _)).1
    · obtain ⟨p, q, r, s, _, hM, hrsC, hpf, hqt⟩ :=
        fourCycle_extend_of_not_ft hv''_bij hv'_inj hC_adj hC_edges hadj hM' hft
      refine ⟨extendPMFourCycleCut v' v'' M' p q r s, hM, Or.inl ⟨x₀, y₀, rfl, he'⟩, fun D hD ↦ ?_⟩
      by_cases hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)
      · exact hitDisj (fun C' hC' ↦ hhit' C' (Or.inr hC')) (fun x y h ↦ Or.inl ⟨x, y, rfl, h⟩)
          ⟨_, Or.inr (Or.inr (Or.inr rfl)), hrsC⟩ hD hdisj
      · rw [(huniq D hD).mp hdisj]
        obtain ⟨g, hgM', hgDX'⟩ := hhit' DX' (Or.inl rfl)
        have hcut_hit : ∀ {k : Fin 4} {bk : Bool}, s((v' k).1, (v'' k).1) ∈ DX.edges →
            s(Sum.inl (v' k), Sum.inr bk) ∈ M' →
            ∃ f ∈ extendPMFourCycleCut v' v'' M' p q r s, f ∈ DX.edges :=
          fun {k bk} hkD hkM' ↦ by
            cases bk
            · exact ⟨_, Or.inr (Or.inl rfl), (hv'_inj (Sum.inl.inj (hM'.eq_of_mem_left
                (Sym2.eq_swap ▸ hkM') (Sym2.eq_swap ▸ hpf)))) ▸ hkD⟩
            · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), (hv'_inj (Sum.inl.inj (hM'.eq_of_mem_left
                (Sym2.eq_swap ▸ hkM') (Sym2.eq_swap ▸ hqt)))) ▸ hkD⟩
        rcases hDXe g hgDX' with rfl | rfl | ⟨_, rfl⟩ | ⟨x, y, rfl, hxy⟩
        · exact hcut_hit ((Set.mem_inter_iff _ _ _).mp (hI ▸ Set.mem_insert _ _)).1 hgM'
        · exact hcut_hit ((Set.mem_inter_iff _ _ _).mp (hI ▸ Set.mem_insert_of_mem _ rfl)).1 hgM'
        · exact (hft hgM').elim
        · exact ⟨s(x.1, y.1), Or.inl ⟨x, y, rfl, hgM'⟩, hxy⟩
  · obtain ⟨M', hM', he', hhit'⟩ := hHit13 s(Sum.inl x₀, Sum.inl y₀) hxy₀ 𝒞'_in h𝒞'_in
    have h0_mem : s((v' 0).1, (v'' 0).1) ∈ D₁.edges ∨ s((v' 0).1, (v'' 0).1) ∈ D₂.edges := by
      rcases fin4_cov hpq hpr hps hqr hqs hrs 0 with h | h | h | h
      · exact Or.inl (h.symm ▸ ((Set.mem_inter_iff _ _ _).mp (hI₁ ▸ Set.mem_insert _ _)).1)
      · exact Or.inl (h.symm ▸ ((Set.mem_inter_iff _ _ _).mp (hI₁ ▸ Set.mem_insert_of_mem _ rfl)).1)
      · exact Or.inr (h.symm ▸ ((Set.mem_inter_iff _ _ _).mp (hI₂ ▸ Set.mem_insert _ _)).1)
      · exact Or.inr (h.symm ▸ ((Set.mem_inter_iff _ _ _).mp (hI₂ ▸ Set.mem_insert_of_mem _ rfl)).1)
    obtain ⟨A, B, hAB_eq, hAB⟩ : ∃ A B : SimpleCycle G,
        ((A = D₁ ∧ B = D₂) ∨ (A = D₂ ∧ B = D₁)) ∧
        ((s((v' 0).1, (v'' 0).1) ∈ A.edges ∧ s((v' 1).1, (v'' 1).1) ∈ A.edges ∧
          s((v'' 0).1, (v'' 1).1) ∈ A.edges ∧ s((v' 2).1, (v'' 2).1) ∈ B.edges ∧
          s((v' 3).1, (v'' 3).1) ∈ B.edges ∧ s((v'' 2).1, (v'' 3).1) ∈ B.edges) ∨
        (s((v' 0).1, (v'' 0).1) ∈ A.edges ∧ s((v' 3).1, (v'' 3).1) ∈ A.edges ∧
          s((v'' 3).1, (v'' 0).1) ∈ A.edges ∧ s((v' 1).1, (v'' 1).1) ∈ B.edges ∧
          s((v' 2).1, (v'' 2).1) ∈ B.edges ∧ s((v'' 1).1, (v'' 2).1) ∈ B.edges)) :=
      h0_mem.elim
        (fun h01 ↦ ⟨D₁, D₂, Or.inl ⟨rfl, rfl⟩, fourCycle_two_crossing_structure hG h4 h8 hv''_bij
          hv'_inj hC_adj hcut (h𝒞 hD₁ hD₂ hne12) hpq hpr hps hqr hqs hrs hI₁ hI₂ h01⟩)
        (fun h02 ↦ ⟨D₂, D₁, Or.inr ⟨rfl, rfl⟩, fourCycle_two_crossing_structure hG h4 h8 hv''_bij
          hv'_inj hC_adj hcut (h𝒞 hD₂ hD₁ hne12.symm) hrs hpr.symm hqr.symm hps.symm hqs.symm hpq
          hI₂ hI₁ h02⟩)
    have hD_AB : ∀ D ∈ 𝒞, ¬ Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S) → D = A ∨ D = B :=
      fun D hD hnd ↦ ((huniq D hD).mp hnd).elim
        (· ▸ hAB_eq.imp (fun h ↦ h.1.symm) (fun h ↦ h.2.symm))
        (· ▸ hAB_eq.elim (fun h ↦ Or.inr h.2.symm) (fun h ↦ Or.inl h.1.symm))
    by_cases hft : s(Sum.inr false, Sum.inr true) ∈ M'
    · rcases hAB with ⟨_, _, h01A, _, _, h23B⟩ | ⟨_, _, h30A, _, _, h12B⟩
      · refine ⟨extendPMTwo M' (v'' 0).1 (v'' 1).1 (v'' 2).1 (v'' 3).1, hM01 hM' hft,
          Or.inl ⟨x₀, y₀, rfl, he'⟩, fun D hD ↦ by
            by_cases hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)
            · exact hitDisj hhit' (fun x y h ↦ Or.inl ⟨x, y, rfl, h⟩) ⟨_, Or.inr (Or.inl rfl), h01C⟩
                hD hdisj
            · exact (hD_AB D hD hdisj).elim (· ▸ ⟨_, Or.inr (Or.inl rfl), h01A⟩)
                (· ▸ ⟨_, Or.inr (Or.inr rfl), h23B⟩)⟩
      · refine ⟨extendPMTwo M' (v'' 1).1 (v'' 2).1 (v'' 3).1 (v'' 0).1, hM12 hM' hft,
          Or.inl ⟨x₀, y₀, rfl, he'⟩, fun D hD ↦ by
            by_cases hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)
            · exact hitDisj hhit' (fun x y h ↦ Or.inl ⟨x, y, rfl, h⟩) ⟨_, Or.inr (Or.inl rfl), h12C⟩
                hD hdisj
            · exact (hD_AB D hD hdisj).elim (· ▸ ⟨_, Or.inr (Or.inr rfl), h30A⟩)
                (· ▸ ⟨_, Or.inr (Or.inl rfl), h12B⟩)⟩
    · obtain ⟨p', q', r', s', h4c, hM, hrsC, _, _⟩ :=
        fourCycle_extend_of_not_ft hv''_bij hv'_inj hC_adj hC_edges hadj hM' hft
      let M := extendPMFourCycleCut v' v'' M' p' q' r' s'
      have hhitA : ∃ f ∈ M, f ∈ A.edges := by
        rcases hAB with ⟨hf0, hf1, h01, _, _, _⟩ | ⟨hf0, hf3, h30, _, _, _⟩ <;>
          rcases h4c with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), hf0⟩
        · exact ⟨_, Or.inr (Or.inl rfl), hf0⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hf1⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), h01⟩
        · exact ⟨_, Or.inr (Or.inl rfl), hf0⟩
        · exact ⟨_, Or.inr (Or.inl rfl), hf0⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), h30⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hf3⟩
      have hhitB : ∃ f ∈ M, f ∈ B.edges := by
        rcases hAB with ⟨_, _, _, hf2, hf3, h23⟩ | ⟨_, _, _, hf1, hf2, h12⟩ <;>
          rcases h4c with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), h23⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hf3⟩
        · exact ⟨_, Or.inr (Or.inl rfl), hf2⟩
        · exact ⟨_, Or.inr (Or.inl rfl), hf2⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hf1⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), h12⟩
        · exact ⟨_, Or.inr (Or.inl rfl), hf2⟩
        · exact ⟨_, Or.inr (Or.inl rfl), hf2⟩
      refine ⟨M, hM, Or.inl ⟨x₀, y₀, rfl, he'⟩, fun D hD ↦ ?_⟩
      by_cases hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)
      · exact hitDisj hhit' (fun x y h ↦ Or.inl ⟨x, y, rfl, h⟩)
          ⟨_, Or.inr (Or.inr (Or.inr rfl)), hrsC⟩ hD hdisj
      · exact (hD_AB D hD hdisj).elim (· ▸ hhitA) (· ▸ hhitB)
  · obtain ⟨M', hM', he', hhit'⟩ := hHit13 s(Sum.inl x₀, Sum.inl y₀) hxy₀ 𝒞'_in h𝒞'_in
    by_cases hft : s(Sum.inr false, Sum.inr true) ∈ M'
    · exact hpair_hit_D M' hM' hft he' hhit' DX (fun D hD hnd ↦ (huniq D hD).mp hnd) 0
        (hsub (by rw [hcut]; exact ⟨0, rfl⟩))
    · obtain ⟨p, q, r, s, _, hM, hrsC, _, _⟩ :=
        fourCycle_extend_of_not_ft hv''_bij hv'_inj hC_adj hC_edges hadj hM' hft
      refine ⟨extendPMFourCycleCut v' v'' M' p q r s, hM, Or.inl ⟨x₀, y₀, rfl, he'⟩, fun D hD ↦ ?_⟩
      by_cases hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G S)
      · exact hitDisj hhit' (fun x y h ↦ Or.inl ⟨x, y, rfl, h⟩)
          ⟨_, Or.inr (Or.inr (Or.inr rfl)), hrsC⟩ hD hdisj
      · rw [(huniq D hD).mp hdisj]
        exact ⟨_, Or.inr (Or.inl rfl), hsub (by rw [hcut]; exact ⟨p, rfl⟩)⟩

/-- Circuit-hitting lifting across a 4-cycle cyclic 4-edge-cut: if every `fourCutGlue` reduction
on the complement of a 4-cycle `C` of a finite cyclically 4-edge-connected cubic graph on at least
8 vertices satisfies `HasCircuitHitting`, then `G` satisfies `HasCircuitHitting`. -/
theorem IsCubic.hasCircuitHitting_of_fourCycle [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h4 : IsCyclicallyEdgeConnected G 4) (h8 : 8 ≤ Fintype.card V)
    {C : SimpleCycle G} (hC : C.length = 4)
    {v'' : Fin 4 → {x : V // x ∈ cycleVerts C}} {v' : Fin 4 → {x : V // x ∈ (cycleVerts C)ᶜ}}
    (hv''_bij : Function.Bijective v'') (hv'_inj : Function.Injective v')
    (hC_adj : ∀ i : Fin 4, G.Adj (v'' i).1 (v'' (i + 1)).1)
    (hC_edges : (C.edges : Set (Sym2 V)) =
      {s((v'' 0).1, (v'' 1).1), s((v'' 1).1, (v'' 2).1),
       s((v'' 2).1, (v'' 3).1), s((v'' 3).1, (v'' 0).1)})
    (hadj : ∀ i : Fin 4, G.Adj (v' i).1 (v'' i).1)
    (hcut : edgeCut G (cycleVerts C)ᶜ = {e | ∃ i : Fin 4, e = s((v' i).1, (v'' i).1)})
    (hHit : ∀ (a b c d : {x : V // x ∈ (cycleVerts C)ᶜ}),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∀ u, (∃ i : Fin 4, u = v' i) ↔ u = a ∨ u = b ∨ u = c ∨ u = d) →
      HasCircuitHitting (fourCutGlue G (cycleVerts C)ᶜ a b c d)) :
    HasCircuitHitting G := by
  classical
  have hvne : ∀ {i j : Fin 4}, i ≠ j → v' i ≠ v' j := fun hij h ↦ hij (hv'_inj h)
  have hHit_rot : ∀ k : Fin 4,
      HasCircuitHitting (fourCutGlue G (cycleVerts C)ᶜ
        (v' (0 + k)) (v' (2 + k)) (v' (1 + k)) (v' (3 + k))) := fun k ↦ by
    have hnr : ∀ {a b : Fin 4}, a ≠ b → a + k ≠ b + k := fun hab h ↦ hab (add_right_cancel h)
    have h02 := hnr (by decide : (0 : Fin 4) ≠ 2); have h01 := hnr (by decide : (0 : Fin 4) ≠ 1)
    have h03 := hnr (by decide : (0 : Fin 4) ≠ 3); have h21 := hnr (by decide : (2 : Fin 4) ≠ 1)
    have h23 := hnr (by decide : (2 : Fin 4) ≠ 3); have h13 := hnr (by decide : (1 : Fin 4) ≠ 3)
    exact hHit _ _ _ _ (hvne h02) (hvne h01) (hvne h03) (hvne h21) (hvne h23) (hvne h13) fun u ↦
      ⟨fun ⟨i, hi⟩ ↦ by
        rcases fin4_cov h02 h01 h03 h21 h23 h13 i with rfl | rfl | rfl | rfl <;> simp [hi],
       fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩
  have hcaseB : ∀ k : Fin 4, HasCircuitHittingAt G s((v' k).1, (v'' k).1) := fun k ↦ by
    let rot : Fin 4 ≃ Fin 4 := Equiv.addRight k
    have hrot_edges : (C.edges : Set (Sym2 V)) =
        {s((v'' (rot 0)).1, (v'' (rot 1)).1), s((v'' (rot 1)).1, (v'' (rot 2)).1),
         s((v'' (rot 2)).1, (v'' (rot 3)).1), s((v'' (rot 3)).1, (v'' (rot 0)).1)} := by
      have hset : ∀ g : Fin 4 → Sym2 V,
          ({g 0, g 1, g 2, g 3} : Set (Sym2 V)) = Set.range g := fun g ↦ by
        ext f; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
        exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩,
          fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
      rw [hC_edges]
      refine (hset (fun i ↦ s((v'' i).1, (v'' (i + 1)).1))).trans
        (Eq.trans ?_ (hset (fun i ↦ s((v'' (rot i)).1, (v'' (rot (i + 1))).1))).symm)
      ext f; simp only [Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i - k, by
          dsimp [rot]; rw [sub_add_cancel, add_right_comm, sub_add_cancel]; exact hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨i + k, by
          dsimp [rot] at hi ⊢; rw [add_right_comm] at hi; exact hi⟩⟩
    have hrot_cut : edgeCut G (cycleVerts C)ᶜ =
        {e | ∃ i : Fin 4, e = s((v' (rot i)).1, (v'' (rot i)).1)} := by
      rw [hcut]; ext e
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j - k, by simpa [rot] using hj⟩, fun ⟨i, hi⟩ ↦ ⟨i + k, hi⟩⟩
    simpa [rot] using hasCircuitHittingAt_fourCycle_caseB_zero hG h4 h8 hC
      (hv''_bij.comp rot.bijective) (hv'_inj.comp rot.injective)
      (fun i ↦ by dsimp [rot]; rw [add_right_comm]; exact hC_adj (i + k))
      hrot_edges (fun i ↦ hadj (rot i)) hrot_cut (hHit_rot k)
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : G.Adj x y := he
    by_cases hx : x ∈ (cycleVerts C)ᶜ <;> by_cases hy : y ∈ (cycleVerts C)ᶜ
    · exact hasCircuitHittingAt_fourCycle_caseC hG h4 h8 hC hv''_bij hv'_inj hC_adj hC_edges
        hadj hcut (by simpa using hHit_rot 0) (x₀ := ⟨x, hx⟩) (y₀ := ⟨y, hy⟩) hxy
    · have hcr : s(x, y) ∈ edgeCut G (cycleVerts C)ᶜ :=
        ⟨hxy, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hx, hy⟩)⟩
      rw [hcut] at hcr; obtain ⟨k, hk⟩ := hcr; rw [hk]; exact hcaseB k
    · have hcr : s(x, y) ∈ edgeCut G (cycleVerts C)ᶜ :=
        ⟨hxy, Sym2.crosses_mk_iff.mpr (Or.inr ⟨hy, hx⟩)⟩
      rw [hcut] at hcr; obtain ⟨k, hk⟩ := hcr; rw [hk]; exact hcaseB k
    · obtain ⟨i, hi⟩ := hv''_bij.2 ⟨x, not_not.mp hx⟩
      obtain ⟨j, hj⟩ := hv''_bij.2 ⟨y, not_not.mp hy⟩
      have hxi : x = (v'' i).1 := (congrArg Subtype.val hi).symm
      have hyj : y = (v'' j).1 := (congrArg Subtype.val hj).symm
      have hxy' : G.Adj (v'' i).1 (v'' j).1 := hxi ▸ hyj ▸ hxy
      have heC : s(x, y) ∈ C.edges := by
        rw [hxi, hyj]; change s((v'' i).1, (v'' j).1) ∈ (C.edges : Set (Sym2 V)); rw [hC_edges]
        rcases (by fin_cases i <;> fin_cases j <;> decide :
            j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3) with rfl | rfl | rfl | rfl
        · exact (hxy'.ne rfl).elim
        · fin_cases i <;> simp
        · exact (fourCycle_no_chords hG h4 h8 hC_adj i hxy').elim
        · fin_cases i <;> simp [Sym2.eq_swap]
      intro 𝒞 h𝒞
      let 𝒞₀ : Set (SimpleCycle G) := {D ∈ 𝒞 | s(x, y) ∉ D.edges}
      obtain ⟨a, b, c, d, 𝒞', hab, hac, had, hbc, hbd, hcd, hcov, h𝒞', hrep⟩ :=
        fourCutGlue_exists_pairing_avoiding_ft hG hv'_inj (fun i ↦ not_not.mpr (v'' i).2)
          hadj hcut (h𝒞.mono fun _ h ↦ h.1 : IsDisjointCircuitCollection G 𝒞₀)
      obtain ⟨M', hM', hft, hhit'⟩ :=
        hHit a b c d hab hac had hbc hbd hcd hcov s(Sum.inr false, Sum.inr true)
          ((fourCutGlue_adj_inr_inr G (cycleVerts C)ᶜ a b c d false true).mpr (by decide)) 𝒞' h𝒞'
      have he_cases : (s(x, y) = s((v'' 0).1, (v'' 1).1) ∨ s(x, y) = s((v'' 2).1, (v'' 3).1)) ∨
          (s(x, y) = s((v'' 1).1, (v'' 2).1) ∨ s(x, y) = s((v'' 3).1, (v'' 0).1)) := by
        have hmem : s(x, y) ∈ (C.edges : Set (Sym2 V)) := heC
        rw [hC_edges] at hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h | h | h <;> simp only [h, true_or, or_true]
      have hhit_ext : ∀ (i₁ i₂ j₁ j₂ : Fin 4),
          (i₁ ≠ i₂ ∧ i₁ ≠ j₁ ∧ i₁ ≠ j₂ ∧ i₂ ≠ j₁ ∧ i₂ ≠ j₂ ∧ j₁ ≠ j₂) →
          G.Adj (v'' i₁).1 (v'' i₂).1 → G.Adj (v'' j₁).1 (v'' j₂).1 →
          (s(x, y) = s((v'' i₁).1, (v'' i₂).1) ∨ s(x, y) = s((v'' j₁).1, (v'' j₂).1)) →
          ∃ M, IsPerfectMatchingSet G M ∧ s(x, y) ∈ M ∧ ∀ D ∈ 𝒞, ∃ f ∈ M, f ∈ D.edges := by
        intro i₁ i₂ j₁ j₂ ⟨h12, h13, h14, h23, h24, h34⟩ ha hb hxy_mem
        refine ⟨extendPMTwo M' (v'' i₁).1 (v'' i₂).1 (v'' j₁).1 (v'' j₂).1,
          isPerfectMatchingSet_extendPMTwo hv''_bij hM' hft h12 h13 h14 h23 h24 h34 ha hb,
          Or.inr hxy_mem, fun D hD ↦ ?_⟩
        by_cases heD : s(x, y) ∈ D.edges
        · exact ⟨s(x, y), Or.inr hxy_mem, heD⟩
        · have hcase : cycleVerts D ⊆ (cycleVerts C)ᶜ ∨
              ¬ Disjoint (D.edges : Set (Sym2 V)) (edgeCut G (cycleVerts C)ᶜ) := by
            by_cases hdisj : Disjoint (D.edges : Set (Sym2 V)) (edgeCut G (cycleVerts C)ᶜ)
            · exact Or.inl ((cycle_verts_subset_or_compl_of_disjoint_edgeCut hdisj).resolve_right
                fun h ↦ heD ((eq_fourCycle_of_verts_subset hG h4 h8 hC hv''_bij hC_adj hC_edges
                  (compl_compl (cycleVerts C) ▸ h)) ▸ heC))
            · exact Or.inr hdisj
          obtain ⟨D', hD', hnot_ft, hDe⟩ := hrep D ⟨hD, heD⟩ hcase
          obtain ⟨g, hgM', hgD'⟩ := hhit' D' hD'
          induction g using Sym2.inductionOn with
          | _ z₁ z₂ =>
            rcases z₁ with u₁ | p <;> rcases z₂ with u₂ | q
            · exact ⟨s(u₁.1, u₂.1), Or.inl ⟨u₁, u₂, rfl, hgM'⟩, hDe u₁ u₂ hgD'⟩
            · cases q <;> [cases hM'.eq_of_mem_left (Sym2.eq_swap ▸ hgM') hft;
                cases hM'.eq_of_mem_left (Sym2.eq_swap ▸ hgM') (Sym2.eq_swap ▸ hft)]
            · cases p <;> [cases hM'.eq_of_mem_left hgM' hft;
                cases hM'.eq_of_mem_left hgM' (Sym2.eq_swap ▸ hft)]
            · exfalso; have hpq : p ≠ q := hM'.1 hgM'
              have hft_eq :
                  (s(Sum.inr p, Sum.inr q) : Sym2 ({z : V // z ∈ (cycleVerts C)ᶜ} ⊕ Bool)) =
                    s(Sum.inr false, Sum.inr true) := by
                cases p <;> cases q <;> first | exact (hpq rfl).elim | rfl | exact Sym2.eq_swap
              exact hnot_ft (hft_eq ▸ hgD')
      exact he_cases.elim
        (hhit_ext 0 1 2 3 (by decide) (hC_adj 0) (hC_adj 2))
        (hhit_ext 1 2 3 0 (by decide) (hC_adj 1) (hC_adj 3))

end FourCycleLifting

end Papers.arxiv_2309_06944
