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

public import Papers.arxiv_2309_06944.Basic

import Mathlib.Tactic.FinCases

/-!
# Cyclic 3-Edge-Cuts and Contraction Properties

Formalization of 3-cut contractions for Claim 2 of Section 3 of arXiv:2309.06944:
`contractThreeCut`, distinctness of 3-cut endpoints, preservation of cubicity and
cyclic 3-edge-connectivity under contraction, and triangle properties of contracted graphs.

## Main declarations
- `contractThreeCut`
- `IsCubic.exists_threeCut_endpoints`,
  `IsCubic.exists_triangle_threeCut_endpoints`
- `IsCubic.contractThreeCut`,
  `IsCubic.isCyclicallyEdgeConnected_three_contractThreeCut`
- `card_contractThreeCut_eq`, `card_contractThreeCut_lt`,
  `contractThreeCut_triangle_mem_inr_of_triangleFree`,
  `contractThreeCut_not_two_disjoint_triangles_of_triangleFree`,
  `IsCubic.six_le_card_contractThreeCut_of_triangleFree`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (Claim 2 setup, lines 271–304): 3-cut contractions, endpoint distinctness,
  cyclic 3-edge-connectivity preservation, and triangle-free contraction properties.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. 3-Cut Contraction Definition and Endpoint Structure -/

section ContractThreeCut

variable {V : Type*}

/-- Contract the complement of `S` in `G` to a single vertex `Sum.inr ()` adjacent to the three
specified boundary vertices `v : Fin 3 → {x : V // x ∈ S}`. -/
def contractThreeCut (G : SimpleGraph V) (S : Set V) (v : Fin 3 → {x : V // x ∈ S}) :
    SimpleGraph ({x : V // x ∈ S} ⊕ Unit) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x.1 y.1
    | Sum.inl x, Sum.inr _ => x ∈ Set.range v
    | Sum.inr _, Sum.inl x => x ∈ Set.range v
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (x | _) (y | _) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun z ↦ match z with | Sum.inl x => G.loopless.irrefl x.1 | Sum.inr _ => False.elim⟩

lemma contractThreeCut_def (G : SimpleGraph V) (S : Set V) (v : Fin 3 → {x : V // x ∈ S}) :
    (contractThreeCut G S v).Adj = fun a b ↦ match a, b with
      | Sum.inl x, Sum.inl y => G.Adj x.1 y.1
      | Sum.inl x, Sum.inr _ => x ∈ Set.range v
      | Sum.inr _, Sum.inl x => x ∈ Set.range v
      | Sum.inr _, Sum.inr _ => False := rfl

@[simp]
lemma contractThreeCut_adj_inl_inl (G : SimpleGraph V) (S : Set V) (v : Fin 3 → {x : V // x ∈ S})
    (x y : {x : V // x ∈ S}) :
    (contractThreeCut G S v).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x.1 y.1 := Iff.rfl

@[simp]
lemma contractThreeCut_adj_inl_inr (G : SimpleGraph V) (S : Set V) (v : Fin 3 → {x : V // x ∈ S})
    (x : {x : V // x ∈ S}) (u : Unit) :
    (contractThreeCut G S v).Adj (Sum.inl x) (Sum.inr u) ↔ x ∈ Set.range v := Iff.rfl

@[simp]
lemma contractThreeCut_adj_inr_inl (G : SimpleGraph V) (S : Set V) (v : Fin 3 → {x : V // x ∈ S})
    (u : Unit) (x : {x : V // x ∈ S}) :
    (contractThreeCut G S v).Adj (Sum.inr u) (Sum.inl x) ↔ x ∈ Set.range v := Iff.rfl

lemma contractThreeCut_adj_inr_inr (G : SimpleGraph V) (S : Set V) (v : Fin 3 → {x : V // x ∈ S})
    (u w : Unit) : ¬ (contractThreeCut G S v).Adj (Sum.inr u) (Sum.inr w) := id

private lemma four_le_ncard_of_not_isAcyclic_induce_of_triangleFree [Finite V]
    {G : SimpleGraph V} (htri : ∀ C : SimpleCycle G, C.length ≠ 3) {S : Set V}
    (hS : ¬ (G.induce S).IsAcyclic) : 4 ≤ S.ncard := by
  classical
  have : Fintype S := Fintype.ofFinite S
  rw [IsAcyclic] at hS
  push Not at hS
  obtain ⟨u, c, hc⟩ := hS
  let C₀ : SimpleCycle (G.induce S) := SimpleCycle.ofWalk c hc
  have h3 : 3 ≤ C₀.length := C₀.three_le_length
  have hne3 : (SimpleCycle.ofWalk (c.map (Embedding.induce S).toHom)
      (hc.map Subtype.val_injective)).length ≠ 3 := htri _
  have hlen : (SimpleCycle.ofWalk (c.map (Embedding.induce S).toHom)
      (hc.map Subtype.val_injective)).length = C₀.length := by
    rw [SimpleCycle.length_ofWalk, SimpleCycle.length_ofWalk, Walk.length_map]
  have hle : C₀.length ≤ Fintype.card S := C₀.length_le_card
  have hcard : Fintype.card S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  omega

private lemma side_injective_of_threeCut [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h3 : IsCyclicallyEdgeConnected G 3) {T : Set V} (hT2 : 2 ≤ T.ncard)
    {w : Fin 3 → {x : V // x ∈ T}} {u : Fin 3 → {x : V // x ∈ Tᶜ}}
    (hadj : ∀ i : Fin 3, G.Adj (w i).1 (u i).1)
    (hcut : edgeCut G T = {e | ∃ i : Fin 3, e = s((w i).1, (u i).1)})
    (hedges : ∀ i j : Fin 3, i ≠ j → s((w i).1, (u i).1) ≠ s((w j).1, (u j).1)) :
    Function.Injective w := by
  intro i j hij; by_contra hne
  have hne_u : (u i).1 ≠ (u j).1 := fun hu ↦
    hedges i j hne (by rw [congrArg Subtype.val hij, hu])
  let x : V := (w i).1; have hxT : x ∈ T := (w i).2; let T' : Set V := T \ {x}
  have hT'_pos : 0 < T'.ncard := by
    have hcard := Set.ncard_sdiff_singleton_add_one hxT (Set.toFinite T)
    change T'.ncard + 1 = T.ncard at hcard; omega
  have hcut_ge : 3 ≤ (edgeCut G T').ncard :=
    hG.three_le_ncard_edgeCut_of_isCyclicallyEdgeConnected_three h3
      ((Set.ncard_pos (Set.toFinite T')).mp hT'_pos) ⟨x, fun h ↦ h.2 rfl⟩
  let fi : Sym2 V := s(x, (u i).1); let fj : Sym2 V := s(x, (u j).1)
  have hxwj : x = (w j).1 := congrArg Subtype.val hij
  have hfi_cut : fi ∈ edgeCut G T := ⟨hadj i, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hxT, (u i).2⟩)⟩
  have hfj_cut : fj ∈ edgeCut G T :=
    ⟨by simpa [fj, hxwj] using hadj j, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hxT, (u j).2⟩)⟩
  have hfij : fi ≠ fj := by simpa [fi, fj, x, hxwj] using hedges i j hne
  have hcut_sub : edgeCut G T' ⊆
      (edgeCut G T \ {fi, fj}) ∪ (fun y ↦ s(x, y)) '' (G.neighborSet x \ {(u i).1, (u j).1}) := by
    have hstep : ∀ p q : V, G.Adj p q → p ∈ T' → q ∉ T' →
        s(p, q) ∈ (edgeCut G T \ {fi, fj}) ∪
          (fun y ↦ s(x, y)) '' (G.neighborSet x \ {(u i).1, (u j).1}) := fun p q hpq hp hq ↦ by
      by_cases hqx : q = x
      · subst hqx; refine Or.inr ⟨p, ⟨hpq.symm, ?_⟩, Sym2.eq_swap⟩
        rintro (rfl | rfl) <;> exact (u _).2 hp.1
      · have hqT : q ∉ T := fun hqT ↦ hq ⟨hqT, hqx⟩
        refine Or.inl ⟨⟨hpq, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hp.1, hqT⟩)⟩, ?_⟩
        rintro (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hp.2 rfl
        · exact hqT hxT
        · exact hp.2 rfl
        · exact hqT hxT
    intro e he; induction e using Sym2.inductionOn with
    | _ a b =>
      rcases Sym2.crosses_mk_iff.mp he.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact hstep a b he.1 ha hb
      · rw [Sym2.eq_swap]; exact hstep b a he.1.symm hb ha
  have h1 : (edgeCut G T \ {fi, fj}).ncard = 1 := by
    have hsub2 : ({fi, fj} : Set (Sym2 V)) ⊆ edgeCut G T := by rintro e (rfl | rfl) <;> assumption
    have hcard_f : ({fi, fj} : Set (Sym2 V)).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simpa using hfij), Set.ncard_singleton]
    have hcut_3 : (edgeCut G T).ncard = 3 := by
      have himg : edgeCut G T = Set.range (fun k : Fin 3 ↦ s((w k).1, (u k).1)) := by
        rw [hcut]; ext e; simp [eq_comm]
      rw [himg, Set.ncard_range_of_injective fun a b h ↦ by by_contra hab; exact hedges a b hab h]
      exact Nat.card_fin 3
    have := Set.ncard_sdiff_add_ncard_of_subset hsub2 (Set.toFinite _); omega
  have h2 : ((fun y ↦ s(x, y)) '' (G.neighborSet x \ {(u i).1, (u j).1})).ncard ≤ 1 := by
    have hle := Set.ncard_image_le (Set.toFinite (G.neighborSet x \ {(u i).1, (u j).1}))
      (f := fun y ↦ s(x, y))
    have hsub_u : ({(u i).1, (u j).1} : Set V) ⊆ G.neighborSet x := by
      rintro y (rfl | rfl)
      · exact hadj i
      · simpa [hxwj] using hadj j
    have hcard_u : ({(u i).1, (u j).1} : Set V).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simpa using hne_u), Set.ncard_singleton]
    have := Set.ncard_sdiff_add_ncard_of_subset hsub_u (hG.neighborSet_finite x)
    have := hG.ncard_neighborSet x; omega
  have := (Set.ncard_le_ncard hcut_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _); omega

/-- In a finite cyclically 3-edge-connected cubic graph, any 3-edge-cut with at least 2 vertices on
each side has 6 pairwise distinct endpoints. -/
theorem IsCubic.exists_threeCut_endpoints [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h3 : IsCyclicallyEdgeConnected G 3) {S : Set V} (hS2 : 2 ≤ S.ncard) (hSc2 : 2 ≤ Sᶜ.ncard)
    (hcut : (edgeCut G S).ncard = 3) :
    ∃ (v' : Fin 3 → {x : V // x ∈ S}) (v'' : Fin 3 → {x : V // x ∈ Sᶜ}),
      Function.Injective v' ∧ Function.Injective v'' ∧
      (∀ i : Fin 3, G.Adj (v' i).1 (v'' i).1) ∧
      edgeCut G S = {e | ∃ i : Fin 3, e = s((v' i).1, (v'' i).1)} := by
  obtain ⟨e₀, e₁, e₂, h01, h02, h12, hcut_eq⟩ := Set.ncard_eq_three.mp hcut
  let ef : Fin 3 → Sym2 V := ![e₀, e₁, e₂]
  have hef_inj : Function.Injective ef := fun i j h ↦ by
    dsimp only [ef] at h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h h01
      | exact absurd h h02
      | exact absurd h.symm h01
      | exact absurd h h12
      | exact absurd h.symm h02
      | exact absurd h.symm h12
  have hex_end : ∀ i : Fin 3, ∃ (x : {z : V // z ∈ S}) (y : {z : V // z ∈ Sᶜ}),
      G.Adj x.1 y.1 ∧ ef i = s(x.1, y.1) := fun i ↦ by
    have hmem : ef i ∈ edgeCut G S := by rw [hcut_eq]; fin_cases i <;> simp [ef]
    obtain ⟨hadj, hcr⟩ := (mem_edgeCut_iff G S (ef i)).mp hmem
    induction h : ef i using Sym2.inductionOn with
    | _ a b =>
      rw [h] at hadj hcr
      rcases Sym2.crosses_mk_iff.mp hcr with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hadj, rfl⟩
      · exact ⟨⟨b, hb⟩, ⟨a, ha⟩, hadj.symm, Sym2.eq_swap⟩
  choose v' v'' hadj hef_eq using hex_end
  have hcut_range : edgeCut G S = {e | ∃ i : Fin 3, e = s((v' i).1, (v'' i).1)} := by
    ext e; rw [hcut_eq]; refine ⟨fun he ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases he with rfl | rfl | rfl
      · exact ⟨0, hef_eq 0⟩
      · exact ⟨1, hef_eq 1⟩
      · exact ⟨2, hef_eq 2⟩
    · rw [hi, ← hef_eq i]; fin_cases i <;> simp [ef]
  have hedges : ∀ i j : Fin 3, i ≠ j → s((v' i).1, (v'' i).1) ≠ s((v' j).1, (v'' j).1) :=
    fun i j hij h ↦ hij (hef_inj ((hef_eq i).trans (h.trans (hef_eq j).symm)))
  refine ⟨v', v'', side_injective_of_threeCut hG h3 hS2 hadj hcut_range hedges, ?_, hadj,
    hcut_range⟩
  let u' : Fin 3 → {x : V // x ∈ Sᶜᶜ} := fun i ↦ ⟨(v' i).1, not_not.mpr (v' i).2⟩
  have hcut_c : edgeCut G Sᶜ = {e | ∃ i : Fin 3, e = s((v'' i).1, (u' i).1)} := by
    rw [edgeCut_compl, hcut_range]; ext e; simp [u', Sym2.eq_swap]
  exact side_injective_of_threeCut hG h3 hSc2 (fun i ↦ (hadj i).symm) hcut_c
    (fun i j hij h ↦ hedges i j hij (by simpa [u', Sym2.eq_swap] using h))

private lemma triangle_of_three_adj_isCycle {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp, by simp [hab.ne.symm, hbc.ne, hca.ne]⟩
  simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hab.ne h'.1) (fun h' ↦ hca.ne h'.1.symm),
    fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hca.ne h'.1.symm) (fun h' ↦ hbc.ne h'.2)⟩,
    fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hbc.ne h'.1) (fun h' ↦ hab.ne h'.1.symm)⟩

lemma triangle_exists_three_vertices {G : SimpleGraph V} {T : SimpleCycle G}
    (hT : T.length = 3) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      (∀ e, e ∈ T.edges ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a)) ∧
        cycleVerts T = {a, b, c} := by
  classical
  obtain ⟨v₀, w, hw, rfl⟩ := T.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hT
  cases w with
  | nil => simp at hT
  | @cons _ b _ hab q =>
    cases q with
    | nil => simp at hT
    | @cons _ c _ hbc r =>
      cases r with
      | nil => simp at hT
      | @cons _ _ _ hca s =>
        cases s with
        | nil =>
          have he : ∀ e, e ∈ (SimpleCycle.ofWalk
              (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))) hw).edges ↔
              e = s(v₀, b) ∨ e = s(b, c) ∨ e = s(c, v₀) := fun e ↦ by
            simp [SimpleCycle.mem_edges_ofWalk_iff]
          have hv : (cycleVerts (SimpleCycle.ofWalk
              (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))) hw)) =
              {v₀, b, c} := by
            ext v
            simp only [mem_cycleVerts_iff, he, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine ⟨?_, ?_⟩
            · rintro ⟨e, rfl | rfl | rfl, hve⟩ <;> simp only [Sym2.mem_iff] at hve <;> tauto
            · rintro (h | h | h)
              · rw [h]; exact ⟨s(v₀, b), Or.inl rfl, Sym2.mem_mk_left v₀ b⟩
              · rw [h]; exact ⟨s(v₀, b), Or.inl rfl, Sym2.mem_mk_right v₀ b⟩
              · rw [h]; exact ⟨s(b, c), Or.inr (Or.inl rfl), Sym2.mem_mk_right b c⟩
          exact ⟨v₀, b, c, hab, hbc, hca, he, hv⟩
        | cons _ _ => simp at hT

lemma triangle_all_edges_adj {G : SimpleGraph V} {T : SimpleCycle G}
    (hT : T.length = 3) {w'' : Fin 3 → {x : V // x ∈ cycleVerts T}}
    (hw''_inj : Function.Injective w'') :
    (∀ i j : Fin 3, i ≠ j → G.Adj (w'' i).1 (w'' j).1) ∧
      (∀ i j : Fin 3, i ≠ j → s((w'' i).1, (w'' j).1) ∈ T.edges) := by
  obtain ⟨a, b, c, hab, hbc, hca, hT_edges, hT_verts⟩ := triangle_exists_three_vertices hT
  have hboth : ∀ i j : Fin 3, i ≠ j →
      G.Adj (w'' i).1 (w'' j).1 ∧ s((w'' i).1, (w'' j).1) ∈ T.edges := fun i j hij ↦ by
    have hmem : ∀ k : Fin 3, (w'' k).1 = a ∨ (w'' k).1 = b ∨ (w'' k).1 = c := fun k ↦ by
      have hk : (w'' k).1 ∈ ({a, b, c} : Set V) := hT_verts ▸ (w'' k).2; simpa using hk
    have hne : (w'' i).1 ≠ (w'' j).1 := fun h ↦ hij (hw''_inj (Subtype.ext h))
    rw [hT_edges]
    rcases hmem i with hi | hi | hi <;> rcases hmem j with hj | hj | hj <;> rw [hi, hj] at hne ⊢
    · exact (hne rfl).elim
    · exact ⟨hab, Or.inl rfl⟩
    · exact ⟨hca.symm, Or.inr (Or.inr Sym2.eq_swap)⟩
    · exact ⟨hab.symm, Or.inl Sym2.eq_swap⟩
    · exact (hne rfl).elim
    · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
    · exact ⟨hca, Or.inr (Or.inr rfl)⟩
    · exact ⟨hbc.symm, Or.inr (Or.inl Sym2.eq_swap)⟩
    · exact (hne rfl).elim
  exact ⟨fun i j h ↦ (hboth i j h).1, fun i j h ↦ (hboth i j h).2⟩

/-- In a finite cyclically 3-edge-connected cubic graph on at least 6 vertices, any triangle defines
a cyclic 3-edge-cut isolating the triangle with 3 distinct external neighbors. -/
theorem IsCubic.exists_triangle_threeCut_endpoints [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h3 : IsCyclicallyEdgeConnected G 3) (h6 : 6 ≤ Fintype.card V)
    {T : SimpleCycle G} (hT : T.length = 3) :
    ∃ (v' : Fin 3 → {x : V // x ∈ (cycleVerts T)ᶜ}) (v'' : Fin 3 → {x : V // x ∈ cycleVerts T}),
      Function.Injective v' ∧ Function.Injective v'' ∧ Function.Surjective v'' ∧
      (∀ i j : Fin 3, i ≠ j → G.Adj (v'' i).1 (v'' j).1) ∧
      (∀ i : Fin 3, G.Adj (v' i).1 (v'' i).1) ∧
      edgeCut G (cycleVerts T)ᶜ = {e | ∃ i : Fin 3, e = s((v' i).1, (v'' i).1)} ∧
      (∀ i : Fin 3, G.neighborSet (v'' i).1 = {(v'' (i + 1)).1, (v'' (i + 2)).1, (v' i).1}) := by
  classical
  obtain ⟨a, b, c, hab, hbc, hca, _, hTverts⟩ := triangle_exists_three_vertices hT
  have hT_card : (cycleVerts T).ncard = 3 := by
    rw [hTverts, Set.ncard_insert_of_notMem (by simp [hab.ne, hca.ne.symm]),
      Set.ncard_insert_of_notMem (by simp [hbc.ne]), Set.ncard_singleton]
  have hsum : (cycleVerts T).ncard + (cycleVerts T)ᶜ.ncard = Fintype.card V := by
    rw [Set.ncard_eq_toFinset_card' (cycleVerts T), Set.ncard_eq_toFinset_card' (cycleVerts T)ᶜ,
      Set.toFinset_compl]
    exact Finset.card_add_card_compl (cycleVerts T).toFinset
  have hTc_ge : 3 ≤ (cycleVerts T)ᶜ.ncard := by omega
  have hE_ge : 3 ≤ (G.induce (cycleVerts T)).edgeSet.ncard := by
    have hle := Set.ncard_le_ncard (s := (T.edges : Set (Sym2 V)))
      (t := Sym2.map Subtype.val '' (G.induce (cycleVerts T)).edgeSet) fun e he ↦ by
        induction e using Sym2.inductionOn with
        | _ x y => exact ⟨s(⟨x, ⟨s(x, y), he, Sym2.mem_mk_left x y⟩⟩,
            ⟨y, ⟨s(x, y), he, Sym2.mem_mk_right x y⟩⟩), T.edges_subset_edgeSet he, rfl⟩
    rw [Set.ncard_coe_finset, Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective)] at hle
    change T.length ≤ _ at hle; omega
  have hdeg := hG.sum_degree_induce_add_edgeCut (cycleVerts T)
  have hcut_le : (edgeCut G (cycleVerts T)ᶜ).ncard ≤ 3 := by rw [edgeCut_compl]; omega
  have hna_Tc : ¬ (G.induce (cycleVerts T)ᶜ).IsAcyclic :=
    hG.not_isAcyclic_induce_of_three_le_card_edgeCut_le_three hTc_ge hcut_le
  have hna_T : ¬ (G.induce (cycleVerts T)).IsAcyclic := fun ha ↦ by
    have hab' : (G.induce (cycleVerts T)).Adj
        ⟨a, by rw [hTverts]; simp⟩ ⟨b, by rw [hTverts]; simp⟩ := hab
    have hbc' : (G.induce (cycleVerts T)).Adj
        ⟨b, by rw [hTverts]; simp⟩ ⟨c, by rw [hTverts]; simp⟩ := hbc
    have hca' : (G.induce (cycleVerts T)).Adj
        ⟨c, by rw [hTverts]; simp⟩ ⟨a, by rw [hTverts]; simp⟩ := hca
    exact ha _ (triangle_of_three_adj_isCycle hab' hbc' hca')
  have hcut_ge : 3 ≤ (edgeCut G (cycleVerts T)ᶜ).ncard :=
    h3.le_ncard_edgeCut_of_isCyclicEdgeCut ⟨hna_Tc, by rw [compl_compl]; exact hna_T⟩
  have hcut_eq : (edgeCut G (cycleVerts T)ᶜ).ncard = 3 := by
    rw [edgeCut_compl] at hcut_ge hcut_le ⊢; omega
  have hTcc_card : (cycleVerts T)ᶜᶜ.ncard = 3 := by rw [compl_compl, hT_card]
  obtain ⟨v', v'', hv'_inj, hv''_inj, hadj, hcut_range⟩ :=
    hG.exists_threeCut_endpoints h3 (by omega : 2 ≤ (cycleVerts T)ᶜ.ncard) (by omega) hcut_eq
  let w'' : Fin 3 → {x : V // x ∈ cycleVerts T} := fun i ↦ ⟨(v'' i).1, not_not.mp (v'' i).2⟩
  have hw''_inj : Function.Injective w'' := fun i j hij ↦
    hv''_inj (Subtype.ext (congrArg (fun x : {z : V // z ∈ cycleVerts T} ↦ x.1) hij))
  have hcard_T : Fintype.card (cycleVerts T) = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hT_card]
  have hw''_surj : Function.Surjective w'' :=
    (Fintype.bijective_iff_injective_and_card w'').mpr ⟨hw''_inj, by rw [hcard_T, Fintype.card_fin]⟩
      |>.2
  have ht_adj := (triangle_all_edges_adj hT hw''_inj).1
  refine ⟨v', w'', hv'_inj, hw''_inj, hw''_surj, ht_adj, hadj, hcut_range, fun i ↦ ?_⟩
  have hi1 : i ≠ i + 1 := by fin_cases i <;> decide
  have hi2 : i ≠ i + 2 := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hsub : ({(w'' (i + 1)).1, (w'' (i + 2)).1, (v' i).1} : Set V) ⊆
      G.neighborSet (w'' i).1 := by
    rintro z (rfl | rfl | rfl)
    · exact ht_adj i (i + 1) hi1
    · exact ht_adj i (i + 2) hi2
    · exact (hadj i).symm
  have hne_1 : (w'' (i + 1)).1 ≠ (w'' (i + 2)).1 := fun h ↦ h12 (hw''_inj (Subtype.ext h))
  have hne_1v : (w'' (i + 1)).1 ≠ (v' i).1 := fun h ↦ (v' i).2 (h ▸ (w'' (i + 1)).2)
  have hne_2v : (w'' (i + 2)).1 ≠ (v' i).1 := fun h ↦ (v' i).2 (h ▸ (w'' (i + 2)).2)
  have h3_set : ({(w'' (i + 1)).1, (w'' (i + 2)).1, (v' i).1} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne_1, hne_1v]),
      Set.ncard_insert_of_notMem (by simp [hne_2v]), Set.ncard_singleton]
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [h3_set, hG.ncard_neighborSet])
    (hG.neighborSet_finite _)).symm

end ContractThreeCut

/-! ### 2. Properties of the 3-Cut Contraction -/

section ContractThreeCutProperties

variable {V : Type*}

private lemma unique_cut_neighbor_of_threeCut {G : SimpleGraph V} {S : Set V}
    {v' : Fin 3 → {x : V // x ∈ S}} {v'' : Fin 3 → {x : V // x ∈ Sᶜ}}
    (hv'_inj : Function.Injective v')
    (hcut : edgeCut G S = {e | ∃ i : Fin 3, e = s((v' i).1, (v'' i).1)})
    {i : Fin 3} {y : V} (hy : y ∈ Sᶜ) (hadj : G.Adj (v' i).1 y) : y = (v'' i).1 := by
  have he : s((v' i).1, y) ∈ edgeCut G S :=
    ⟨hadj, Sym2.crosses_mk_iff.mpr (Or.inl ⟨(v' i).2, hy⟩)⟩
  rw [hcut] at he
  obtain ⟨j, hj⟩ := he
  rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : j = i := (hv'_inj (Subtype.ext h1)).symm
    rw [h2, this]
  · exact ((v'' j).2 (h1 ▸ (v' i).2)).elim

private lemma no_cut_neighbor_of_notMem_range {G : SimpleGraph V} {S : Set V}
    {v' : Fin 3 → {x : V // x ∈ S}} {v'' : Fin 3 → {x : V // x ∈ Sᶜ}}
    (hcut : edgeCut G S = {e | ∃ i : Fin 3, e = s((v' i).1, (v'' i).1)})
    {x : {z : V // z ∈ S}} (hx : x ∉ Set.range v') {y : V} (hadj : G.Adj x.1 y) : y ∈ S := by
  by_contra hy
  have he : s(x.1, y) ∈ edgeCut G S := ⟨hadj, Sym2.crosses_mk_iff.mpr (Or.inl ⟨x.2, hy⟩)⟩
  rw [hcut] at he
  obtain ⟨j, hj⟩ := he
  rcases Sym2.eq_iff.mp hj with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hx ⟨j, Subtype.ext h1.symm⟩
  · exact (v'' j).2 (h1 ▸ x.2)

/-- Contracting one side of a 3-edge-cut preserves cubicity. -/
theorem IsCubic.contractThreeCut_isCubic {G : SimpleGraph V} (hG : IsCubic G) {S : Set V}
    {v' : Fin 3 → {x : V // x ∈ S}} {v'' : Fin 3 → {x : V // x ∈ Sᶜ}}
    (hv'_inj : Function.Injective v') (hadj : ∀ i : Fin 3, G.Adj (v' i).1 (v'' i).1)
    (hcut : edgeCut G S = {e | ∃ i : Fin 3, e = s((v' i).1, (v'' i).1)}) :
    IsCubic (contractThreeCut G S v') := by
  classical
  let G' := contractThreeCut G S v'
  rw [isCubic_iff]
  rintro (x | ⟨⟩)
  · by_cases hx : x ∈ Set.range v'
    · obtain ⟨i, rfl⟩ := hx
      let e : G'.neighborSet (Sum.inl (v' i)) ≃ G.neighborSet (v' i).1 :=
        { toFun := fun z ↦ match z with
            | ⟨Sum.inl y, hy⟩ => ⟨y.1, hy⟩
            | ⟨Sum.inr (), _⟩ => ⟨(v'' i).1, hadj i⟩
          invFun := fun y ↦ if hyS : y.1 ∈ S then ⟨Sum.inl ⟨y.1, hyS⟩, y.2⟩
            else ⟨Sum.inr (), ⟨i, rfl⟩⟩
          left_inv := fun ⟨z, hz⟩ ↦ by
            rcases z with y | ⟨⟩
            · simp [y.2]
            · have hn : (v'' i).1 ∉ S := (v'' i).2
              simp [hn]
          right_inv := fun ⟨y, hy⟩ ↦ by
            dsimp
            split_ifs with hyS
            · rfl
            · exact Subtype.ext (unique_cut_neighbor_of_threeCut hv'_inj hcut hyS hy).symm }
      rw [← ENat.card_coe_set_eq, ENat.card_congr e, ENat.card_coe_set_eq]
      exact hG (v' i).1
    · let e : G'.neighborSet (Sum.inl x) ≃ G.neighborSet x.1 :=
        { toFun := fun z ↦ by
            rcases z with ⟨y | ⟨⟩, hz⟩
            · exact ⟨y.1, hz⟩
            · exact (hx hz).elim
          invFun := fun y ↦
            ⟨Sum.inl ⟨y.1, no_cut_neighbor_of_notMem_range hcut hx y.2⟩, y.2⟩
          left_inv := fun ⟨z, hz⟩ ↦ by
            rcases z with y | ⟨⟩
            · rfl
            · exact (hx hz).elim
          right_inv := fun ⟨y, hy⟩ ↦ rfl }
      rw [← ENat.card_coe_set_eq, ENat.card_congr e, ENat.card_coe_set_eq]
      exact hG x.1
  · have hset : G'.neighborSet (Sum.inr ()) = (Sum.inl ∘ v') '' Set.univ := by
      ext z
      rcases z with y | ⟨⟩
      · simp [G']
      · simp [G']
    rw [hset, (Sum.inl_injective.comp hv'_inj).encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card]
    rfl

/-- Contracting one side of a 3-edge-cut in a finite cyclically 3-edge-connected cubic graph
yields a cyclically 3-edge-connected cubic graph. -/
theorem IsCubic.isCyclicallyEdgeConnected_three_contractThreeCut [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h3 : IsCyclicallyEdgeConnected G 3) {S : Set V}
    [Fintype ({x : V // x ∈ S} ⊕ Unit)]
    {v' : Fin 3 → {x : V // x ∈ S}} {v'' : Fin 3 → {x : V // x ∈ Sᶜ}}
    (hv'_inj : Function.Injective v') (hadj : ∀ i : Fin 3, G.Adj (v' i).1 (v'' i).1)
    (hcut : edgeCut G S = {e | ∃ i : Fin 3, e = s((v' i).1, (v'' i).1)}) :
    IsCyclicallyEdgeConnected (contractThreeCut G S v') 3 := by
  classical
  let G' := contractThreeCut G S v'
  have hG' : IsCubic G' := hG.contractThreeCut_isCubic hv'_inj hadj hcut
  rw [hG'.isCyclicallyEdgeConnected_three_iff]
  intro T hT
  wlog hinr : Sum.inr () ∉ T
  · rw [← edgeCut_compl]
    exact this hG h3 hv'_inj hadj hcut hG' Tᶜ hT.compl (by simpa using hinr)
  have hTne : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := hT.1
    rw [h] at h1
    exact h1 fun {u} _ _ ↦ u.2
  let T₀ : Set V := {z : V | ∃ hz : z ∈ S, Sum.inl ⟨z, hz⟩ ∈ T}
  have hT₀ne : T₀.Nonempty := by
    obtain ⟨z, hz⟩ := hTne
    rcases z with x | ⟨⟩
    · exact ⟨x.1, x.2, hz⟩
    · exact (hinr hz).elim
  have hT₀cne : T₀ᶜ.Nonempty := ⟨(v'' 0).1, fun ⟨h, _⟩ ↦ (v'' 0).2 h⟩
  have h3G : 3 ≤ (edgeCut G T₀).ncard :=
    hG.three_le_ncard_edgeCut_of_isCyclicallyEdgeConnected_three h3 hT₀ne hT₀cne
  let π : V → {x : V // x ∈ S} ⊕ Unit := fun z ↦
    if hz : z ∈ S then Sum.inl ⟨z, hz⟩ else Sum.inr ()
  have hmap_sub : Sym2.map π '' edgeCut G T₀ ⊆ edgeCut G' T := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : G.Adj a b := he.1
      have hstep : ∀ p q : V, G.Adj p q → p ∈ T₀ → q ∉ T₀ →
          s(π p, π q) ∈ edgeCut G' T := fun p q hpq ⟨hpS, hpT⟩ hqT₀ ↦ by
        simp only [π, hpS, ↓reduceDIte]
        by_cases hqS : q ∈ S
        · simp only [hqS, ↓reduceDIte]
          exact ⟨hpq, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hpT, fun h ↦ hqT₀ ⟨hqS, h⟩⟩)⟩
        · simp only [hqS, ↓reduceDIte]
          have he_cut : s(p, q) ∈ edgeCut G S :=
            ⟨hpq, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hpS, hqS⟩)⟩
          rw [hcut] at he_cut
          obtain ⟨i, hi⟩ := he_cut
          have hpi : ⟨p, hpS⟩ = v' i := by
            rcases Sym2.eq_iff.mp hi with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Subtype.ext h1
            · exact ((v'' i).2 (h1 ▸ hpS)).elim
          exact ⟨⟨i, hpi.symm⟩, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hpT, hinr⟩)⟩
      rcases Sym2.crosses_mk_iff.mp he.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · simpa only [Sym2.map_mk] using hstep a b hab ha hb
      · rw [Sym2.map_mk, Sym2.eq_swap]
        exact hstep b a hab.symm hb ha
  have hinj : Set.InjOn (Sym2.map π) (edgeCut G T₀) := by
    have hstep : ∀ p₁ q₁ p₂ q₂ : V, G.Adj p₁ q₁ → G.Adj p₂ q₂ →
        p₁ ∈ T₀ → q₁ ∉ T₀ → p₂ ∈ T₀ → q₂ ∉ T₀ →
        s(π p₁, π q₁) = s(π p₂, π q₂) → s(p₁, q₁) = s(p₂, q₂) :=
      fun p₁ q₁ p₂ q₂ hpq₁ hpq₂ ⟨hp₁S, _⟩ _ ⟨hp₂S, _⟩ _ h ↦ by
        simp only [π, hp₁S, hp₂S, ↓reduceDIte] at h
        by_cases hq₁S : q₁ ∈ S <;> by_cases hq₂S : q₂ ∈ S
        · simp only [hq₁S, hq₂S, ↓reduceDIte] at h
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hp : p₁ = p₂ := congrArg Subtype.val (Sum.inl.inj h1)
            have hq : q₁ = q₂ := congrArg Subtype.val (Sum.inl.inj h2)
            rw [hp, hq]
          · have hp : p₁ = q₂ := congrArg Subtype.val (Sum.inl.inj h1)
            have hq : q₁ = p₂ := congrArg Subtype.val (Sum.inl.inj h2)
            rw [hp, hq, Sym2.eq_swap]
        · simp only [hq₁S, hq₂S, ↓reduceDIte] at h
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [cases h2; cases h1]
        · simp only [hq₁S, hq₂S, ↓reduceDIte] at h
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
        · simp only [hq₁S, hq₂S, ↓reduceDIte] at h
          have hp_eq : p₁ = p₂ := by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact congrArg Subtype.val (Sum.inl.inj h1)
            · cases h1
          subst hp_eq
          have he₁_cut : s(p₁, q₁) ∈ edgeCut G S :=
            ⟨hpq₁, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hp₁S, hq₁S⟩)⟩
          rw [hcut] at he₁_cut
          obtain ⟨i, hi⟩ := he₁_cut
          have hpi : p₁ = (v' i).1 := by
            rcases Sym2.eq_iff.mp hi with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1
            · exact ((v'' i).2 (h1 ▸ hp₁S)).elim
          have hq₁_eq : q₁ = (v'' i).1 :=
            unique_cut_neighbor_of_threeCut hv'_inj hcut hq₁S (hpi ▸ hpq₁)
          have hq₂_eq : q₂ = (v'' i).1 :=
            unique_cut_neighbor_of_threeCut hv'_inj hcut hq₂S (hpi ▸ hpq₂)
          rw [hq₁_eq, hq₂_eq]
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.inductionOn with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.inductionOn with
      | _ a₂ b₂ =>
        rcases Sym2.crosses_mk_iff.mp he₁.2 with ⟨ha₁, hb₁⟩ | ⟨hb₁, ha₁⟩ <;>
          rcases Sym2.crosses_mk_iff.mp he₂.2 with ⟨ha₂, hb₂⟩ | ⟨hb₂, ha₂⟩
        · exact hstep a₁ b₁ a₂ b₂ he₁.1 he₂.1 ha₁ hb₁ ha₂ hb₂ heq
        · rw [Sym2.eq_swap (a := a₂)]
          exact hstep a₁ b₁ b₂ a₂ he₁.1 he₂.1.symm ha₁ hb₁ hb₂ ha₂
            (by simpa [Sym2.eq_swap] using heq)
        · rw [Sym2.eq_swap (a := a₁)]
          exact hstep b₁ a₁ a₂ b₂ he₁.1.symm he₂.1 hb₁ ha₁ ha₂ hb₂
            (by simpa [Sym2.eq_swap] using heq)
        · rw [Sym2.eq_swap (a := a₁), Sym2.eq_swap (a := a₂)]
          exact hstep b₁ a₁ b₂ a₂ he₁.1.symm he₂.1.symm hb₁ ha₁ hb₂ ha₂
            (by simpa [Sym2.eq_swap] using heq)
  have hnc_img : (Sym2.map π '' edgeCut G T₀).ncard = (edgeCut G T₀).ncard :=
    Set.InjOn.ncard_image hinj
  have hle : (Sym2.map π '' edgeCut G T₀).ncard ≤ (edgeCut G' T).ncard :=
    Set.ncard_le_ncard hmap_sub (Set.toFinite _)
  omega

/-- Vertex count of `contractThreeCut G S v'` equals `S.ncard + 1`. -/
lemma card_contractThreeCut_eq [Finite V] (S : Set V) [Fintype ({x : V // x ∈ S} ⊕ Unit)] :
    Fintype.card ({x : V // x ∈ S} ⊕ Unit) = S.ncard + 1 := by
  classical
  have : Fintype S := Fintype.ofFinite S
  rw [Fintype.card_eq_nat_card, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_unique]

/-- When `Sᶜ` has at least 3 vertices, the contracted graph `contractThreeCut G S v'` has strictly
fewer vertices than `G`. -/
theorem card_contractThreeCut_lt [Fintype V] {S : Set V} [Fintype ({x : V // x ∈ S} ⊕ Unit)]
    (hSc3 : 3 ≤ Sᶜ.ncard) :
    Fintype.card ({x : V // x ∈ S} ⊕ Unit) < Fintype.card V := by
  classical
  have hsum : S.ncard + Sᶜ.ncard = Fintype.card V := by
    rw [Set.ncard_eq_toFinset_card' S, Set.ncard_eq_toFinset_card' Sᶜ, Set.toFinset_compl]
    exact Finset.card_add_card_compl S.toFinset
  rw [card_contractThreeCut_eq]
  omega

/-- If `G` is triangle-free, every triangle in `contractThreeCut G S v'` contains `Sum.inr ()`. -/
theorem contractThreeCut_triangle_mem_inr_of_triangleFree {G : SimpleGraph V}
    (htri : ∀ C : SimpleCycle G, C.length ≠ 3) {S : Set V} (v' : Fin 3 → {x : V // x ∈ S})
    {T : SimpleCycle (contractThreeCut G S v')} (hT : T.length = 3) :
    Sum.inr () ∈ cycleVerts T := by
  classical
  by_contra hnot
  obtain ⟨a, b, c, hab, hbc, hca, _, hTv⟩ := triangle_exists_three_vertices hT
  have ha : a ∈ cycleVerts T := by rw [hTv]; simp
  have hb : b ∈ cycleVerts T := by rw [hTv]; simp
  have hc : c ∈ cycleVerts T := by rw [hTv]; simp
  rcases a with x | ⟨⟩
  · rcases b with y | ⟨⟩
    · rcases c with z | ⟨⟩
      · have habG : G.Adj x.1 y.1 := hab
        have hbcG : G.Adj y.1 z.1 := hbc
        have hcaG : G.Adj z.1 x.1 := hca
        exact htri (SimpleCycle.ofWalk (Walk.cons habG (Walk.cons hbcG (Walk.cons hcaG Walk.nil)))
          (triangle_of_three_adj_isCycle habG hbcG hcaG)) (by simp [SimpleCycle.length_ofWalk])
      · exact hnot hc
    · exact hnot hb
  · exact hnot ha

/-- If `G` is triangle-free, `contractThreeCut G S v'` cannot admit two pairwise vertex-disjoint
triangles. -/
theorem contractThreeCut_not_two_disjoint_triangles_of_triangleFree [Finite V]
    {G : SimpleGraph V} (htri : ∀ C : SimpleCycle G, C.length ≠ 3) {S : Set V}
    (v' : Fin 3 → {x : V // x ∈ S}) :
    ¬ (2 ≤ {T : SimpleCycle (contractThreeCut G S v') | T.length = 3}.ncard ∧
      ({T : SimpleCycle (contractThreeCut G S v') | T.length = 3}.Pairwise
        fun T₁ T₂ ↦ Disjoint (cycleVerts T₁) (cycleVerts T₂))) := by
  classical
  rintro ⟨h2, hdisj⟩
  have : Fintype {x : V // x ∈ S} := Fintype.ofFinite _
  have : Finite ({x : V // x ∈ S} ⊕ Unit) := Finite.of_fintype _
  have : Finite (SimpleCycle (contractThreeCut G S v')) := inferInstance
  obtain ⟨T₁, T₂, hT₁, hT₂, hne⟩ :=
    (Set.one_lt_ncard_iff (s := {T : SimpleCycle (contractThreeCut G S v') | T.length = 3})
      (Set.toFinite _)).mp (by omega)
  exact Set.disjoint_left.mp (hdisj hT₁ hT₂ hne)
    (contractThreeCut_triangle_mem_inr_of_triangleFree htri v' hT₁)
    (contractThreeCut_triangle_mem_inr_of_triangleFree htri v' hT₂)

/-- If `G` is cubic and triangle-free and `G[S]` contains a circuit, then `contractThreeCut G S v'`
has at least 6 vertices. -/
theorem IsCubic.six_le_card_contractThreeCut_of_triangleFree [Finite V] {G : SimpleGraph V}
    (hG : IsCubic G) (htri : ∀ C : SimpleCycle G, C.length ≠ 3) {S : Set V}
    [Fintype ({x : V // x ∈ S} ⊕ Unit)]
    (hS : ¬ (G.induce S).IsAcyclic) {v' : Fin 3 → {x : V // x ∈ S}}
    {v'' : Fin 3 → {x : V // x ∈ Sᶜ}} (hv'_inj : Function.Injective v')
    (hadj : ∀ i : Fin 3, G.Adj (v' i).1 (v'' i).1)
    (hcut : edgeCut G S = {e | ∃ i : Fin 3, e = s((v' i).1, (v'' i).1)}) :
    6 ≤ Fintype.card ({x : V // x ∈ S} ⊕ Unit) := by
  have h4 := four_le_ncard_of_not_isAcyclic_induce_of_triangleFree htri hS
  have heven : Even (Fintype.card ({x : V // x ∈ S} ⊕ Unit)) :=
    (hG.contractThreeCut_isCubic hv'_inj hadj hcut).even_card
  rw [card_contractThreeCut_eq] at heven ⊢
  obtain ⟨k, hk⟩ := heven
  omega

end ContractThreeCutProperties

end Papers.arxiv_2309_06944
