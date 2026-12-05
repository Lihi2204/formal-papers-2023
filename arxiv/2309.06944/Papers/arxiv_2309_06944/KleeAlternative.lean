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

public import Papers.arxiv_2309_06944.BaseCases
public import Papers.arxiv_2309_06944.EdgeReduceOps
public import Papers.arxiv_2309_06944.KleeLadders

import Mathlib.Tactic.FinCases

/-!
# Klee-Alternative and Petersen Characterization for Edge-Reductions

This module proves the Klee-alternative for single edge-reductions in Section 3 of
`arXiv:2309.06944` (*Three-cuts are a charm: acyclicity in 3-connected cubic graphs*): in any
finite cubic cyclically 5-edge-connected graph not isomorphic to the Petersen graph, at least one
of the two edge-reductions `edgeReduce G u v α β γ δ` and `edgeReduce G u v α δ γ β` across an
edge `uv` is not a Klee-graph.

## Main declarations
- `edgeReduce_alt_not_isKleeGraph`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (lines 445–456): `edgeReduce_alt_not_isKleeGraph`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Neighborhood, Cycle, and Isomorphism Helpers -/

section KleeAltHelpers

variable {V W : Type*}

private lemma three_ne_of_neighborSet {G : SimpleGraph V} (hG : IsCubic G) {u a b c : V}
    (hN : G.neighborSet u = {a, b, c}) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hnc := hG.ncard_neighborSet u; rw [hN] at hnc
  have h2 : ∀ x y : V, ({x, y} : Set V).ncard ≤ 2 := fun x y ↦ by
    by_cases h : x = y
    · subst h; rw [Set.pair_eq_singleton, Set.ncard_singleton]; omega
    · rw [Set.ncard_pair h]
  refine ⟨fun hab ↦ ?_, fun hac ↦ ?_, fun hbc ↦ ?_⟩
  · subst hab; have := h2 a c
    rw [show ({a, a, c} : Set V) = {a, c} by ext z; simp] at hnc; omega
  · subst hac; have := h2 a b
    rw [show ({a, b, a} : Set V) = {a, b} by ext z; simp [or_comm]] at hnc; omega
  · subst hbc; have := h2 a b
    rw [show ({a, b, b} : Set V) = {a, b} by ext z; simp] at hnc; omega

private lemma triple_swap_23 {α : Type*} (a b c : α) : ({a, b, c} : Set α) = {a, c, b} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl),
    fun h ↦ h.elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)⟩

private lemma triple_swap_12 {α : Type*} (a b c : α) : ({a, b, c} : Set α) = {b, a, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (Or.inr ∘ Or.inl) fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr),
    fun h ↦ h.elim (Or.inr ∘ Or.inl) fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr)⟩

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
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.neighborSet u = {a, b, c} := by
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (hG.neighborSet_finite u)).symm
  · rintro t (rfl | rfl | rfl) <;> assumption
  · rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc, hG.ncard_neighborSet]

private lemma not_four_distinct_neighbors {G : SimpleGraph V} (hG : IsCubic G) {u a b c d : V}
    (hua : G.Adj u a) (hub : G.Adj u b) (huc : G.Adj u c) (hud : G.Adj u d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    False := by
  have hN := neighborSet_eq_triple_of_adj hG hua hub huc hab hac hbc
  have hd : d ∈ ({a, b, c} : Set V) := by rw [← hN]; exact hud
  rcases hd with rfl | rfl | rfl
  · exact had rfl
  · exact hbd rfl
  · exact hcd rfl

private lemma exists_fourCycle_of_adj_local {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ C : SimpleCycle G, C.length = 4 ∧ s(a, b) ∈ C.edges := by
  let w : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have htail : w.support.tail.Nodup := by
    simp [w, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]
  have hw : w.IsCycle := isCycle_of_tail_nodup_three_le htail (by simp [w])
  exact ⟨SimpleCycle.ofWalk w hw, by simp [w],
    (SimpleCycle.mem_edges_ofWalk_iff w hw _).mpr (by simp [w])⟩

private lemma fourCycle_contains_edge_iff {G : SimpleGraph V} {a b : V} :
    (∃ C : SimpleCycle G, C.length = 4 ∧ s(a, b) ∈ C.edges) ↔
      ∃ s t : V, a ≠ s ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b s ∧ G.Adj s t ∧ G.Adj t a := by
  refine ⟨fun ⟨C, hC4, hab⟩ ↦ ?_, fun ⟨s, t, has, hbt, hab, hbs, hst, hta⟩ ↦
    exists_fourCycle_of_adj_local hab hbs hst hta has hbt⟩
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

private noncomputable def isoOfBijHomIsCubic {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsCubic G) (hH : IsCubic H) (e : V ≃ W)
    (hmap : ∀ u v : V, G.Adj u v → H.Adj (e u) (e v)) : G ≃g H where
  toEquiv := e
  map_rel_iff' := fun {u v} ↦ ⟨fun huv ↦ by
    have hsub : e '' G.neighborSet u ⊆ H.neighborSet (e u) := by
      rintro _ ⟨x, hx, rfl⟩; exact hmap u x hx
    have hcard : (H.neighborSet (e u)).ncard ≤ (e '' G.neighborSet u).ncard := by
      rw [Set.ncard_image_of_injective _ e.injective, hG.ncard_neighborSet u,
        hH.ncard_neighborSet (e u)]
    have heq := Set.eq_of_subset_of_ncard_le hsub hcard (hH.neighborSet_finite (e u))
    obtain ⟨x, hx, hxe⟩ : e v ∈ e '' G.neighborSet u := heq ▸ huv
    exact (e.injective hxe) ▸ hx, hmap u v⟩

end KleeAltHelpers

/-! ### 2. Klee-Alternative and Petersen Characterization for `edgeReduce` -/

section KleeAlternative

variable {V : Type*}

private lemma edgeReduce_triangle_char [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {u v α β γ δ : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    {T : SimpleCycle (edgeReduce G u v α β γ δ)} (hT : T.length = 3) :
    (∃ (w : {x : V // x ≠ u ∧ x ≠ v}) (hα : α ≠ u ∧ α ≠ v) (hβ : β ≠ u ∧ β ≠ v),
      G.Adj α w.1 ∧ G.Adj β w.1 ∧ cycleVerts T = {w, ⟨α, hα⟩, ⟨β, hβ⟩}) ∨
    (∃ (w : {x : V // x ≠ u ∧ x ≠ v}) (hγ : γ ≠ u ∧ γ ≠ v) (hδ : δ ≠ u ∧ δ ≠ v),
      G.Adj γ w.1 ∧ G.Adj δ w.1 ∧ cycleVerts T = {w, ⟨γ, hγ⟩, ⟨δ, hδ⟩}) := by
  obtain ⟨⟨_, huα, huβ, huγ, huδ, hvα, hvβ, hvγ, hvδ, hαβ, hαγ, hαδ, hβγ, hβδ, hγδ⟩, _⟩ :=
    hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have hα : α ≠ u ∧ α ≠ v := ⟨huα.symm, hvα.symm⟩
  have hβ : β ≠ u ∧ β ≠ v := ⟨huβ.symm, hvβ.symm⟩
  have hγ : γ ≠ u ∧ γ ≠ v := ⟨huγ.symm, hvγ.symm⟩
  have hδ : δ ≠ u ∧ δ ≠ v := ⟨huδ.symm, hvδ.symm⟩
  obtain ⟨x, y, z, hxy, hyz, hzx, _, hTv⟩ := cycle_exists_three_vertices_of_length_three hT
  have hpair : ∀ (p q r : {x : V // x ≠ u ∧ x ≠ v}),
      (edgeReduce G u v α β γ δ).Adj p q → (edgeReduce G u v α β γ δ).Adj q r →
      (edgeReduce G u v α β γ δ).Adj r p →
      ((p.1 = α ∧ q.1 = β) ∨ (p.1 = β ∧ q.1 = α) ∨
        (p.1 = γ ∧ q.1 = δ) ∨ (p.1 = δ ∧ q.1 = γ)) →
      (∃ w : {x : V // x ≠ u ∧ x ≠ v}, G.Adj α w.1 ∧ G.Adj β w.1 ∧
        ({p, q, r} : Set _) = {w, ⟨α, hα⟩, ⟨β, hβ⟩}) ∨
      (∃ w : {x : V // x ≠ u ∧ x ≠ v}, G.Adj γ w.1 ∧ G.Adj δ w.1 ∧
        ({p, q, r} : Set _) = {w, ⟨γ, hγ⟩, ⟨δ, hδ⟩}) := by
    intro p q r hpq hqr hrp hnew
    have hrp_ne : r.1 ≠ p.1 := fun h ↦ hrp.ne (Subtype.ext h)
    have hrq_ne : r.1 ≠ q.1 := fun h ↦ hqr.ne (Subtype.ext h.symm)
    have hqr_G : ∀ {a₁ b₁ c₁ d₁ : V}, p.1 = a₁ → q.1 = b₁ →
        a₁ ≠ c₁ → a₁ ≠ d₁ → b₁ ≠ c₁ → b₁ ≠ d₁ →
        (∀ s t : {x : V // x ≠ u ∧ x ≠ v}, (edgeReduce G u v α β γ δ).Adj s t →
          G.Adj s.1 t.1 ∨ (s.1 = a₁ ∧ t.1 = b₁) ∨ (s.1 = b₁ ∧ t.1 = a₁) ∨
            (s.1 = c₁ ∧ t.1 = d₁) ∨ (s.1 = d₁ ∧ t.1 = c₁)) →
        G.Adj a₁ r.1 ∧ G.Adj b₁ r.1 := by
      intro a₁ b₁ c₁ d₁ hp hq hac had hbc hbd hsplit
      refine ⟨?_, ?_⟩
      · rcases hsplit r p hrp with hG1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hp ▸ hG1.symm
        · exact (hrp_ne (h1.trans hp.symm)).elim
        · exact (hrq_ne (h1.trans hq.symm)).elim
        · exact (had (hp.symm.trans h2)).elim
        · exact (hac (hp.symm.trans h2)).elim
      · rcases hsplit q r hqr with hG2 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hq ▸ hG2
        · exact (hrq_ne (h2.trans hq.symm)).elim
        · exact (hrp_ne (h2.trans hp.symm)).elim
        · exact (hbc (hq.symm.trans h1)).elim
        · exact (hbd (hq.symm.trans h1)).elim
    have hsplit1 : ∀ s t : {x : V // x ≠ u ∧ x ≠ v}, (edgeReduce G u v α β γ δ).Adj s t →
        G.Adj s.1 t.1 ∨ (s.1 = α ∧ t.1 = β) ∨ (s.1 = β ∧ t.1 = α) ∨
          (s.1 = γ ∧ t.1 = δ) ∨ (s.1 = δ ∧ t.1 = γ) := fun s t h ↦
      h.elim Or.inl (fun ⟨_, h'⟩ ↦ Or.inr h')
    have hsplit1' : ∀ s t : {x : V // x ≠ u ∧ x ≠ v}, (edgeReduce G u v α β γ δ).Adj s t →
        G.Adj s.1 t.1 ∨ (s.1 = β ∧ t.1 = α) ∨ (s.1 = α ∧ t.1 = β) ∨
          (s.1 = γ ∧ t.1 = δ) ∨ (s.1 = δ ∧ t.1 = γ) := fun s t h ↦
      (hsplit1 s t h).elim Or.inl fun h' ↦ Or.inr <|
        h'.elim (Or.inr ∘ Or.inl) fun h' ↦ h'.elim Or.inl (Or.inr ∘ Or.inr)
    have hsplit2 : ∀ s t : {x : V // x ≠ u ∧ x ≠ v}, (edgeReduce G u v α β γ δ).Adj s t →
        G.Adj s.1 t.1 ∨ (s.1 = γ ∧ t.1 = δ) ∨ (s.1 = δ ∧ t.1 = γ) ∨
          (s.1 = α ∧ t.1 = β) ∨ (s.1 = β ∧ t.1 = α) := fun s t h ↦
      (hsplit1 s t h).elim Or.inl fun h' ↦ Or.inr <|
        h'.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun h' ↦
          h'.elim (Or.inr ∘ Or.inr ∘ Or.inr) fun h' ↦ h'.elim Or.inl (Or.inr ∘ Or.inl)
    have hsplit2' : ∀ s t : {x : V // x ≠ u ∧ x ≠ v}, (edgeReduce G u v α β γ δ).Adj s t →
        G.Adj s.1 t.1 ∨ (s.1 = δ ∧ t.1 = γ) ∨ (s.1 = γ ∧ t.1 = δ) ∨
          (s.1 = α ∧ t.1 = β) ∨ (s.1 = β ∧ t.1 = α) := fun s t h ↦
      (hsplit2 s t h).elim Or.inl fun h' ↦ Or.inr <|
        h'.elim (Or.inr ∘ Or.inl) fun h' ↦ h'.elim Or.inl (Or.inr ∘ Or.inr)
    rcases hnew with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · obtain ⟨h1, h2⟩ := hqr_G hp hq hαγ hαδ hβγ hβδ hsplit1
      left; refine ⟨r, h1, h2, ?_⟩
      rw [show p = ⟨α, hα⟩ from Subtype.ext hp, show q = ⟨β, hβ⟩ from Subtype.ext hq]
      exact triple_rot _ _ _
    · obtain ⟨h1, h2⟩ := hqr_G hp hq hβγ hβδ hαγ hαδ hsplit1'
      left; refine ⟨r, h2, h1, ?_⟩
      rw [show p = ⟨β, hβ⟩ from Subtype.ext hp, show q = ⟨α, hα⟩ from Subtype.ext hq]
      exact (triple_rot _ _ _).trans (triple_swap_23 _ _ _)
    · obtain ⟨h1, h2⟩ := hqr_G hp hq hαγ.symm hβγ.symm hαδ.symm hβδ.symm hsplit2
      right; refine ⟨r, h1, h2, ?_⟩
      rw [show p = ⟨γ, hγ⟩ from Subtype.ext hp, show q = ⟨δ, hδ⟩ from Subtype.ext hq]
      exact triple_rot _ _ _
    · obtain ⟨h1, h2⟩ := hqr_G hp hq hαδ.symm hβδ.symm hαγ.symm hβγ.symm hsplit2'
      right; refine ⟨r, h2, h1, ?_⟩
      rw [show p = ⟨δ, hδ⟩ from Subtype.ext hp, show q = ⟨γ, hγ⟩ from Subtype.ext hq]
      exact (triple_rot _ _ _).trans (triple_swap_23 _ _ _)
  rcases id hxy with hxyG | ⟨_, hnew⟩
  · rcases id hyz with hyzG | ⟨_, hnew⟩
    · rcases id hzx with hzxG | ⟨_, hnew⟩
      · exact (hG.not_adj_of_adj_of_cyc5 h5 hxyG hyzG hzxG.symm).elim
      · rcases hpair z x y hzx hxy hyz hnew with ⟨w, h1, h2, hv⟩ | ⟨w, h1, h2, hv⟩
        · exact Or.inl ⟨w, hα, hβ, h1, h2, hTv.trans ((triple_rot _ _ _).trans hv)⟩
        · exact Or.inr ⟨w, hγ, hδ, h1, h2, hTv.trans ((triple_rot _ _ _).trans hv)⟩
    · rcases hpair y z x hyz hzx hxy hnew with ⟨w, h1, h2, hv⟩ | ⟨w, h1, h2, hv⟩
      · exact Or.inl ⟨w, hα, hβ, h1, h2,
          hTv.trans ((triple_rot _ _ _).trans ((triple_rot _ _ _).trans hv))⟩
      · exact Or.inr ⟨w, hγ, hδ, h1, h2,
          hTv.trans ((triple_rot _ _ _).trans ((triple_rot _ _ _).trans hv))⟩
  · rcases hpair x y z hxy hyz hzx hnew with ⟨w, h1, h2, hv⟩ | ⟨w, h1, h2, hv⟩
    · exact Or.inl ⟨w, hα, hβ, h1, h2, hTv.trans hv⟩
    · exact Or.inr ⟨w, hγ, hδ, h1, h2, hTv.trans hv⟩

private lemma edgeReduce_tri_fourCycle_adj [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5) {u v α β γ δ : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    (hK : IsKleeGraph (edgeReduce G u v α β γ δ))
    (h2 : {T : SimpleCycle (edgeReduce G u v α β γ δ) | T.length = 3}.ncard = 2)
    {vₗ : {x : V // x ≠ u ∧ x ≠ v}} {a b : V}
    (hαvₗ : G.Adj α vₗ.1) (hβvₗ : G.Adj β vₗ.1)
    (hNα : G.neighborSet α = {u, vₗ.1, a}) (hNβ : G.neighborSet β = {v, vₗ.1, b}) :
    G.Adj a b := by
  let H := edgeReduce G u v α β γ δ
  obtain ⟨⟨_, huα, huβ, _, _, hvα, hvβ, _, _, hαβ, hαγ, hαδ, hβγ, hβδ, _⟩,
    ⟨hna_αβ, hna_αγ, hna_αδ, hna_βγ, hna_βδ, _⟩⟩ :=
    hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have huα_adj : G.Adj u α := by rw [← mem_neighborSet, hNu]; simp
  have hvβ_adj : G.Adj v β := by rw [← mem_neighborSet, hNv]; simp
  obtain ⟨_, hua, hvₗa⟩ := three_ne_of_neighborSet hG hNα
  obtain ⟨_, hvb, hvₗb⟩ := three_ne_of_neighborSet hG hNβ
  have hαa : G.Adj α a := by rw [← mem_neighborSet, hNα]; simp
  have hβb : G.Adj β b := by rw [← mem_neighborSet, hNβ]; simp
  have ha_ne_v : a ≠ v := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 huα_adj.symm huv (h ▸ hαa)
  have hb_ne_u : b ≠ u := fun h ↦ hG.not_adj_of_adj_of_cyc5 h5 hvβ_adj.symm huv.symm (h ▸ hβb)
  let α₀ : {x : V // x ≠ u ∧ x ≠ v} := ⟨α, huα.symm, hvα.symm⟩
  let β₀ : {x : V // x ≠ u ∧ x ≠ v} := ⟨β, huβ.symm, hvβ.symm⟩
  let a₀ : {x : V // x ≠ u ∧ x ≠ v} := ⟨a, hua.symm, ha_ne_v⟩
  let b₀ : {x : V // x ≠ u ∧ x ≠ v} := ⟨b, hb_ne_u, hvb.symm⟩
  have hG_of_not4 : ∀ p q : {x : V // x ≠ u ∧ x ≠ v},
      p.1 ≠ α → p.1 ≠ β → p.1 ≠ γ → p.1 ≠ δ → H.Adj p q → G.Adj p.1 q.1 := by
    intro p q h1 h2' h3 h4 hpq
    rcases hpq with h | ⟨_, ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩⟩
    · exact h
    · exact (h1 h').elim
    · exact (h2' h').elim
    · exact (h3 h').elim
    · exact (h4 h').elim
  have hvₗ_adj : ∀ q : {x : V // x ≠ u ∧ x ≠ v}, H.Adj vₗ q → G.Adj vₗ.1 q.1 := fun q ↦
    hG_of_not4 vₗ q (fun h ↦ hαvₗ.ne h.symm) (fun h ↦ hβvₗ.ne h.symm)
      (fun h ↦ hna_αγ (h ▸ hαvₗ)) (fun h ↦ hna_αδ (h ▸ hαvₗ))
  have ha_adj : ∀ q : {x : V // x ≠ u ∧ x ≠ v}, H.Adj a₀ q → G.Adj a q.1 := fun q ↦
    hG_of_not4 a₀ q (fun h ↦ hαa.ne h.symm) (fun h ↦ hna_αβ (h ▸ hαa))
      (fun h ↦ hna_αγ (h ▸ hαa)) (fun h ↦ hna_αδ (h ▸ hαa))
  have hb_adj : ∀ q : {x : V // x ≠ u ∧ x ≠ v}, H.Adj b₀ q → G.Adj b q.1 := fun q ↦
    hG_of_not4 b₀ q (fun h ↦ hna_αβ ((show b = α from h) ▸ hβb).symm) (fun h ↦ hβb.ne h.symm)
      (fun h ↦ hna_βγ ((show b = γ from h) ▸ hβb)) (fun h ↦ hna_βδ ((show b = δ from h) ▸ hβb))
  have hα₀_nbr : ∀ q : {x : V // x ≠ u ∧ x ≠ v}, H.Adj α₀ q → q = β₀ ∨ q = vₗ ∨ q = a₀ := by
    intro q hq
    rcases hq with hG1 | ⟨_, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
    · have hm : q.1 ∈ ({u, vₗ.1, a} : Set V) := by rw [← hNα]; exact hG1
      rcases hm with h | h | h
      · exact (q.2.1 h).elim
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    · exact Or.inl (Subtype.ext h)
    · exact (hαβ h).elim
    · exact (hαγ h).elim
    · exact (hαδ h).elim
  have hβ₀_nbr : ∀ q : {x : V // x ≠ u ∧ x ≠ v}, H.Adj β₀ q → q = α₀ ∨ q = vₗ ∨ q = b₀ := by
    intro q hq
    rcases hq with hG1 | ⟨_, ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
    · have hm : q.1 ∈ ({v, vₗ.1, b} : Set V) := by rw [← hNβ]; exact hG1
      rcases hm with h | h | h
      · exact (q.2.2 h).elim
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    · exact (hαβ h.symm).elim
    · exact Or.inl (Subtype.ext h)
    · exact (hβγ h).elim
    · exact (hβδ h).elim
  obtain ⟨Tₗ, hTₗ3, hTₗe, _⟩ := cycle_of_three_adj (G := H) (a := vₗ) (b := α₀) (c := β₀)
    (Or.inl hαvₗ.symm) (Or.inr ⟨hαβ, Or.inl ⟨rfl, rfl⟩⟩) (Or.inl hβvₗ)
  have : Nonempty V := ⟨u⟩
  have hcard8 : 8 ≤ Fintype.card {x : V // x ≠ u ∧ x ≠ v} := by
    have := hG.ten_le_card_of_isCyclicallyEdgeConnected_five h5
    have := edgeReduce_card huv.ne; omega
  obtain ⟨e₀, ⟨he₀T, he₀4⟩, _⟩ :=
    hK.existsUnique_fourCycle_edge_of_two_triangles hcard8 h2 hTₗ3
  rcases (hTₗe e₀).mp he₀T with rfl | rfl | rfl
  · exfalso
    obtain ⟨s, t, hvₗs, hαt, _, hαs, hst, htvₗ⟩ := fourCycle_contains_edge_iff.mp he₀4
    have htvₗG : G.Adj t.1 vₗ.1 := (hvₗ_adj t htvₗ.symm).symm
    rcases hα₀_nbr s hαs with hs | hs | hs
    · rw [hs] at hst
      rcases hβ₀_nbr t hst with ht | ht | ht
      · exact hαt ht.symm
      · rw [ht] at htvₗG; exact G.loopless.irrefl _ htvₗG
      · rw [ht] at htvₗG; exact hG.not_adj_of_adj_of_cyc5 h5 hβb htvₗG hβvₗ
    · exact hvₗs hs.symm
    · rw [hs] at hst; have hstG : G.Adj a t.1 := ha_adj t hst
      rcases hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hαa hstG htvₗG hαvₗ.symm with h1 | h2'
      · exact hαt (Subtype.ext h1)
      · exact hvₗa h2'.symm
  · obtain ⟨s, t, hαs, hβt, _, hβs, hst, htα⟩ := fourCycle_contains_edge_iff.mp he₀4
    rcases hβ₀_nbr s hβs with hs | hs | hs
    · exact (hαs hs.symm).elim
    · rw [hs] at hst
      rcases hα₀_nbr t htα.symm with ht | ht | ht
      · exact (hβt ht.symm).elim
      · rw [ht] at hst; exact (hst.ne rfl).elim
      · rw [ht] at hst; exact (hG.not_adj_of_adj_of_cyc5 h5 hαvₗ (hvₗ_adj a₀ hst) hαa).elim
    · rw [hs] at hst
      rcases hα₀_nbr t htα.symm with ht | ht | ht
      · exact (hβt ht.symm).elim
      · rw [ht] at hst; exact (hG.not_adj_of_adj_of_cyc5 h5 hβb (hb_adj vₗ hst) hβvₗ).elim
      · rw [ht] at hst; exact (hb_adj a₀ hst).symm
  · exfalso
    obtain ⟨s, t, hβs, hvₗt, _, hvₗs, hst, htβ⟩ := fourCycle_contains_edge_iff.mp he₀4
    have hvₗsG : G.Adj vₗ.1 s.1 := hvₗ_adj s hvₗs
    rcases hβ₀_nbr t htβ.symm with ht | ht | ht
    · rw [ht] at hst
      rcases hα₀_nbr s hst.symm with hs | hs | hs
      · exact hβs hs.symm
      · rw [hs] at hvₗsG; exact G.loopless.irrefl _ hvₗsG
      · rw [hs] at hvₗsG; exact hG.not_adj_of_adj_of_cyc5 h5 hαvₗ hvₗsG hαa
    · exact hvₗt ht.symm
    · rw [ht] at hst; have hstG : G.Adj s.1 b := (hb_adj s hst.symm).symm
      rcases hG.eq_or_eq_of_four_cycle_of_cyc5 h5 hβvₗ hvₗsG hstG hβb.symm with h1 | h2'
      · exact hβs (Subtype.ext h1)
      · exact hvₗb h2'

private lemma edgeReduce_iso_petersenGraph [Fintype V] {G : SimpleGraph V} (hG : IsCubic G)
    (h5 : IsCyclicallyEdgeConnected G 5) {u v α β γ δ vₗ vᵣ a b : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ})
    (hαvₗ : G.Adj α vₗ) (hβvₗ : G.Adj β vₗ) (hγvᵣ : G.Adj γ vᵣ) (hδvᵣ : G.Adj δ vᵣ)
    (hNα : G.neighborSet α = {u, vₗ, a}) (hNβ : G.neighborSet β = {v, vₗ, b})
    (hNγ : G.neighborSet γ = {u, vᵣ, b}) (hNδ : G.neighborSet δ = {v, vᵣ, a})
    (hab : G.Adj a b) (hvₗ_ne_u : vₗ ≠ u) (hvₗ_ne_v : vₗ ≠ v)
    (hvᵣ_ne_u : vᵣ ≠ u) (hvᵣ_ne_v : vᵣ ≠ v) (hvₗᵣ : vₗ ≠ vᵣ) :
    Nonempty (G ≃g petersenGraph) := by
  classical
  obtain ⟨⟨huv_ne, huα, huβ, huγ, huδ, hvα, hvβ, hvγ, hvδ, hαβ, hαγ, hαδ, hβγ, hβδ, hγδ⟩,
    ⟨hna_αβ, hna_αγ, hna_αδ, hna_βγ, hna_βδ, hna_γδ⟩⟩ :=
    hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have huα_adj : G.Adj u α := by rw [← mem_neighborSet, hNu]; simp
  have huγ_adj : G.Adj u γ := by rw [← mem_neighborSet, hNu]; simp
  have hvβ_adj : G.Adj v β := by rw [← mem_neighborSet, hNv]; simp
  have hvδ_adj : G.Adj v δ := by rw [← mem_neighborSet, hNv]; simp
  obtain ⟨_, hua, hvₗa⟩ := three_ne_of_neighborSet hG hNα
  obtain ⟨_, hvb, hvₗb⟩ := three_ne_of_neighborSet hG hNβ
  obtain ⟨_, hub, hvᵣb⟩ := three_ne_of_neighborSet hG hNγ
  obtain ⟨_, hva, hvᵣa⟩ := three_ne_of_neighborSet hG hNδ
  have hαa : G.Adj α a := by rw [← mem_neighborSet, hNα]; simp
  have hβb : G.Adj β b := by rw [← mem_neighborSet, hNβ]; simp
  have hγb : G.Adj γ b := by rw [← mem_neighborSet, hNγ]; simp
  have hδa : G.Adj δ a := by rw [← mem_neighborSet, hNδ]; simp
  have hnot4 : ∀ x : V, (G.Adj α x ∨ G.Adj β x ∨ G.Adj γ x ∨ G.Adj δ x) →
      x ≠ α ∧ x ≠ β ∧ x ≠ γ ∧ x ≠ δ := fun x hx ↦ by
    rcases hx with h | h | h | h
    · exact ⟨h.ne.symm, fun e ↦ hna_αβ (e ▸ h), fun e ↦ hna_αγ (e ▸ h), fun e ↦ hna_αδ (e ▸ h)⟩
    · exact ⟨fun e ↦ hna_αβ (e ▸ h).symm, h.ne.symm, fun e ↦ hna_βγ (e ▸ h),
        fun e ↦ hna_βδ (e ▸ h)⟩
    · exact ⟨fun e ↦ hna_αγ (e ▸ h).symm, fun e ↦ hna_βγ (e ▸ h).symm, h.ne.symm,
        fun e ↦ hna_γδ (e ▸ h)⟩
    · exact ⟨fun e ↦ hna_αδ (e ▸ h).symm, fun e ↦ hna_βδ (e ▸ h).symm,
        fun e ↦ hna_γδ (e ▸ h).symm, h.ne.symm⟩
  obtain ⟨hvₗα, hvₗβ, hvₗγ, hvₗδ⟩ := hnot4 vₗ (Or.inl hαvₗ)
  obtain ⟨hvᵣα, hvᵣβ, hvᵣγ, hvᵣδ⟩ := hnot4 vᵣ (Or.inr (Or.inr (Or.inl hγvᵣ)))
  obtain ⟨haα, haβ, haγ, haδ⟩ := hnot4 a (Or.inl hαa)
  obtain ⟨hbα, hbβ, hbγ, hbδ⟩ := hnot4 b (Or.inr (Or.inl hβb))
  have hNa : G.neighborSet a = {α, δ, b} :=
    neighborSet_eq_triple_of_adj hG hαa.symm hδa.symm hab hαδ hbα.symm hbδ.symm
  have hNb : G.neighborSet b = {β, γ, a} :=
    neighborSet_eq_triple_of_adj hG hβb.symm hγb.symm hab.symm hβγ haβ.symm haγ.symm
  let pts : Fin 5 × Bool → V
    | (0, false) => vₗ
    | (1, false) => α
    | (2, false) => u
    | (3, false) => v
    | (4, false) => β
    | (0, true) => vᵣ
    | (1, true) => a
    | (2, true) => γ
    | (3, true) => δ
    | (4, true) => b
  have hpts_idx : ∀ p q : Fin 5 × Bool, pts p = pts q → p = q := by
    let idx : Fin 5 × Bool → Fin 10 := fun (i, b) ↦
      if b then ⟨i.1 + 5, by omega⟩ else ⟨i.1, by omega⟩
    let L : List V := [vₗ, α, u, v, β, vᵣ, a, γ, δ, b]
    have hL : ∀ p : Fin 5 × Bool, pts p = L[(idx p).1]'(by simp [L]) := fun ⟨i, bi⟩ ↦ by
      cases bi <;> fin_cases i <;> rfl
    have hnd : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hvₗα, hvₗ_ne_u, hvₗ_ne_v, hvₗβ, hvₗᵣ, hvₗa, hvₗγ, hvₗδ, hvₗb⟩,
        ⟨huα.symm, hvα.symm, hαβ, hvᵣα.symm, haα.symm, hαγ, hαδ, hbα.symm⟩,
        ⟨huv_ne, huβ, hvᵣ_ne_u.symm, hua, huγ, huδ, hub⟩,
        ⟨hvβ, hvᵣ_ne_v.symm, hva, hvγ, hvδ, hvb⟩,
        ⟨hvᵣβ.symm, haβ.symm, hβγ, hβδ, hbβ.symm⟩,
        ⟨hvᵣa, hvᵣγ, hvᵣδ, hvᵣb⟩,
        ⟨haγ, haδ, hab.ne⟩, ⟨hγδ, hbγ.symm⟩, hbδ.symm⟩
    intro p q hpq
    rw [hL p, hL q] at hpq
    have hidx : (idx p).1 = (idx q).1 := (List.Nodup.getElem_inj_iff hnd).mp hpq
    rcases p with ⟨i₁, b₁⟩; rcases q with ⟨i₂, b₂⟩
    cases b₁ <;> cases b₂ <;> dsimp [idx] at hidx
    · exact Prod.ext (Fin.ext hidx) rfl
    · omega
    · omega
    · exact Prod.ext (Fin.ext (Nat.add_right_cancel (show i₁.1 + 5 = i₂.1 + 5 from hidx))) rfl
  let S₁₀ : Set V := Set.range pts
  have hm_vₗ : vₗ ∈ S₁₀ := ⟨(0, false), rfl⟩
  have hm_α : α ∈ S₁₀ := ⟨(1, false), rfl⟩
  have hm_u : u ∈ S₁₀ := ⟨(2, false), rfl⟩
  have hm_v : v ∈ S₁₀ := ⟨(3, false), rfl⟩
  have hm_β : β ∈ S₁₀ := ⟨(4, false), rfl⟩
  have hm_vᵣ : vᵣ ∈ S₁₀ := ⟨(0, true), rfl⟩
  have hm_a : a ∈ S₁₀ := ⟨(1, true), rfl⟩
  have hm_γ : γ ∈ S₁₀ := ⟨(2, true), rfl⟩
  have hm_δ : δ ∈ S₁₀ := ⟨(3, true), rfl⟩
  have hm_b : b ∈ S₁₀ := ⟨(4, true), rfl⟩
  have hclosed : ∀ x ∈ S₁₀, x ≠ vₗ → x ≠ vᵣ → G.neighborSet x ⊆ S₁₀ := by
    rintro _ ⟨⟨i, bi⟩, rfl⟩ hne1 hne2 w hw
    cases bi <;> fin_cases i <;> dsimp [pts] at hne1 hne2 hw
    · exact (hne1 rfl).elim
    · rw [hNα] at hw; rcases hw with rfl | rfl | rfl; exacts [hm_u, hm_vₗ, hm_a]
    · rw [hNu] at hw; rcases hw with rfl | rfl | rfl; exacts [hm_v, hm_α, hm_γ]
    · rw [hNv] at hw; rcases hw with rfl | rfl | rfl; exacts [hm_u, hm_β, hm_δ]
    · rw [hNβ] at hw; rcases hw with rfl | rfl | rfl; exacts [hm_v, hm_vₗ, hm_b]
    · exact (hne2 rfl).elim
    · rw [hNa] at hw; rcases hw with rfl | rfl | rfl; exacts [hm_α, hm_δ, hm_b]
    · rw [hNγ] at hw; rcases hw with rfl | rfl | rfl; exacts [hm_u, hm_vᵣ, hm_b]
    · rw [hNδ] at hw; rcases hw with rfl | rfl | rfl; exacts [hm_v, hm_vᵣ, hm_a]
    · rw [hNb] at hw; rcases hw with rfl | rfl | rfl; exacts [hm_β, hm_γ, hm_a]
  have hcut_le2 : (edgeCut G S₁₀).ncard ≤ 2 := by
    let A₁ : Set (Sym2 V) := (fun w ↦ s(vₗ, w)) '' (G.neighborSet vₗ ∩ S₁₀ᶜ)
    let A₂ : Set (Sym2 V) := (fun w ↦ s(vᵣ, w)) '' (G.neighborSet vᵣ ∩ S₁₀ᶜ)
    have hsub : edgeCut G S₁₀ ⊆ A₁ ∪ A₂ := by
      intro e he; induction e using Sym2.inductionOn with | _ x y =>
        rcases Sym2.crosses_mk_iff.mp he.2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · by_cases h1 : x = vₗ
          · subst h1; exact Or.inl ⟨y, ⟨he.1, hy⟩, rfl⟩
          · by_cases h2 : x = vᵣ
            · subst h2; exact Or.inr ⟨y, ⟨he.1, hy⟩, rfl⟩
            · exact (hy (hclosed x hx h1 h2 he.1)).elim
        · by_cases h1 : y = vₗ
          · subst h1; exact Or.inl ⟨x, ⟨he.1.symm, hx⟩, Sym2.eq_swap⟩
          · by_cases h2 : y = vᵣ
            · subst h2; exact Or.inr ⟨x, ⟨he.1.symm, hx⟩, Sym2.eq_swap⟩
            · exact (hx (hclosed y hy h1 h2 he.1.symm)).elim
    have hside_le1 : ∀ p q₁ q₂ : V, q₁ ≠ q₂ → G.Adj p q₁ → G.Adj p q₂ → q₁ ∈ S₁₀ → q₂ ∈ S₁₀ →
        (G.neighborSet p ∩ S₁₀ᶜ).ncard ≤ 1 := fun p q₁ q₂ hne h1 h2 hq1 hq2 ↦ by
      have hdisj : Disjoint (G.neighborSet p ∩ S₁₀) (G.neighborSet p ∩ S₁₀ᶜ) :=
        Set.disjoint_left.mpr fun _ a1 a2 ↦ a2.2 a1.2
      have hun : (G.neighborSet p ∩ S₁₀) ∪ (G.neighborSet p ∩ S₁₀ᶜ) = G.neighborSet p := by
        ext t; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun ht ↦ (em (t ∈ S₁₀)).elim (fun h ↦ Or.inl ⟨ht, h⟩) (fun h ↦ Or.inr ⟨ht, h⟩)⟩
      have hsum : (G.neighborSet p ∩ S₁₀).ncard + (G.neighborSet p ∩ S₁₀ᶜ).ncard = 3 := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hun, hG.ncard_neighborSet]
      have h2le : 2 ≤ (G.neighborSet p ∩ S₁₀).ncard := by
        have hle := Set.ncard_le_ncard (s := ({q₁, q₂} : Set V)) (t := G.neighborSet p ∩ S₁₀)
          (by rintro t (rfl | rfl) <;> exact ⟨‹_›, ‹_›⟩) (Set.toFinite _)
        rwa [Set.ncard_pair hne] at hle
      omega
    have hA1 : A₁.ncard ≤ 1 := (Set.ncard_image_le (Set.toFinite _)).trans
      (hside_le1 vₗ α β hαβ hαvₗ.symm hβvₗ.symm hm_α hm_β)
    have hA2 : A₂.ncard ≤ 1 := (Set.ncard_image_le (Set.toFinite _)).trans
      (hside_le1 vᵣ γ δ hγδ hγvᵣ.symm hδvᵣ.symm hm_γ hm_δ)
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_union_le A₁ A₂)).trans (by omega)
  have hS₁₀_univ : S₁₀ = Set.univ := by
    by_contra hne
    have hcompl : S₁₀ᶜ.Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hem; exact hne hem
    have := hG.three_le_ncard_edgeCut_of_isCyclicallyEdgeConnected_three (h5.anti (by omega))
      ⟨u, hm_u⟩ hcompl
    omega
  have hpts_bij : Function.Bijective pts :=
    ⟨hpts_idx, fun x ↦ by have : x ∈ S₁₀ := hS₁₀_univ ▸ trivial; exact this⟩
  have hvₗvᵣ : G.Adj vₗ vᵣ := by
    obtain ⟨w, hw, hwα, hwβ, _⟩ := exists_third_neighbor hG hαvₗ.symm hβvₗ.symm hαβ
    obtain ⟨⟨i, bi⟩, rfl⟩ := hpts_bij.2 w
    cases bi <;> fin_cases i <;> dsimp [pts] at hw hwα hwβ
    · exact (G.loopless.irrefl _ hw).elim
    · exact (hwα rfl).elim
    · have : vₗ ∈ ({v, α, γ} : Set V) := by rw [← hNu]; exact hw.symm
      rcases this with h | h | h <;> first | exact (hvₗ_ne_v h).elim | exact (hvₗα h).elim |
        exact (hvₗγ h).elim
    · have : vₗ ∈ ({u, β, δ} : Set V) := by rw [← hNv]; exact hw.symm
      rcases this with h | h | h <;> first | exact (hvₗ_ne_u h).elim | exact (hvₗβ h).elim |
        exact (hvₗδ h).elim
    · exact (hwβ rfl).elim
    · exact hw
    · have : vₗ ∈ ({α, δ, b} : Set V) := by rw [← hNa]; exact hw.symm
      rcases this with h | h | h <;> first | exact (hvₗα h).elim | exact (hvₗδ h).elim |
        exact (hvₗb h).elim
    · have : vₗ ∈ ({u, vᵣ, b} : Set V) := by rw [← hNγ]; exact hw.symm
      rcases this with h | h | h <;> first | exact (hvₗ_ne_u h).elim | exact (hvₗᵣ h).elim |
        exact (hvₗb h).elim
    · have : vₗ ∈ ({v, vᵣ, a} : Set V) := by rw [← hNδ]; exact hw.symm
      rcases this with h | h | h <;> first | exact (hvₗ_ne_v h).elim | exact (hvₗᵣ h).elim |
        exact (hvₗa h).elim
    · have : vₗ ∈ ({β, γ, a} : Set V) := by rw [← hNb]; exact hw.symm
      rcases this with h | h | h <;> first | exact (hvₗβ h).elim | exact (hvₗγ h).elim |
        exact (hvₗa h).elim
  have hcubP : IsCubic petersenGraph :=
    isCubic_iff_isRegularOfDegree.mpr isRegularOfDegree_petersenGraph
  have hmap : ∀ x y : Fin 5 × Bool, petersenGraph.Adj x y → G.Adj (pts x) (pts y) := by
    have houter : ∀ i : Fin 5, G.Adj (pts (i, false)) (pts (i + 1, false)) := fun i ↦ by
      fin_cases i
      · exact hαvₗ.symm
      · exact huα_adj.symm
      · exact huv
      · exact hvβ_adj
      · exact hβvₗ
    have hinner : ∀ i : Fin 5, G.Adj (pts (i, true)) (pts (i + 2, true)) := fun i ↦ by
      fin_cases i
      · exact hγvᵣ.symm
      · exact hδa.symm
      · exact hγb
      · exact hδvᵣ
      · exact hab.symm
    have hspoke : ∀ i : Fin 5, G.Adj (pts (i, false)) (pts (i, true)) := fun i ↦ by
      fin_cases i
      · exact hvₗvᵣ
      · exact hαa
      · exact huγ_adj
      · exact hvδ_adj
      · exact hβb
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    rw [petersenGraph_adj] at h
    cases b₁ <;> cases b₂ <;> dsimp only at h
    · rcases h with rfl | rfl
      · exact houter i₁
      · exact (houter i₂).symm
    · subst h; exact hspoke i₁
    · subst h; exact (hspoke i₁).symm
    · rcases h with rfl | rfl
      · exact hinner i₁
      · exact (hinner i₂).symm
  let φ : petersenGraph ≃g G :=
    isoOfBijHomIsCubic hcubP hG (Equiv.ofBijective pts hpts_bij) hmap
  exact ⟨φ.symm⟩

/-- In a finite cubic cyclically 5-edge-connected graph not isomorphic to the Petersen graph, at
least one of the two edge-reductions `edgeReduce G u v α β γ δ` and `edgeReduce G u v α δ γ β`
across any edge `uv` is not a Klee-graph. -/
theorem edgeReduce_alt_not_isKleeGraph [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5)
    (hnotPet : ¬ Nonempty (G ≃g petersenGraph))
    {u v α β γ δ : V} (huv : G.Adj u v)
    (hNu : G.neighborSet u = {v, α, γ}) (hNv : G.neighborSet v = {u, β, δ}) :
    ¬ IsKleeGraph (edgeReduce G u v α β γ δ) ∨ ¬ IsKleeGraph (edgeReduce G u v α δ γ β) := by
  by_contra! hboth
  obtain ⟨hK₁, hK₂⟩ := hboth
  let G₁ := edgeReduce G u v α β γ δ
  obtain ⟨⟨_, huα, huβ, huγ, huδ, hvα, hvβ, hvγ, hvδ, hαβ, hαγ, hαδ, hβγ, hβδ, hγδ⟩,
    ⟨hna_αβ, hna_αγ, hna_αδ, hna_βγ, hna_βδ, hna_γδ⟩⟩ :=
    hG.edge_neighborhood_six_distinct_of_cyc5 h5 huv hNu hNv
  have huα_adj : G.Adj u α := by rw [← mem_neighborSet, hNu]; simp
  have huγ_adj : G.Adj u γ := by rw [← mem_neighborSet, hNu]; simp
  have hvβ_adj : G.Adj v β := by rw [← mem_neighborSet, hNv]; simp
  have hvδ_adj : G.Adj v δ := by rw [← mem_neighborSet, hNv]; simp
  have : Nonempty V := ⟨u⟩
  have hcard8 : 8 ≤ Fintype.card {x : V // x ≠ u ∧ x ≠ v} := by
    have := hG.ten_le_card_of_isCyclicallyEdgeConnected_five h5
    have := edgeReduce_card huv.ne; omega
  obtain ⟨h2le, hdisj₁⟩ := hK₁.two_le_card_triangles_and_disjoint (by omega)
  obtain ⟨T₁, T₂, hT₁, hT₂, hne12⟩ :=
    (Set.one_lt_ncard_iff (s := {T : SimpleCycle G₁ | T.length = 3}) (Set.toFinite _)).mp
      (Nat.lt_of_lt_of_le Nat.one_lt_two h2le)
  have hchar := fun T hT ↦ edgeReduce_triangle_char hG h5 huv hNu hNv (T := T) hT
  have heq_left : ∀ {A B : SimpleCycle G₁}, A.length = 3 → B.length = 3 →
      (∃ (w : {x : V // x ≠ u ∧ x ≠ v}) (hα : α ≠ u ∧ α ≠ v) (hβ : β ≠ u ∧ β ≠ v),
        G.Adj α w.1 ∧ G.Adj β w.1 ∧ cycleVerts A = {w, ⟨α, hα⟩, ⟨β, hβ⟩}) →
      (∃ (w : {x : V // x ≠ u ∧ x ≠ v}) (hα : α ≠ u ∧ α ≠ v) (hβ : β ≠ u ∧ β ≠ v),
        G.Adj α w.1 ∧ G.Adj β w.1 ∧ cycleVerts B = {w, ⟨α, hα⟩, ⟨β, hβ⟩}) → A = B := by
    rintro A B hA hB ⟨w₁, _, _, h1a, h1b, hv1⟩ ⟨w₂, _, _, h2a, h2b, hv2⟩
    have hw : w₁ = w₂ := Subtype.ext (hG.common_neighbor_unique_of_cyc5 h5 hαβ h1a h1b h2a h2b)
    exact cycle_ext_of_verts_eq_of_length_three hA hB (hv1.trans (hw ▸ hv2.symm))
  have heq_right : ∀ {A B : SimpleCycle G₁}, A.length = 3 → B.length = 3 →
      (∃ (w : {x : V // x ≠ u ∧ x ≠ v}) (hγ : γ ≠ u ∧ γ ≠ v) (hδ : δ ≠ u ∧ δ ≠ v),
        G.Adj γ w.1 ∧ G.Adj δ w.1 ∧ cycleVerts A = {w, ⟨γ, hγ⟩, ⟨δ, hδ⟩}) →
      (∃ (w : {x : V // x ≠ u ∧ x ≠ v}) (hγ : γ ≠ u ∧ γ ≠ v) (hδ : δ ≠ u ∧ δ ≠ v),
        G.Adj γ w.1 ∧ G.Adj δ w.1 ∧ cycleVerts B = {w, ⟨γ, hγ⟩, ⟨δ, hδ⟩}) → A = B := by
    rintro A B hA hB ⟨w₁, _, _, h1c, h1d, hv1⟩ ⟨w₂, _, _, h2c, h2d, hv2⟩
    have hw : w₁ = w₂ := Subtype.ext (hG.common_neighbor_unique_of_cyc5 h5 hγδ h1c h1d h2c h2d)
    exact cycle_ext_of_verts_eq_of_length_three hA hB (hv1.trans (hw ▸ hv2.symm))
  have hex_lr : ∃ (Tₗ Tᵣ : SimpleCycle G₁) (vₗ vᵣ : {x : V // x ≠ u ∧ x ≠ v})
      (hα : α ≠ u ∧ α ≠ v) (hβ : β ≠ u ∧ β ≠ v) (hγ : γ ≠ u ∧ γ ≠ v) (hδ : δ ≠ u ∧ δ ≠ v),
      Tₗ.length = 3 ∧ Tᵣ.length = 3 ∧ Tₗ ≠ Tᵣ ∧
      G.Adj α vₗ.1 ∧ G.Adj β vₗ.1 ∧ G.Adj γ vᵣ.1 ∧ G.Adj δ vᵣ.1 ∧
      cycleVerts Tₗ = {vₗ, ⟨α, hα⟩, ⟨β, hβ⟩} ∧ cycleVerts Tᵣ = {vᵣ, ⟨γ, hγ⟩, ⟨δ, hδ⟩} := by
    rcases hchar T₁ hT₁ with h1 | h1 <;> rcases hchar T₂ hT₂ with h2 | h2
    · exact (hne12 (heq_left hT₁ hT₂ h1 h2)).elim
    · obtain ⟨vₗ, hα, hβ, h1a, h1b, hv1⟩ := h1; obtain ⟨vᵣ, hγ, hδ, h2c, h2d, hv2⟩ := h2
      exact ⟨T₁, T₂, vₗ, vᵣ, hα, hβ, hγ, hδ, hT₁, hT₂, hne12, h1a, h1b, h2c, h2d, hv1, hv2⟩
    · obtain ⟨vᵣ, hγ, hδ, h1c, h1d, hv1⟩ := h1; obtain ⟨vₗ, hα, hβ, h2a, h2b, hv2⟩ := h2
      exact ⟨T₂, T₁, vₗ, vᵣ, hα, hβ, hγ, hδ, hT₂, hT₁, hne12.symm, h2a, h2b, h1c, h1d, hv2, hv1⟩
    · exact (hne12 (heq_right hT₁ hT₂ h1 h2)).elim
  obtain ⟨Tₗ, Tᵣ, vₗ, vᵣ, hα, hβ, hγ, hδ, hTₗ, hTᵣ, hne_lr, hαvₗ, hβvₗ, hγvᵣ, hδvᵣ, hTₗv, hTᵣv⟩ :=
    hex_lr
  have h2eq : {T : SimpleCycle G₁ | T.length = 3}.ncard = 2 := by
    have hset : {T : SimpleCycle G₁ | T.length = 3} = {Tₗ, Tᵣ} := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hT ↦ ?_, fun h ↦ h.elim (· ▸ hTₗ) (· ▸ hTᵣ)⟩
      rcases hchar T hT with h | h
      · exact Or.inl (heq_left hT hTₗ h ⟨vₗ, hα, hβ, hαvₗ, hβvₗ, hTₗv⟩)
      · exact Or.inr (heq_right hT hTᵣ h ⟨vᵣ, hγ, hδ, hγvᵣ, hδvᵣ, hTᵣv⟩)
    rw [hset, Set.ncard_pair hne_lr]
  have hvₗᵣ : vₗ.1 ≠ vᵣ.1 := fun h ↦ by
    have h1 : vₗ ∈ cycleVerts Tₗ := by rw [hTₗv]; exact Set.mem_insert _ _
    have h2 : vₗ ∈ cycleVerts Tᵣ := by
      rw [hTᵣv, show vₗ = vᵣ from Subtype.ext h]; exact Set.mem_insert _ _
    exact Set.disjoint_left.mp (hdisj₁ hTₗ hTᵣ hne_lr) h1 h2
  obtain ⟨a, hαa, _, _, hNα⟩ := exists_third_neighbor hG huα_adj.symm hαvₗ vₗ.2.1.symm
  obtain ⟨b, hβb, _, _, hNβ⟩ := exists_third_neighbor hG hvβ_adj.symm hβvₗ vₗ.2.2.symm
  obtain ⟨c, hγc, _, _, hNγ⟩ := exists_third_neighbor hG huγ_adj.symm hγvᵣ vᵣ.2.1.symm
  obtain ⟨d, hδd, _, _, hNδ⟩ := exists_third_neighbor hG hvδ_adj.symm hδvᵣ vᵣ.2.2.symm
  have hab : G.Adj a b :=
    edgeReduce_tri_fourCycle_adj hG h5 huv hNu hNv hK₁ h2eq hαvₗ hβvₗ hNα hNβ
  have hcd : G.Adj c d := by
    have hNu' : G.neighborSet u = {v, γ, α} := hNu.trans (triple_swap_23 _ _ _)
    have hNv' : G.neighborSet v = {u, δ, β} := hNv.trans (triple_swap_23 _ _ _)
    have hswap : edgeReduce G u v γ δ α β = G₁ := (edgeReduce_swap_eq G u v α β γ δ).symm
    exact edgeReduce_tri_fourCycle_adj hG h5 huv hNu' hNv' (hswap ▸ hK₁) (hswap ▸ h2eq)
      hγvᵣ hδvᵣ hNγ hNδ
  have hnot4 : ∀ x : V, (G.Adj α x ∨ G.Adj β x ∨ G.Adj γ x ∨ G.Adj δ x) →
      x ≠ α ∧ x ≠ β ∧ x ≠ γ ∧ x ≠ δ := fun x hx ↦ by
    rcases hx with h | h | h | h
    · exact ⟨h.ne.symm, fun e ↦ hna_αβ (e ▸ h), fun e ↦ hna_αγ (e ▸ h), fun e ↦ hna_αδ (e ▸ h)⟩
    · exact ⟨fun e ↦ hna_αβ (e ▸ h).symm, h.ne.symm, fun e ↦ hna_βγ (e ▸ h),
        fun e ↦ hna_βδ (e ▸ h)⟩
    · exact ⟨fun e ↦ hna_αγ (e ▸ h).symm, fun e ↦ hna_βγ (e ▸ h).symm, h.ne.symm,
        fun e ↦ hna_γδ (e ▸ h)⟩
    · exact ⟨fun e ↦ hna_αδ (e ▸ h).symm, fun e ↦ hna_βδ (e ▸ h).symm,
        fun e ↦ hna_γδ (e ▸ h).symm, h.ne.symm⟩
  obtain ⟨haα, haβ, haγ, haδ⟩ := hnot4 a (Or.inl hαa)
  obtain ⟨hbα, hbβ, hbγ, hbδ⟩ := hnot4 b (Or.inr (Or.inl hβb))
  obtain ⟨hcα, hcβ, hcγ, hcδ⟩ := hnot4 c (Or.inr (Or.inr (Or.inl hγc)))
  obtain ⟨hdα, hdβ, hdγ, hdδ⟩ := hnot4 d (Or.inr (Or.inr (Or.inr hδd)))
  have hbc_of_ad : a = d → b = c := fun had ↦ by
    by_contra hbc
    exact not_four_distinct_neighbors hG hαa.symm (had ▸ hδd.symm) hab (had ▸ hcd.symm)
      hαδ hbα.symm hcα.symm hbδ.symm hcδ.symm hbc
  have had_of_bc : b = c → a = d := fun hbc ↦ by
    by_contra had
    exact not_four_distinct_neighbors hG hβb.symm (hbc ▸ hγc.symm) hab.symm (hbc ▸ hcd)
      hβγ haβ.symm hdβ.symm haγ.symm hdγ.symm had
  have had_ne : a ≠ d := fun had ↦ by
    have hbc := hbc_of_ad had
    exact hnotPet (edgeReduce_iso_petersenGraph hG h5 huv hNu hNv hαvₗ hβvₗ hγvᵣ hδvᵣ
      hNα hNβ (hbc ▸ hNγ) (had ▸ hNδ) hab vₗ.2.1 vₗ.2.2 vᵣ.2.1 vᵣ.2.2 hvₗᵣ)
  have hbc_ne : b ≠ c := fun hbc ↦ had_ne (had_of_bc hbc)
  have hvₗd : vₗ.1 ≠ d := fun h ↦ not_four_distinct_neighbors hG hαvₗ.symm hβvₗ.symm
    (h ▸ hδd.symm) (h ▸ hcd.symm) hαβ hαδ hcα.symm hβδ hcβ.symm hcδ.symm
  have havᵣ : a ≠ vᵣ.1 := fun h ↦ not_four_distinct_neighbors hG hγvᵣ.symm hδvᵣ.symm
    (h ▸ hαa.symm) (h ▸ hab) hγδ hαγ.symm hbγ.symm hαδ.symm hbδ.symm hbα.symm
  have hvᵣb : vᵣ.1 ≠ b := fun h ↦ not_four_distinct_neighbors hG hγvᵣ.symm hδvᵣ.symm
    (h ▸ hβb.symm) (h ▸ hab.symm) hγδ hβγ.symm haγ.symm hβδ.symm haδ.symm haβ.symm
  have hcvₗ : c ≠ vₗ.1 := fun h ↦ not_four_distinct_neighbors hG hαvₗ.symm hβvₗ.symm
    (h ▸ hγc.symm) (h ▸ hcd) hαβ hαγ hdα.symm hβγ hdβ.symm hdγ.symm
  obtain ⟨h2le₂, _⟩ := hK₂.two_le_card_triangles_and_disjoint (by omega)
  have hexT : ∃ T : SimpleCycle (edgeReduce G u v α δ γ β), T.length = 3 := by
    by_contra! hall
    have hemp : {T : SimpleCycle (edgeReduce G u v α δ γ β) | T.length = 3} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr hall
    rw [hemp, Set.ncard_empty] at h2le₂; omega
  obtain ⟨T, hT3⟩ := hexT
  have hNv' : G.neighborSet v = {u, δ, β} := hNv.trans (triple_swap_23 _ _ _)
  rcases edgeReduce_triangle_char hG h5 huv hNu hNv' hT3 with
      ⟨w, _, _, hαw, hδw, _⟩ | ⟨w, _, _, hγw, hβw, _⟩
  · have hw1 : w.1 ∈ ({u, vₗ.1, a} : Set V) := by rw [← hNα]; exact hαw
    have hw2 : w.1 ∈ ({v, vᵣ.1, d} : Set V) := by rw [← hNδ]; exact hδw
    rcases hw1 with h | h | h
    · exact w.2.1 h
    · rcases hw2 with h' | h' | h'
      · exact w.2.2 h'
      · exact hvₗᵣ (h.symm.trans h')
      · exact hvₗd (h.symm.trans h')
    · rcases hw2 with h' | h' | h'
      · exact w.2.2 h'
      · exact havᵣ (h.symm.trans h')
      · exact had_ne (h.symm.trans h')
  · have hw1 : w.1 ∈ ({u, vᵣ.1, c} : Set V) := by rw [← hNγ]; exact hγw
    have hw2 : w.1 ∈ ({v, vₗ.1, b} : Set V) := by rw [← hNβ]; exact hβw
    rcases hw1 with h | h | h
    · exact w.2.1 h
    · rcases hw2 with h' | h' | h'
      · exact w.2.2 h'
      · exact hvₗᵣ (h'.symm.trans h)
      · exact hvᵣb (h.symm.trans h')
    · rcases hw2 with h' | h' | h'
      · exact w.2.2 h'
      · exact hcvₗ (h.symm.trans h')
      · exact hbc_ne (h'.symm.trans h)

end KleeAlternative

end Papers.arxiv_2309_06944
