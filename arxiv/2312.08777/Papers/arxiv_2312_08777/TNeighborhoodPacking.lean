module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Josef Lauri, Xandru Mifsud,
   Raphael Yuster, Christina Zarb, "Flip colouring of graphs", arXiv:2312.08777 (v1),
   https://arxiv.org/abs/2312.08777v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08777.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 1): Line-Graph Neighbourhood Edge Lower Bounds

This module provides the structural graph-theoretic lemmas used in Subsection 6.2 of Caro,
Lauri, Mifsud, Yuster, and Zarb (`arXiv:2312.08777v1`), bounding edge counts in finite acyclic
graphs and proving that in the line graph `H.lineGraph` of a `(b + 1)`-regular graph `H` of
girth at least `4 * t + 3` (`2 ≤ b`), every closed `s`-neighbourhood (`1 ≤ s ≤ t`) spans at
least `b ^ (s + 1)` edges.

## Main declarations

- `Papers.arxiv_2312_08777.isAcyclic_card_edgeFinset_lt`: strict edge-count bound `#E < #V` for
  nonempty finite forests.
- `Papers.arxiv_2312_08777.lineGraph_isRegularOfDegree`: `2b`-regularity of `H.lineGraph` when `H`
  is `(b + 1)`-regular.
- `Papers.arxiv_2312_08777.lineGraph_closedTNeigh_edges_ge`: lower bound `b ^ (s + 1)` on the
  number of edges of `H.lineGraph` inside a closed `s`-neighbourhood.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2312_08777

section PackingConstruction

private lemma append_cons_nil_penultimate {V : Type*} {G : SimpleGraph V} {a z b : V}
    (r : G.Walk a z) (h : G.Adj z b) :
    (r.append (Walk.cons h Walk.nil)).penultimate = z := by
  induction r with
  | nil => rfl
  | @cons _ _ _ _ s ihs =>
    cases s with
    | nil => rfl
    | cons _ _ => simpa using ihs h

/-- In any nonempty finite acyclic simple graph, the number of edges is strictly less than the
number of vertices. -/
lemma isAcyclic_card_edgeFinset_lt :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [Nonempty W] (F : SimpleGraph W) [DecidableRel F.Adj],
      Fintype.card W = n → F.IsAcyclic → #F.edgeFinset < n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ F _ hcard hacyc
    classical
    by_cases he : #F.edgeFinset = 0
    · have hpos : 0 < n := hcard ▸ Fintype.card_pos
      omega
    · have hex_edge : F.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e₀, he₀⟩ := hex_edge
      induction e₀ using Sym2.inductionOn with
      | hf u₀ v₀ =>
        rw [mem_edgeFinset] at he₀
        let Lset : Finset ℕ := (Finset.range (n + 1)).filter fun L ↦
          ∃ (a b : W) (p : F.Walk a b), p.IsPath ∧ p.length = L
        have hLne : Lset.Nonempty := ⟨0, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Fintype.card_pos (α := W); omega),
            u₀, u₀, .nil, Walk.IsPath.nil, rfl⟩⟩
        obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image Lset id hLne
        rcases (Finset.mem_filter.mp hM_mem).2 with ⟨a, b, p, hp, rfl⟩
        have hb_deg1 : F.degree b ≤ 1 := by
          rw [← card_neighborFinset_eq_degree]
          by_contra hgt; push Not at hgt
          have hgt' : 1 < (F.neighborFinset b).card := by omega
          obtain ⟨z, hz, hz_ne_pen⟩ : ∃ z ∈ F.neighborFinset b, z ≠ p.penultimate := by
            obtain ⟨z₁, hz₁, z₂, hz₂, hne12⟩ := Finset.one_lt_card.mp hgt'
            by_cases h1 : z₁ = p.penultimate
            · exact ⟨z₂, hz₂, fun h2 ↦ hne12 (h1.trans h2.symm)⟩
            · exact ⟨z₁, hz₁, h1⟩
          have hbz : F.Adj b z := (F.mem_neighborFinset b z).mp hz
          by_cases hz_supp : z ∈ p.support
          · exfalso
            obtain ⟨q, hq_eq⟩ : ∃ q, p.dropUntil z hz_supp = q := ⟨_, rfl⟩
            have hq_path : q.IsPath := hq_eq ▸ hp.dropUntil hz_supp
            have hq_len2 : 2 ≤ q.length := by
              have hzb_ne : z ≠ b := F.ne_of_adj hbz.symm
              have hspec : (p.takeUntil z hz_supp).append q = p := hq_eq ▸ p.take_spec hz_supp
              cases q with
              | nil => exact absurd rfl hzb_ne
              | cons hzw' q' =>
                cases q' with
                | nil =>
                  have hpen_eq := append_cons_nil_penultimate (p.takeUntil z hz_supp) hzw'
                  rw [hspec] at hpen_eq
                  exact absurd hpen_eq.symm hz_ne_pen
                | cons _ _ => simp
            let c : F.Walk b b := Walk.cons hbz q
            have hc_cyc : c.IsCycle := (Walk.cons_isCycle_iff q hbz).mpr ⟨hq_path, by
              have hnot_in : ∀ {u₁ u₂ : W} (r : F.Walk u₁ u₂), r.IsPath → 2 ≤ r.length →
                  s(u₂, u₁) ∉ r.edges := by
                intro u₁ u₂ r hr hlen2 hmem_r
                induction r with
                | nil => simp at hlen2
                | @cons x y d hxy r' _ =>
                  cases r' with
                  | nil => simp at hlen2
                  | @cons _ z _ hyz r'' =>
                    simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hmem_r
                    rcases hmem_r with (⟨_, h2⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨_, h2⟩) | hmem_r
                    · exact hxy.ne h2
                    · have hr' := ((Walk.cons_isPath_iff hxy _).mp hr).1
                      exact ((Walk.cons_isPath_iff hyz r'').mp hr').2
                        (h1 ▸ Walk.end_mem_support r'')
                    · exact ((Walk.cons_isPath_iff hxy _).mp hr).2
                        (Walk.support_cons hyz r'' ▸ List.mem_cons_of_mem _
                          (h2 ▸ Walk.start_mem_support r''))
                    · exact hxy.ne h2
                    · have hx_supp : x ∈ r''.support := by
                        clear * - r'' hmem_r
                        induction r'' with
                        | nil => cases hmem_r
                        | @cons a₁ a₂ a₃ ha r''' ihr''' =>
                          simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff,
                            Walk.support_cons] at hmem_r ⊢
                          rcases hmem_r with (⟨_, rfl⟩ | ⟨_, hax⟩) | hmem_r
                          · exact Or.inr (Walk.start_mem_support r''')
                          · exact Or.inl hax
                          · exact Or.inr (ihr''' hmem_r)
                      exact ((Walk.cons_isPath_iff hxy _).mp hr).2
                        (Walk.support_cons hyz r'' ▸ List.mem_cons_of_mem _ hx_supp)
              exact hnot_in q hq_path hq_len2⟩
            exact hacyc c hc_cyc
          · let p' : F.Walk a z := p.append (Walk.cons hbz Walk.nil)
            have hp' : p'.IsPath := p'.isPath_def.mpr (by
              simp only [p', Walk.support_append, Walk.support_cons, Walk.support_nil,
                List.tail_cons, List.nodup_append, List.nodup_singleton, List.mem_singleton]
              exact ⟨hp.support_nodup, trivial, fun _ hu _ hb heq ↦
                hz_supp ((heq.trans hb) ▸ hu)⟩)
            have hp'_len : p'.length < n + 1 := by
              have hle_card : p'.length < Fintype.card W := hp'.length_lt
              omega
            have hmem' : p'.length ∈ Lset := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hp'_len, a, z, p', hp', rfl⟩
            have hle' := hM_max p'.length hmem'
            simp [p'] at hle'
        by_cases hb_deg0 : F.degree b = 0
        · let W' := {w : W // w ≠ b}
          have hne_W' : Nonempty W' := by
            by_cases hu0 : u₀ = b
            · subst hu0; exact ⟨⟨v₀, he₀.ne.symm⟩⟩
            · exact ⟨⟨u₀, hu0⟩⟩
          let F' : SimpleGraph W' := F.induce {w : W | w ≠ b}
          have hcard' : Fintype.card W' = n - 1 := by
            have hc := Fintype.card_subtype_compl (fun w ↦ w = b)
            simp only [Fintype.card_subtype_eq] at hc
            change Fintype.card W' = Fintype.card W - 1 at hc
            omega
          have hedges_eq : #F'.edgeFinset = #F.edgeFinset := by
            refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
            · intro e he
              induction e using Sym2.inductionOn with
              | hf x y =>
                simp only [mem_edgeFinset, F', Sym2.map_mk] at he ⊢
                exact he
            · intro e₁ _ e₂ _ h
              exact Sym2.map.injective Subtype.val_injective h
            · intro e he
              induction e using Sym2.inductionOn with
              | hf x y =>
                simp only [mem_edgeFinset] at he
                have hxb : x ≠ b := fun h ↦ by
                  subst h
                  have : 0 < F.degree x := (F.degree_pos_iff_exists_adj x).mpr ⟨y, he⟩
                  omega
                have hyb : y ≠ b := fun h ↦ by
                  subst h
                  have : 0 < F.degree y := (F.degree_pos_iff_exists_adj y).mpr ⟨x, he.symm⟩
                  omega
                refine ⟨s(⟨x, hxb⟩, ⟨y, hyb⟩), ?_, by simp [Sym2.map_mk]⟩
                simp only [mem_edgeFinset, F']
                exact he
          have hlt' := ih (n - 1) (by have := Fintype.card_pos (α := W); omega) F' hcard'
            (hacyc.induce _)
          omega
        · obtain ⟨u, hbu⟩ := (F.degree_pos_iff_exists_adj b).mp (by omega)
          have hub : u ≠ b := hbu.ne.symm
          have hnb_unique : ∀ w : W, F.Adj b w → w = u := by
            intro w hbw
            have h1 : w ∈ F.neighborFinset b := (F.mem_neighborFinset b w).mpr hbw
            have h2 : u ∈ F.neighborFinset b := (F.mem_neighborFinset b u).mpr hbu
            have hcard1 : (F.neighborFinset b).card = 1 := by
              rw [card_neighborFinset_eq_degree]; omega
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
            rw [hz, Finset.mem_singleton] at h1 h2
            exact h1.trans h2.symm
          let W' := {w : W // w ≠ b}
          have hne_W' : Nonempty W' := ⟨⟨u, hub⟩⟩
          let F' : SimpleGraph W' := F.induce {w : W | w ≠ b}
          have hcard' : Fintype.card W' = n - 1 := by
            have hc := Fintype.card_subtype_compl (fun w ↦ w = b)
            simp only [Fintype.card_subtype_eq] at hc
            change Fintype.card W' = Fintype.card W - 1 at hc
            omega
          have hedges_eq : #F'.edgeFinset + 1 = #F.edgeFinset := by
            have hbi : insert s(b, u) (F'.edgeFinset.image (Sym2.map Subtype.val)) =
                F.edgeFinset := by
              ext e
              induction e using Sym2.inductionOn with
              | hf x y =>
                simp only [Finset.mem_insert, Finset.mem_image, mem_edgeFinset]
                constructor
                · rintro (heq | ⟨e', he', hmap⟩)
                  · simpa [heq] using hbu
                  · induction e' using Sym2.inductionOn with
                    | hf x' y' =>
                      simp only [F', Sym2.map_mk] at he' hmap
                      simpa [← hmap] using he'
                · intro hxy
                  by_cases hxb : x = b
                  · subst hxb; left; rw [hnb_unique y hxy]
                  · by_cases hyb : y = b
                    · subst hyb; left; rw [hnb_unique x hxy.symm, Sym2.eq_swap]
                    · right
                      refine ⟨s(⟨x, hxb⟩, ⟨y, hyb⟩), ?_, by simp [Sym2.map_mk]⟩
                      simp only [F']
                      exact hxy
            have hnotmem : s(b, u) ∉ F'.edgeFinset.image (Sym2.map Subtype.val) := by
              simp only [Finset.mem_image, not_exists, not_and]
              intro e' _ hmap
              induction e' using Sym2.inductionOn with
              | hf x' y' =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
                rcases hmap with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact x'.property h1
                · exact y'.property h2
            rw [← hbi, Finset.card_insert_of_notMem hnotmem,
              Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
          have hlt' := ih (n - 1) (by have := Fintype.card_pos (α := W); omega) F' hcard'
            (hacyc.induce _)
          omega

/-- The line graph of a `(b + 1)`-regular finite graph is `2 * b`-regular. -/
lemma lineGraph_isRegularOfDegree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [H.lineGraph.LocallyFinite] {b : ℕ}
    (hreg : H.IsRegularOfDegree (b + 1)) :
    H.lineGraph.IsRegularOfDegree (2 * b) := by
  classical
  suffices h : @SimpleGraph.IsRegularOfDegree _ H.lineGraph (fun _ ↦ Fintype.ofFinite _) (2 * b) by
    intro e
    convert h e
  intro e
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.inductionOn with
  | hf x y =>
    have he_adj : H.Adj x y := he
    have hxy : x ≠ y := he_adj.ne
    rw [← card_neighborFinset_eq_degree]
    let f_x : V → H.edgeSet := fun w ↦
      if hxw : H.Adj x w then ⟨s(x, w), hxw⟩ else ⟨s(x, y), he⟩
    let f_y : V → H.edgeSet := fun w ↦
      if hyw : H.Adj y w then ⟨s(y, w), hyw⟩ else ⟨s(x, y), he⟩
    let Sx : Finset H.edgeSet := (H.neighborFinset x \ {y}).image f_x
    let Sy : Finset H.edgeSet := (H.neighborFinset y \ {x}).image f_y
    have hpart : H.lineGraph.neighborFinset ⟨s(x, y), he⟩ = Sx ∪ Sy := by
      ext e'
      rcases e' with ⟨e'_val, he'⟩
      induction e'_val using Sym2.inductionOn with
      | hf u v =>
        rw [mem_edgeSet] at he'
        simp only [mem_neighborFinset, lineGraph_adj_iff_exists, ne_eq,
          Sym2.mem_iff, mem_union, mem_image, mem_sdiff, mem_singleton, Sx, Sy]
        constructor
        · rintro ⟨hne, z, rfl | rfl, rfl | rfl⟩
          · left
            refine ⟨v, ⟨he', fun hvy ↦ hne (Subtype.ext (Sym2.eq_iff.mpr
              (Or.inl ⟨rfl, hvy.symm⟩)))⟩, ?_⟩
            simp [f_x, he']
          · left
            refine ⟨u, ⟨he'.symm, fun huy ↦ hne (Subtype.ext (Sym2.eq_iff.mpr
              (Or.inr ⟨rfl, huy.symm⟩)))⟩, ?_⟩
            simp [f_x, he'.symm, Sym2.eq_swap]
          · right
            refine ⟨v, ⟨he', fun hvx ↦ hne (Subtype.ext (Sym2.eq_iff.mpr
              (Or.inr ⟨hvx.symm, rfl⟩)))⟩, ?_⟩
            simp [f_y, he']
          · right
            refine ⟨u, ⟨he'.symm, fun hux ↦ hne (Subtype.ext (Sym2.eq_iff.mpr
              (Or.inl ⟨hux.symm, rfl⟩)))⟩, ?_⟩
            simp [f_y, he'.symm, Sym2.eq_swap]
        · rintro (⟨w, ⟨hxw, hwy⟩, hmk⟩ | ⟨w, ⟨hyw, hwx⟩, hmk⟩)
          · have hmk' := congr_arg Subtype.val hmk
            simp only [f_x, hxw, ↓reduceDIte, Sym2.eq_iff] at hmk'
            rcases hmk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨fun h ↦ by
                have hv := congr_arg Subtype.val h; simp only [Sym2.eq_iff] at hv
                rcases hv with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hwy h2.symm
                · exact hxy h2.symm, x, Or.inl rfl, Or.inl rfl⟩
            · exact ⟨fun h ↦ by
                have hv := congr_arg Subtype.val h; simp only [Sym2.eq_iff] at hv
                rcases hv with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hxy h2.symm
                · exact hwy h2.symm, x, Or.inl rfl, Or.inr rfl⟩
          · have hmk' := congr_arg Subtype.val hmk
            simp only [f_y, hyw, ↓reduceDIte, Sym2.eq_iff] at hmk'
            rcases hmk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨fun h ↦ by
                have hv := congr_arg Subtype.val h; simp only [Sym2.eq_iff] at hv
                rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hxy h1
                · exact hwx h1.symm, y, Or.inr rfl, Or.inl rfl⟩
            · exact ⟨fun h ↦ by
                have hv := congr_arg Subtype.val h; simp only [Sym2.eq_iff] at hv
                rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hwx h1.symm
                · exact hxy h1, y, Or.inr rfl, Or.inr rfl⟩
    have hdisj : Disjoint Sx Sy := by
      rw [Finset.disjoint_left]
      intro e' he1 he2
      simp only [Sx, Sy, mem_image, mem_sdiff, mem_neighborFinset, mem_singleton] at he1 he2
      rcases he1 with ⟨w₁, ⟨hxw₁, _⟩, h1⟩
      rcases he2 with ⟨w₂, ⟨hyw₂, hw₂x⟩, h2⟩
      have h1' := congr_arg Subtype.val h1
      have h2' := congr_arg Subtype.val h2
      simp only [f_x, f_y, hxw₁, hyw₂, ↓reduceDIte] at h1' h2'
      have heq := h1'.trans h2'.symm
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨hxy', _⟩ | ⟨hxw₂, _⟩
      · exact hxy hxy'
      · exact hw₂x hxw₂.symm
    have hinj_x : Set.InjOn f_x ↑(H.neighborFinset x \ {y}) := by
      intro w₁ hw₁ w₂ hw₂ h
      simp only [Finset.mem_coe, mem_sdiff, mem_neighborFinset] at hw₁ hw₂
      have h' := congr_arg Subtype.val h
      simp only [f_x, hw₁.1, hw₂.1, ↓reduceDIte, Sym2.eq_iff] at h'
      rcases h' with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · exact False.elim (H.loopless.irrefl x (h1 ▸ hw₂.1))
    have hinj_y : Set.InjOn f_y ↑(H.neighborFinset y \ {x}) := by
      intro w₁ hw₁ w₂ hw₂ h
      simp only [Finset.mem_coe, mem_sdiff, mem_neighborFinset] at hw₁ hw₂
      have h' := congr_arg Subtype.val h
      simp only [f_y, hw₁.1, hw₂.1, ↓reduceDIte, Sym2.eq_iff] at h'
      rcases h' with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · exact False.elim (H.loopless.irrefl y (h1 ▸ hw₂.1))
    have hcard_x : Sx.card = b := by
      rw [Finset.card_image_of_injOn hinj_x,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          ((H.mem_neighborFinset x y).mpr he_adj)),
        Finset.card_singleton, card_neighborFinset_eq_degree, hreg x]
      omega
    have hcard_y : Sy.card = b := by
      rw [Finset.card_image_of_injOn hinj_y,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          ((H.mem_neighborFinset y x).mpr he_adj.symm)),
        Finset.card_singleton, card_neighborFinset_eq_degree, hreg y]
      omega
    have hpart_card : #(H.lineGraph.neighborFinset ⟨s(x, y), he⟩) = #(Sx ∪ Sy) := by
      convert congr_arg Finset.card hpart
    have h2b : #(H.lineGraph.neighborFinset ⟨s(x, y), he⟩) = 2 * b := by
      rw [hpart_card, Finset.card_union_of_disjoint hdisj, hcard_x, hcard_y]
      omega
    convert h2b

/-- In a graph of extended girth `≥ g`, any walk from `y` to `z` avoiding `s(z, y)` where
`H.Adj y z` has length at least `g - 1`. -/
private lemma le_length_of_notMem_edges {V : Type*} (H : SimpleGraph V) {g : ℕ}
    (heg : (g : ℕ∞) ≤ H.egirth) {y z : V} (hyz : H.Adj y z) (p : H.Walk y z)
    (hnot : s(z, y) ∉ p.edges) : g ≤ p.length + 1 := by
  classical
  let q := p.bypass
  have hnot_q : s(z, y) ∉ q.edges := fun hm ↦ hnot (Walk.edges_bypass_subset_edges p hm)
  have hcyc : (Walk.cons hyz.symm q).IsCycle :=
    (Walk.cons_isCycle_iff q hyz.symm).mpr ⟨p.bypass_isPath, hnot_q⟩
  have hle := le_trans heg hcyc.egirth_le_length
  have hpb : q.length ≤ p.length := by convert p.length_bypass_le_length
  simp only [Walk.length_cons] at hle
  norm_cast at hle
  omega

/-- Shortest walks in `H` are paths, so their start vertex never reappears in the tail. -/
private lemma shortest_walk_notMem_tail {V : Type*} {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) (hlen : H.edist u v = p.length) : p.IsPath := by
  classical
  have hd : H.edist u v ≤ p.bypass.length := p.bypass.edist_le
  rw [hlen] at hd
  exact p.bypass_eq_self_iff_isPath.mp (p.length_le_bypass_length_iff.mp (Nat.cast_le.mp hd))

/-- Every vertex at distance `d` from `a` (`d ≤ t`) in a `(b + 1)`-regular graph of girth `≥ 4t + 3`
has a unique neighbour at distance `d - 1` (for `d ≥ 1`), and all other `b` neighbours lie at
distance `d + 1` from `a` and `d + 2` from the adjacent root `b₀`. -/
private lemma tree_layer_card {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {b t : ℕ} (hreg : H.IsRegularOfDegree (b + 1))
    (heg : ((4 * t + 3 : ℕ) : ℕ∞) ≤ H.egirth) {a b₀ : V} (hab : H.Adj a b₀) :
    ∀ d : ℕ, d ≤ t →
      #(Finset.univ.filter fun z : V ↦ H.edist a z = d ∧ H.edist b₀ z = d + 1) = b ^ d := by
  classical
  let L : ℕ → Finset V := fun d ↦
    Finset.univ.filter fun z : V ↦ H.edist a z = d ∧ H.edist b₀ z = d + 1
  intro d hd
  induction d with
  | zero =>
    have hL0 : L 0 = {a} := by
      ext z
      simp only [L, mem_filter, mem_univ, true_and, Nat.cast_zero, zero_add,
        mem_singleton, edist_eq_zero_iff]
      refine ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, ?_⟩⟩
      rw [h, edist_eq_one_iff_adj]
      exact hab.symm
    change #(L 0) = b ^ 0
    rw [hL0, Finset.card_singleton, pow_zero]
  | succ d ih =>
    have hd_le : d ≤ t := by omega
    have hih : #(L d) = b ^ d := ih hd_le
    -- For each `z ∈ L d`, `children z` is the set of `b` neighbours of `z` lying in `L (d + 1)`.
    let children : V → Finset V := fun z ↦
      (H.neighborFinset z).filter fun w ↦ H.edist a w = d + 1 ∧ H.edist b₀ w = d + 2
    have hchild_card : ∀ z ∈ L d, #(children z) = b := by
      intro z hz
      simp only [L, mem_filter, mem_univ, true_and] at hz
      rcases hz with ⟨haz, hb0z⟩
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · have hza : a = z := H.edist_eq_zero_iff.mp (by simpa using haz)
        subst hza
        have hch_eq : children a = H.neighborFinset a \ {b₀} := by
          ext w
          simp only [children, mem_filter, mem_neighborFinset, mem_sdiff, mem_singleton,
            Nat.cast_zero, zero_add]
          constructor
          · rintro ⟨haw, _, hb0w⟩
            refine ⟨haw, fun hwb0 ↦ ?_⟩
            rw [hwb0] at hb0w
            simp at hb0w
          · rintro ⟨haw, hwb0⟩
            have haw_ed : H.edist a w = 1 := edist_eq_one_iff_adj.mpr haw
            have hb0w_le : H.edist b₀ w ≤ 2 := by
              calc H.edist b₀ w ≤ H.edist b₀ a + H.edist a w := H.edist_triangle
                _ = 1 + 1 := by rw [edist_eq_one_iff_adj.mpr hab.symm, haw_ed]
                _ = (2 : ℕ∞) := by norm_num
            have hb0w_ne0 : H.edist b₀ w ≠ 0 := by
              intro h0
              exact hwb0 (edist_eq_zero_iff.mp h0).symm
            have hb0w_ne1 : H.edist b₀ w ≠ 1 := by
              intro h1
              have hb0w_adj : H.Adj b₀ w := edist_eq_one_iff_adj.mp h1
              let p : H.Walk b₀ a := Walk.cons hb0w_adj (Walk.cons haw.symm Walk.nil)
              have hnot : s(a, b₀) ∉ p.edges := by
                simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
                  List.not_mem_nil, or_false, Sym2.eq_iff, not_or]
                exact ⟨⟨fun h ↦ hab.ne h.1, fun h ↦ haw.ne h.1⟩,
                  ⟨fun h ↦ haw.ne h.1, fun h ↦ hwb0 h.2.symm⟩⟩
              have hlen := le_length_of_notMem_edges H heg hab.symm p hnot
              dsimp [p] at hlen
              omega
            refine ⟨haw, haw_ed, ?_⟩
            have hnat : ∃ k : ℕ, H.edist b₀ w = k ∧ k ≤ 2 := by
              cases hval : H.edist b₀ w with
              | top => rw [hval] at hb0w_le; simp at hb0w_le
              | coe k =>
                refine ⟨k, rfl, ?_⟩
                rw [hval] at hb0w_le
                exact Nat.cast_le.mp hb0w_le
            rcases hnat with ⟨k, hk_eq, hk_le⟩
            rw [hk_eq] at hb0w_ne0 hb0w_ne1 ⊢
            norm_cast at hb0w_ne0 hb0w_ne1 ⊢
            omega
        rw [hch_eq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          ((H.mem_neighborFinset a b₀).mpr hab)),
          Finset.card_singleton, card_neighborFinset_eq_degree, hreg a]
        omega
      · obtain ⟨q, hq_len⟩ := exists_walk_of_edist_ne_top (by rw [haz]; exact ENat.natCast_ne_top _)
        have hq_d : q.length = d := by
          have : (q.length : ℕ∞) = d := hq_len.trans haz
          exact Nat.cast_inj.mp this
        have hq_path : q.IsPath := shortest_walk_notMem_tail q hq_len.symm
        have hq_ne_nil : ¬ q.Nil := by
          cases q with
          | nil => simp at hq_d; omega
          | cons _ _ => simp
        let p₀ := q.penultimate
        have hp0z : H.Adj p₀ z := q.adj_penultimate hq_ne_nil
        have hdrop_len : q.dropLast.length = d - 1 := by
          have := Walk.length_dropLast q; omega
        have hz_not_drop : z ∉ q.dropLast.support := by
          have hnodup := hq_path.support_nodup
          rw [← Walk.support_dropLast_concat hq_ne_nil, List.nodup_append] at hnodup
          exact fun hm ↦ hnodup.2.2 z hm z (List.mem_singleton.mpr rfl) rfl
        have hnot_edge_drop : s(z, p₀) ∉ q.dropLast.edges := fun hm ↦
          hz_not_drop (Walk.fst_mem_support_of_mem_edges _ hm)
        have hch_eq : children z = H.neighborFinset z \ {p₀} := by
          ext w
          simp only [children, mem_filter, mem_neighborFinset, mem_sdiff, mem_singleton]
          constructor
          · rintro ⟨hzw, haw, _⟩
            refine ⟨hzw, fun hwp0 ↦ ?_⟩
            rw [hwp0] at haw
            have hp0_le : H.edist a p₀ ≤ ((d - 1 : ℕ) : ℕ∞) := by
              rw [← hdrop_len]
              exact q.dropLast.edist_le
            rw [haw] at hp0_le
            norm_cast at hp0_le
            omega
          · rintro ⟨hzw, hwp0⟩
            refine ⟨hzw, ?_, ?_⟩
            · have haw_le : H.edist a w ≤ ((d + 1 : ℕ) : ℕ∞) := by
                calc H.edist a w ≤ H.edist a z + H.edist z w := H.edist_triangle
                  _ = (d : ℕ∞) + 1 := by rw [haz, edist_eq_one_iff_adj.mpr hzw]
                  _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl
              by_contra haw_ne
              obtain ⟨r, hr_len⟩ := exists_walk_of_edist_ne_top
                (ne_top_of_le_ne_top (ENat.natCast_ne_top _) haw_le)
              have hr_le : r.length ≤ d := by
                have hlt : (r.length : ℕ∞) < ((d + 1 : ℕ) : ℕ∞) := by
                  rw [hr_len]
                  exact lt_of_le_of_ne haw_le haw_ne
                have := Nat.cast_lt.mp hlt
                omega
              have hz_not_r : z ∉ r.support := by
                intro hm
                have hlt_take : (r.takeUntil z hm).length < r.length :=
                  Walk.length_takeUntil_lt_length hm hzw.ne
                have hdz : H.edist a z ≤ (r.takeUntil z hm).length := (r.takeUntil z hm).edist_le
                rw [haz] at hdz
                norm_cast at hdz
                have hd_lt_r : d < r.length := lt_of_le_of_lt hdz hlt_take
                omega
              let walk_az : H.Walk a z := r.append (Walk.cons hzw.symm Walk.nil)
              have hnot_az : s(z, p₀) ∉ walk_az.edges := by
                simp only [walk_az, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
                  List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff, not_or]
                refine ⟨fun hm ↦ hz_not_r (Walk.fst_mem_support_of_mem_edges r hm), ?_, ?_⟩
                · rintro ⟨hzw', hp0z'⟩
                  exact hwp0 (hzw'.symm.trans hp0z'.symm)
                · rintro ⟨_, hp0w⟩
                  exact hwp0 hp0w.symm
              let full : H.Walk p₀ z := q.dropLast.reverse.append walk_az
              have hnot_full : s(z, p₀) ∉ full.edges := by
                simp only [full, Walk.edges_append, Walk.edges_reverse, List.mem_append,
                  List.mem_reverse, not_or]
                exact ⟨hnot_edge_drop, hnot_az⟩
              have hcyc_len := le_length_of_notMem_edges H heg hp0z full hnot_full
              simp only [full, walk_az, Walk.length_append, Walk.length_reverse, Walk.length_cons,
                Walk.length_nil, hdrop_len] at hcyc_len
              omega
            · have hb0w_le : H.edist b₀ w ≤ ((d + 2 : ℕ) : ℕ∞) := by
                calc H.edist b₀ w ≤ H.edist b₀ z + H.edist z w := H.edist_triangle
                  _ = (d : ℕ∞) + 1 + 1 := by rw [hb0z, edist_eq_one_iff_adj.mpr hzw]
                  _ = ((d + 2 : ℕ) : ℕ∞) := by push_cast; ring
              by_contra hb0w_ne
              obtain ⟨r, hr_len⟩ := exists_walk_of_edist_ne_top
                (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hb0w_le)
              have hr_le : r.length ≤ d + 1 := by
                have hlt : (r.length : ℕ∞) < ((d + 2 : ℕ) : ℕ∞) := by
                  rw [hr_len]
                  exact lt_of_le_of_ne hb0w_le hb0w_ne
                have := Nat.cast_lt.mp hlt
                omega
              have hz_not_r : z ∉ r.support := by
                intro hm
                have hlt : (r.takeUntil z hm).length < r.length :=
                  Walk.length_takeUntil_lt_length hm hzw.ne
                have hdz : H.edist b₀ z ≤ (r.takeUntil z hm).length := (r.takeUntil z hm).edist_le
                rw [hb0z] at hdz
                norm_cast at hdz
                have hd1_lt_r : d + 1 < r.length := lt_of_le_of_lt hdz hlt
                omega
              let qb : H.Walk b₀ z := Walk.cons hab.symm q
              have hqb_len : qb.length = d + 1 := by simp [qb, hq_d]
              have hqb_path : qb.IsPath := shortest_walk_notMem_tail qb (by
                rw [hb0z, hqb_len]; push_cast; rfl)
              have hqb_pen : qb.penultimate = p₀ := by
                cases q with
                | nil => simp at hq_d; omega
                | cons _ _ => rfl
              have hqb_drop_len : qb.dropLast.length = d := by
                have := Walk.length_dropLast qb; omega
              have hz_not_qb_drop : z ∉ qb.dropLast.support := by
                have hnodup := hqb_path.support_nodup
                rw [← Walk.support_dropLast_concat (by simp [qb]), List.nodup_append] at hnodup
                exact fun hm ↦ hnodup.2.2 z hm z (List.mem_singleton.mpr rfl) rfl
              have hnot_qb_drop : s(z, p₀) ∉ qb.dropLast.edges := fun hm ↦
                hz_not_qb_drop (Walk.fst_mem_support_of_mem_edges _ hm)
              let walk_b0z : H.Walk b₀ z := r.append (Walk.cons hzw.symm Walk.nil)
              have hnot_b0z : s(z, p₀) ∉ walk_b0z.edges := by
                simp only [walk_b0z, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
                  List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff, not_or]
                refine ⟨fun hm ↦ hz_not_r (Walk.fst_mem_support_of_mem_edges r hm), ?_, ?_⟩
                · rintro ⟨hzw', hp0z'⟩
                  exact hwp0 (hzw'.symm.trans hp0z'.symm)
                · rintro ⟨_, hp0w⟩
                  exact hwp0 hp0w.symm
              let qb_drop_p0 : H.Walk p₀ b₀ := qb.dropLast.reverse.copy hqb_pen rfl
              have hnot_qb_drop_p0 : s(z, p₀) ∉ qb_drop_p0.edges := by
                rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]
                exact hnot_qb_drop
              have hlen_qb_drop_p0 : qb_drop_p0.length = d := by
                rw [Walk.length_copy, Walk.length_reverse, hqb_drop_len]
              let full : H.Walk p₀ z := qb_drop_p0.append walk_b0z
              have hnot_full : s(z, p₀) ∉ full.edges := by
                simp only [full, Walk.edges_append, List.mem_append, not_or]
                exact ⟨hnot_qb_drop_p0, hnot_b0z⟩
              have hcyc_len := le_length_of_notMem_edges H heg hp0z full hnot_full
              simp only [full, walk_b0z, Walk.length_append, Walk.length_cons, Walk.length_nil,
                hlen_qb_drop_p0] at hcyc_len
              omega
        rw [hch_eq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          ((H.mem_neighborFinset z p₀).mpr hp0z.symm)),
          Finset.card_singleton, card_neighborFinset_eq_degree, hreg z]
        omega
    have hdisj_ch : (L d : Set V).PairwiseDisjoint children := by
      intro z₁ hz₁ z₂ hz₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_coe, L, mem_filter, mem_univ, true_and] at hz₁ hz₂
      simp only [children, mem_filter, mem_neighborFinset] at hw1 hw2
      rcases hw1 with ⟨hz1w, haw, _⟩
      rcases hw2 with ⟨hz2w, _, _⟩
      obtain ⟨q₁, hq1_len⟩ :=
        exists_walk_of_edist_ne_top (by rw [hz₁.1]; exact ENat.natCast_ne_top _)
      obtain ⟨q₂, hq2_len⟩ :=
        exists_walk_of_edist_ne_top (by rw [hz₂.1]; exact ENat.natCast_ne_top _)
      have hq1_d : q₁.length = d := Nat.cast_inj.mp (hq1_len.trans hz₁.1)
      have hq2_d : q₂.length = d := Nat.cast_inj.mp (hq2_len.trans hz₂.1)
      have hw_not_q1 : w ∉ q₁.support := by
        intro hm
        have hdw : H.edist a w ≤ (q₁.takeUntil w hm).length := (q₁.takeUntil w hm).edist_le
        have hle := Walk.length_takeUntil_le_length q₁ hm
        rw [haw] at hdw
        norm_cast at hdw
        have hd1_le : d + 1 ≤ q₁.length := le_trans hdw hle
        omega
      let walk_aw : H.Walk a w := q₁.append (Walk.cons hz1w Walk.nil)
      have hnot_aw : s(w, z₂) ∉ walk_aw.edges := by
        simp only [walk_aw, Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff, not_or]
        refine ⟨fun hm ↦ hw_not_q1 (Walk.fst_mem_support_of_mem_edges q₁ hm), ?_, ?_⟩
        · rintro ⟨hwz1, hz2w⟩
          exact hne (hwz1.symm.trans hz2w.symm)
        · rintro ⟨_, hz21⟩
          exact hne hz21.symm
      have hw_not_q2 : w ∉ q₂.support := by
        intro hm
        have hdw : H.edist a w ≤ (q₂.takeUntil w hm).length := (q₂.takeUntil w hm).edist_le
        have hle := Walk.length_takeUntil_le_length q₂ hm
        rw [haw] at hdw
        norm_cast at hdw
        have hd1_le : d + 1 ≤ q₂.length := le_trans hdw hle
        omega
      have hnot_q2 : s(w, z₂) ∉ q₂.edges := fun hm ↦
        hw_not_q2 (Walk.fst_mem_support_of_mem_edges q₂ hm)
      let full : H.Walk z₂ w := q₂.reverse.append walk_aw
      have hnot_full : s(w, z₂) ∉ full.edges := by
        simp only [full, Walk.edges_append, Walk.edges_reverse, List.mem_append,
          List.mem_reverse, not_or]
        exact ⟨hnot_q2, hnot_aw⟩
      have hcyc_len := le_length_of_notMem_edges H heg hz2w full hnot_full
      simp only [full, walk_aw, Walk.length_append, Walk.length_reverse, Walk.length_cons,
        Walk.length_nil, hq1_d, hq2_d] at hcyc_len
      omega
    have hL_succ : L (d + 1) = (L d).biUnion children := by
      ext w
      simp only [L, children, mem_biUnion, mem_filter, mem_univ, true_and, mem_neighborFinset]
      constructor
      · rintro ⟨haw, hb0w⟩
        obtain ⟨q, hq_len⟩ := exists_walk_of_edist_ne_top (by rw [haw]; exact ENat.natCast_ne_top _)
        have hq_d1 : q.length = d + 1 := by
          have : (q.length : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := hq_len.trans haw
          exact Nat.cast_inj.mp this
        have hq_ne : ¬ q.Nil := by
          cases q with
          | nil => simp at hq_d1
          | cons _ _ => simp
        let z := q.penultimate
        have hzw : H.Adj z w := q.adj_penultimate hq_ne
        have haz_le : H.edist a z ≤ (d : ℕ∞) := by
          have hdl := Walk.length_dropLast q
          have h1 : H.edist a z ≤ q.dropLast.length := q.dropLast.edist_le
          have h2 : q.dropLast.length = d := by omega
          rwa [h2] at h1
        have haz : H.edist a z = d := by
          have htri : H.edist a w ≤ H.edist a z + 1 := by
            calc H.edist a w ≤ H.edist a z + H.edist z w := H.edist_triangle
              _ = H.edist a z + 1 := by rw [edist_eq_one_iff_adj.mpr hzw]
          rw [haw] at htri
          have htri' : (d : ℕ∞) + 1 ≤ H.edist a z + 1 := by
            simpa [Nat.cast_add, Nat.cast_one] using htri
          exact le_antisymm haz_le
            ((WithTop.add_le_add_iff_right (ENat.natCast_ne_top 1)).mp htri')
        have hb0z : H.edist b₀ z = ((d + 1 : ℕ) : ℕ∞) := by
          have hle : H.edist b₀ z ≤ ((d + 1 : ℕ) : ℕ∞) := by
            calc H.edist b₀ z ≤ H.edist b₀ a + H.edist a z := H.edist_triangle
              _ = (d : ℕ∞) + 1 := by rw [edist_eq_one_iff_adj.mpr hab.symm, haz, add_comm]
              _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl
          have hge : ((d + 1 : ℕ) : ℕ∞) + 1 ≤ H.edist b₀ z + 1 := by
            rw [← hb0w]
            calc H.edist b₀ w ≤ H.edist b₀ z + H.edist z w := H.edist_triangle
              _ = H.edist b₀ z + 1 := by rw [edist_eq_one_iff_adj.mpr hzw]
          exact le_antisymm hle
            ((WithTop.add_le_add_iff_right (ENat.natCast_ne_top 1)).mp hge)
        exact ⟨z, ⟨haz, hb0z⟩, hzw, haw, hb0w⟩
      · rintro ⟨z, _, _, haw, hb0w⟩
        exact ⟨haw, hb0w⟩
    change #(L (d + 1)) = b ^ (d + 1)
    rw [hL_succ, Finset.card_biUnion hdisj_ch, Finset.sum_congr rfl hchild_card,
      Finset.sum_const, smul_eq_mul, hih, pow_succ]

/-- In `H.lineGraph`, if `H` is `(b + 1)`-regular (`2 ≤ b`) and has extended girth `≥ 4 * t + 3`,
then for every edge `e₀ : H.edgeSet` and every `1 ≤ s ≤ t`, the closed `s`-neighbourhood
`closedTNeigh H.lineGraph s e₀` spans at least `b ^ (s + 1)` edges of `H.lineGraph`. -/
lemma lineGraph_closedTNeigh_edges_ge {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [Fintype H.lineGraph.edgeSet]
    {b t : ℕ} (hb : 2 ≤ b)
    (hreg : H.IsRegularOfDegree (b + 1)) (heg : ((4 * t + 3 : ℕ) : ℕ∞) ≤ H.egirth)
    (e₀ : H.edgeSet) {s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t)
    [DecidablePred fun edge : Sym2 H.edgeSet ↦ ∀ e ∈ edge, e ∈ closedTNeigh H.lineGraph s e₀] :
    b ^ (s + 1) ≤ #(H.lineGraph.edgeFinset.filter fun edge ↦
      ∀ e ∈ edge, e ∈ closedTNeigh H.lineGraph s e₀) := by
  classical
  convert_to b ^ (s + 1) ≤
    #(@SimpleGraph.edgeFinset _ H.lineGraph (Fintype.ofFinite _) |>.filter fun edge ↦
      ∀ e ∈ edge, e ∈ closedTNeigh H.lineGraph s e₀) using 1
  · congr 1; ext edge; simp [mem_edgeFinset]
  rcases e₀ with ⟨e₀_val, he₀⟩
  induction e₀_val using Sym2.inductionOn with
  | hf x₀ y₀ =>
    rw [mem_edgeSet] at he₀
    let U : ℕ → Finset V := fun d ↦
      Finset.univ.filter fun z ↦ H.edist x₀ z = d ∧ H.edist y₀ z = d + 1
    let W : ℕ → Finset V := fun d ↦
      Finset.univ.filter fun z ↦ H.edist y₀ z = d ∧ H.edist x₀ z = d + 1
    have hU_card : ∀ d < s, #(U d) = b ^ d := fun d hd ↦
      tree_layer_card H hreg heg he₀ d (by omega)
    have hW_card : ∀ d < s, #(W d) = b ^ d := fun d hd ↦
      tree_layer_card H hreg heg he₀.symm d (by omega)
    let centers : Finset V := (Finset.range s).biUnion fun d ↦ U d ∪ W d
    have hcenters_card : #centers = 2 * ∑ d ∈ Finset.range s, b ^ d := by
      have hdisj_range : ((Finset.range s : Finset ℕ) : Set ℕ).PairwiseDisjoint
          fun d ↦ U d ∪ W d := by
        intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [U, W, mem_union, mem_filter, mem_univ, true_and] at hz1 hz2
        rcases hz1 with ⟨h1x, h1y⟩ | ⟨h1y, h1x⟩ <;> rcases hz2 with ⟨h2x, h2y⟩ | ⟨h2y, h2x⟩
        · exact hne (Nat.cast_inj.mp (h1x.symm.trans h2x))
        · have h1 : d₁ = d₂ + 1 :=
            Nat.cast_inj.mp (by simpa [Nat.cast_add] using h1x.symm.trans h2x)
          have h2 : d₁ + 1 = d₂ :=
            Nat.cast_inj.mp (by simpa [Nat.cast_add] using h1y.symm.trans h2y)
          omega
        · have h1 : d₁ + 1 = d₂ :=
            Nat.cast_inj.mp (by simpa [Nat.cast_add] using h1x.symm.trans h2x)
          have h2 : d₁ = d₂ + 1 :=
            Nat.cast_inj.mp (by simpa [Nat.cast_add] using h1y.symm.trans h2y)
          omega
        · exact hne (Nat.cast_inj.mp (h1y.symm.trans h2y))
      have hdisj_UW : ∀ d : ℕ, Disjoint (U d) (W d) := by
        intro d
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [U, W, mem_filter, mem_univ, true_and] at hz1 hz2
        have h1 : d = d + 1 :=
          Nat.cast_inj.mp (by simpa [Nat.cast_add] using hz1.1.symm.trans hz2.2)
        omega
      rw [Finset.card_biUnion hdisj_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_range] at hd
      rw [Finset.card_union_of_disjoint (hdisj_UW d), hU_card d hd, hW_card d hd, two_mul]
    -- Map each incident edge of `z` to a vertex of `H.lineGraph`, and pairs of distinct incident
    -- neighbours of `z` to edges of `H.lineGraph`.
    let incEdge : V → V → H.edgeSet := fun z w ↦
      if hzw : H.Adj z w then ⟨s(z, w), hzw⟩ else ⟨s(x₀, y₀), he₀⟩
    let starEdges : V → Finset (Sym2 H.edgeSet) := fun z ↦
      ((H.neighborFinset z).offDiag).image fun p ↦ s(incEdge z p.1, incEdge z p.2)
    have hstar_card : ∀ z : V, #(starEdges z) = (b + 1) * b / 2 := by
      intro z
      let g : V × V → Sym2 H.edgeSet := fun p ↦ s(incEdge z p.1, incEdge z p.2)
      -- Each edge in `starEdges z` has exactly 2 preimages `(w₁, w₂)` and `(w₂, w₁)` in `offDiag`.
      have hfiber : ∀ e ∈ starEdges z,
          #((H.neighborFinset z).offDiag.filter fun p ↦ g p = e) = 2 := by
        intro e he
        simp only [starEdges, mem_image, mem_offDiag, mem_neighborFinset] at he
        rcases he with ⟨⟨w₁, w₂⟩, ⟨hzw1, hzw2, hw12⟩, rfl⟩
        have hfilt : ((H.neighborFinset z).offDiag.filter fun p ↦ g p = g (w₁, w₂)) =
            {(w₁, w₂), (w₂, w₁)} := by
          ext ⟨u₁, u₂⟩
          simp only [g, incEdge, mem_filter, mem_offDiag, mem_neighborFinset, mem_insert,
            mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hzu1, hzu2, hu12⟩, heq⟩
            simp only [hzu1, hzu2, hzw1, hzw2, ↓reduceDIte, Sym2.eq_iff] at heq
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hu1 : u₁ = w₁ := by
                rw [Subtype.ext_iff, Sym2.eq_iff] at h1
                rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
                · exact h
                · exact False.elim (H.loopless.irrefl z (h ▸ hzw1))
              have hu2 : u₂ = w₂ := by
                rw [Subtype.ext_iff, Sym2.eq_iff] at h2
                rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
                · exact h
                · exact False.elim (H.loopless.irrefl z (h ▸ hzw2))
              exact Or.inl ⟨hu1, hu2⟩
            · have hu1 : u₁ = w₂ := by
                rw [Subtype.ext_iff, Sym2.eq_iff] at h1
                rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
                · exact h
                · exact False.elim (H.loopless.irrefl z (h ▸ hzw2))
              have hu2 : u₂ = w₁ := by
                rw [Subtype.ext_iff, Sym2.eq_iff] at h2
                rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
                · exact h
                · exact False.elim (H.loopless.irrefl z (h ▸ hzw1))
              exact Or.inr ⟨hu1, hu2⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨hzw1, hzw2, hw12⟩, rfl⟩
            · exact ⟨⟨hzw2, hzw1, hw12.symm⟩, Sym2.eq_swap⟩
        rw [hfilt, Finset.card_pair (fun h ↦ hw12 (Prod.mk.inj h).1)]
      have hsum := Finset.card_eq_sum_card_fiberwise (f := g)
        (s := (H.neighborFinset z).offDiag) (t := starEdges z)
        (fun p hp ↦ Finset.mem_image_of_mem g hp)
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
        card_neighborFinset_eq_degree, hreg z] at hsum
      have hoff : (b + 1) * (b + 1) - (b + 1) = (b + 1) * b := by
        cases b with
        | zero => simp
        | succ b' =>
          have : (b' + 1 + 1) * (b' + 1 + 1) = (b' + 1 + 1) * (b' + 1) + (b' + 1 + 1) := by ring
          omega
      rw [hoff] at hsum
      omega
    have hstar_disj : (centers : Set V).PairwiseDisjoint starEdges := by
      intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro edge he1 he2
      simp only [starEdges, mem_image, mem_offDiag, mem_neighborFinset] at he1 he2
      rcases he1 with ⟨⟨u₁, u₂⟩, ⟨hz1u1, hz1u2, hu12⟩, rfl⟩
      rcases he2 with ⟨⟨v₁, v₂⟩, ⟨hz2v1, hz2v2, hv12⟩, heq⟩
      dsimp only at hu12 hv12
      simp only [incEdge, hz1u1, hz1u2, hz2v1, hz2v2, ↓reduceDIte, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext_iff, Sym2.eq_iff] at h1 h2
        rcases h1 with ⟨hz21, _⟩ | ⟨hz2_u1, _⟩
        · exact hne hz21.symm
        · rcases h2 with ⟨hz21, _⟩ | ⟨hz2_u2, _⟩
          · exact hne hz21.symm
          · exact hu12 (hz2_u1.symm.trans hz2_u2)
      · rw [Subtype.ext_iff, Sym2.eq_iff] at h1 h2
        rcases h1 with ⟨hz21, _⟩ | ⟨hz2_u2, _⟩
        · exact hne hz21.symm
        · rcases h2 with ⟨hz21, _⟩ | ⟨hz2_u1, _⟩
          · exact hne hz21.symm
          · exact hu12 (hz2_u1.symm.trans hz2_u2)
    -- Every `incEdge z w` for `z ∈ centers` and `H.Adj z w` lies in
    -- `closedTNeigh H.lineGraph s ⟨s(x₀, y₀), he₀⟩`.
    have hinc_mem_tneigh : ∀ z ∈ centers, ∀ w : V, H.Adj z w →
        incEdge z w ∈ closedTNeigh H.lineGraph s ⟨s(x₀, y₀), he₀⟩ := by
      -- First show that for any `a b₀` with `H.Adj a b₀`, if `H.edist a z ≤ d` and `d + 1 ≤ s`,
      -- then `H.lineGraph.edist ⟨s(a, b₀), hab₀⟩ (incEdge z w) ≤ s`.
      have hwalk_from_endpoint : ∀ {a b₀ : V} (hab₀ : H.Adj a b₀) {d : ℕ} {z w : V},
          H.edist a z = d → d + 1 ≤ s → H.Adj z w →
          H.lineGraph.edist ⟨s(a, b₀), hab₀⟩ (incEdge z w) ≤ s := by
        intro a b₀ hab₀ d z w haz hds hzw
        obtain ⟨q, hq_len⟩ :=
          exists_walk_of_edist_ne_top (by rw [haz]; exact ENat.natCast_ne_top _)
        have hq_d : q.length = d := Nat.cast_inj.mp (hq_len.trans haz)
        -- Build a walk in `H.lineGraph` from `⟨s(a, b₀), hab₀⟩` to `incEdge z w`
        -- of length `≤ d + 1`.
        have h_ind : ∀ {u z' : V} (r : H.Walk u z') (e_prev : H.edgeSet),
            u ∈ e_prev.val → H.Adj z' w →
            ∃ walk : H.lineGraph.Walk e_prev (incEdge z' w), walk.length ≤ r.length + 1 := by
          intro u z' r
          induction r with
          | @nil u₀ =>
            intro e_prev hu hzw'
            by_cases heq : e_prev = incEdge u₀ w
            · exact ⟨(Walk.nil : H.lineGraph.Walk _ _).copy heq.symm rfl, by simp⟩
            · have hadj : H.lineGraph.Adj e_prev (incEdge u₀ w) := by
                rw [lineGraph_adj_iff_exists]
                refine ⟨heq, u₀, hu, ?_⟩
                simp only [incEdge, hzw', ↓reduceDIte, Sym2.mem_mk_left]
              exact ⟨Walk.cons hadj Walk.nil, by simp⟩
          | @cons u₁ u₂ u₃ hu12 r' ihr =>
            intro e_prev hu1 hu3w
            let e_cur : H.edgeSet := ⟨s(u₁, u₂), hu12⟩
            obtain ⟨walk', hwalk'⟩ := ihr e_cur (Sym2.mem_mk_right u₁ u₂) hu3w
            by_cases heq : e_prev = e_cur
            · exact ⟨walk'.copy heq.symm rfl,
                by simp only [Walk.length_copy, Walk.length_cons]; omega⟩
            · have hadj : H.lineGraph.Adj e_prev e_cur := by
                rw [lineGraph_adj_iff_exists]
                exact ⟨heq, u₁, hu1, Sym2.mem_mk_left u₁ u₂⟩
              exact ⟨Walk.cons hadj walk', by simp only [Walk.length_cons]; omega⟩
        obtain ⟨walk, hwalk⟩ := h_ind q ⟨s(a, b₀), hab₀⟩ (Sym2.mem_mk_left a b₀) hzw
        calc H.lineGraph.edist ⟨s(a, b₀), hab₀⟩ (incEdge z w)
            ≤ walk.length := walk.edist_le
          _ ≤ (s : ℕ∞) := Nat.cast_le.mpr (by omega)
      intro z hz w hzw
      rw [mem_closedTNeigh_iff]
      simp only [centers, U, W, mem_biUnion, mem_range, mem_union, mem_filter, mem_univ,
        true_and] at hz
      rcases hz with ⟨d, hds, ⟨hxz, _⟩ | ⟨hyz, _⟩⟩
      · exact hwalk_from_endpoint he₀ hxz (by omega) hzw
      · have hsym : (⟨s(x₀, y₀), he₀⟩ : H.edgeSet) = ⟨s(y₀, x₀), he₀.symm⟩ :=
          Subtype.ext (Sym2.eq_swap)
        rw [hsym]
        exact hwalk_from_endpoint he₀.symm hyz (by omega) hzw
    have hsub : centers.biUnion starEdges ⊆
        H.lineGraph.edgeFinset.filter fun edge ↦ ∀ e ∈ edge, e ∈ closedTNeigh H.lineGraph s
          ⟨s(x₀, y₀), he₀⟩ := by
      intro edge hedge
      simp only [mem_biUnion, starEdges, mem_image, mem_offDiag, mem_neighborFinset] at hedge
      rcases hedge with ⟨z, hz, ⟨w₁, w₂⟩, ⟨hzw1, hzw2, hw12⟩, rfl⟩
      dsimp only at hw12
      simp only [mem_filter, mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      refine ⟨?_, hinc_mem_tneigh z hz w₁ hzw1, hinc_mem_tneigh z hz w₂ hzw2⟩
      rw [mem_edgeSet, lineGraph_adj_iff_exists]
      refine ⟨?_, z, ?_, ?_⟩
      · intro h
        simp only [incEdge, hzw1, hzw2, ↓reduceDIte] at h
        rw [Subtype.ext_iff, Sym2.eq_iff] at h
        rcases h with ⟨_, hw21⟩ | ⟨hzw_eq, _⟩
        · exact hw12 hw21
        · exact H.loopless.irrefl z (hzw_eq ▸ hzw2)
      · simp [incEdge, hzw1]
      · simp [incEdge, hzw2]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_biUnion hstar_disj, Finset.sum_congr rfl fun z _ ↦ hstar_card z,
      Finset.sum_const, smul_eq_mul, hcenters_card] at hcard_le
    -- Since `s ≥ 1` and `b ≥ 2`, `2 * (∑ d ∈ range s, b^d) * ((b + 1) * b / 2) ≥ b^(s + 1)`.
    have hsum_ge : b ^ (s - 1) ≤ ∑ d ∈ Finset.range s, b ^ d :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have heven : 2 ∣ (b + 1) * b := by
      rcases Nat.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨(b + 1) * k, by rw [hk]; ring⟩
      · exact ⟨(k + 1) * b, by rw [hk]; ring⟩
    have hdiv2 : 2 * ((b + 1) * b / 2) = (b + 1) * b := Nat.mul_div_cancel' heven
    have hmul_assoc : 2 * (∑ d ∈ Finset.range s, b ^ d) * ((b + 1) * b / 2) =
        (∑ d ∈ Finset.range s, b ^ d) * ((b + 1) * b) := by
      calc 2 * (∑ d ∈ Finset.range s, b ^ d) * ((b + 1) * b / 2)
          = (∑ d ∈ Finset.range s, b ^ d) * (2 * ((b + 1) * b / 2)) := by ring
        _ = (∑ d ∈ Finset.range s, b ^ d) * ((b + 1) * b) := by rw [hdiv2]
    have hpow_le : b ^ (s + 1) ≤ b ^ (s - 1) * ((b + 1) * b) := by
      have hs_eq : s + 1 = (s - 1) + 2 := by omega
      rw [hs_eq, pow_add, sq]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    calc b ^ (s + 1)
        ≤ b ^ (s - 1) * ((b + 1) * b) := hpow_le
      _ ≤ (∑ d ∈ Finset.range s, b ^ d) * ((b + 1) * b) := Nat.mul_le_mul_right _ hsum_ge
      _ = 2 * (∑ d ∈ Finset.range s, b ^ d) * ((b + 1) * b / 2) := hmul_assoc.symm
      _ ≤ _ := by convert hcard_le

end PackingConstruction

end Papers.arxiv_2312_08777
