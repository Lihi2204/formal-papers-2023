module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "On exterior powers of
   reflection representations", arXiv:2306.16946, https://arxiv.org/abs/2306.16946, DOI:
   https://doi.org/10.1017/S0004972723000965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Graph Moves and Non-Separating Vertices in Induced Subgraphs

This module formalizes Section 4 of Hongsheng Hu,
*On exterior powers of reflection representations* (`arXiv:2306.16946`):

1. `IsGraphMove`: single-edge vertex replacement `I' = (I \ {r}) ∪ {t}` (`r ∈ I`, `t ∉ I`,
   `G.Adj r t`) on finite vertex subsets.
2. `lem_move`: in a connected simple graph, any two finite subsets `I, J : Finset V` of equal
   cardinality are related by a finite sequence of graph moves (`Relation.ReflTransGen`).
3. `lem_graph_delete`: in a finite connected simple graph `G`, if `I : Finset V` has `2 ≤ I.card`
   and every vertex outside `I` is adjacent to either `0` or at least `2` vertices of `I`, then
   there exists `s ∈ I` such that the induced subgraph `G.induce ({s}ᶜ : Set V)` is connected.
4. `exists_connected_induce_compl_singleton`: the `I = univ` specialization (Remark 4.5).

## Main declarations

- `Papers.arxiv_2306_16946.IsGraphMove`
- `Papers.arxiv_2306_16946.IsGraphMove.card_eq`
- `Papers.arxiv_2306_16946.lem_move`
- `Papers.arxiv_2306_16946.lem_graph_delete`
- `Papers.arxiv_2306_16946.exists_connected_induce_compl_singleton`

## Source correspondence

- `exterior-powers.tex`:
  - `\label{def-subgraph}`: `SimpleGraph.induce`
  - `\label{def-move}`: `IsGraphMove`, `IsGraphMove.card_eq`
  - `\label{lem-move}`: `lem_move`
  - `\label{lem-graph-delete}`: `lem_graph_delete`, `exists_connected_induce_compl_singleton`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_16946

section GraphMove

variable {V : Type*}

/-- **Definition 4.2 (`\ref{def-move}`)**: `I'` is obtained from `I` by a *move* in `G` if
`I' = (I \ {r}) ∪ {t}` for some `r ∈ I` and `t ∉ I` adjacent in `G`. -/
def IsGraphMove [DecidableEq V] (G : SimpleGraph V) (I I' : Finset V) : Prop :=
  ∃ r ∈ I, ∃ t ∉ I, G.Adj r t ∧ I' = insert t (I.erase r)

/-- Unfolding equation for `IsGraphMove`. -/
theorem isGraphMove_def [DecidableEq V] (G : SimpleGraph V) (I I' : Finset V) :
    IsGraphMove G I I' ↔ ∃ r ∈ I, ∃ t ∉ I, G.Adj r t ∧ I' = insert t (I.erase r) :=
  Iff.rfl

/-- A graph move preserves the cardinality of the vertex subset. -/
theorem IsGraphMove.card_eq [DecidableEq V] {G : SimpleGraph V} {I I' : Finset V}
    (h : IsGraphMove G I I') : I'.card = I.card := by
  obtain ⟨r, hr, t, ht, -, rfl⟩ := h
  have ht_erase : t ∉ I.erase r := fun hmem ↦ ht (Finset.mem_of_mem_erase hmem)
  rw [Finset.card_insert_of_notMem ht_erase, Finset.card_erase_of_mem hr]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨r, hr⟩)

/-- Moving a vertex `r ∈ I` to `t ∉ I` along any walk in `G` is a composition of graph moves. -/
private theorem reflTransGen_isGraphMove_of_walk [DecidableEq V] {G : SimpleGraph V}
    {r t : V} (p : G.Walk r t) :
    ∀ {I : Finset V}, r ∈ I → t ∉ I →
      Relation.ReflTransGen (IsGraphMove G) I (insert t (I.erase r)) := by
  induction p with
  | nil =>
    intro I hr ht
    exact absurd hr ht
  | @cons r u t hadj q ih =>
    intro I hr ht
    by_cases hu : u ∈ I
    · -- `u` is already in `I`: first move `u` to `t`, then move `r` to `u`.
      have h1 : Relation.ReflTransGen (IsGraphMove G) I (insert t (I.erase u)) :=
        ih hu ht
      set I₁ := insert t (I.erase u)
      have hru : r ≠ u := hadj.ne
      have hrt : r ≠ t := fun hrt ↦ ht (hrt ▸ hr)
      have hrI₁ : r ∈ I₁ :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hru, hr⟩)
      have huI₁ : u ∉ I₁ := by
        simp only [I₁, Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
          or_false]
        exact fun hut ↦ ht (hut ▸ hu)
      have hstep : IsGraphMove G I₁ (insert u (I₁.erase r)) :=
        ⟨r, hrI₁, u, huI₁, hadj, rfl⟩
      have heq : insert u (I₁.erase r) = insert t (I.erase r) := by
        ext x
        simp only [I₁, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hxr, rfl | ⟨_, hxI⟩⟩)
          · exact Or.inr ⟨hru.symm, hu⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxr, hxI⟩
        · rintro (rfl | ⟨hxr, hxI⟩)
          · exact Or.inr ⟨hrt.symm, Or.inl rfl⟩
          · by_cases hxu : x = u
            · exact Or.inl hxu
            · exact Or.inr ⟨hxr, Or.inr ⟨hxu, hxI⟩⟩
      exact h1.tail (heq ▸ hstep)
    · -- `u ∉ I`: move `r` to `u` first, then (if `u ≠ t`) move `u` to `t`.
      have hstep : IsGraphMove G I (insert u (I.erase r)) :=
        ⟨r, hr, u, hu, hadj, rfl⟩
      by_cases hut : u = t
      · subst hut
        exact Relation.ReflTransGen.single hstep
      · set I₁ := insert u (I.erase r)
        have huI₁ : u ∈ I₁ := Finset.mem_insert_self u _
        have htI₁ : t ∉ I₁ := by
          simp [I₁, Ne.symm hut, ht]
        have h2 : Relation.ReflTransGen (IsGraphMove G) I₁ (insert t (I₁.erase u)) :=
          ih huI₁ htI₁
        have heq : insert t (I₁.erase u) = insert t (I.erase r) := by
          have hu_erase : u ∉ I.erase r := fun hmem ↦ hu (Finset.mem_of_mem_erase hmem)
          rw [Finset.erase_insert hu_erase]
        exact (Relation.ReflTransGen.single hstep).trans (heq ▸ h2)

/-- **Lemma 4.3 (`\ref{lem-move}`)**: in a connected simple graph, any two finite vertex subsets
of equal cardinality can be transformed into one another by finitely many graph moves. -/
theorem lem_move [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {I J : Finset V} (hcard : I.card = J.card) :
    Relation.ReflTransGen (IsGraphMove G) I J := by
  suffices ∀ (m : ℕ) (I : Finset V), I.card = J.card → J.card - (I ∩ J).card = m →
      Relation.ReflTransGen (IsGraphMove G) I J from
    this (J.card - (I ∩ J).card) I hcard rfl
  intro m
  induction m with
  | zero =>
    intro I hIJ hm
    have hle : (I ∩ J).card ≤ J.card := Finset.card_le_card Finset.inter_subset_right
    have hcard_eq : (I ∩ J).card = J.card := by omega
    have hIJ_eq : I ∩ J = J := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hJI_sub : J ⊆ I := Finset.inter_eq_right.mp hIJ_eq
    have heq : I = J := (Finset.eq_of_subset_of_card_le hJI_sub (by omega)).symm
    subst heq
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro I hIJ hm
    have hne : I ≠ J := by
      rintro rfl
      rw [Finset.inter_self, Nat.sub_self] at hm
      exact Nat.succ_ne_zero m hm.symm
    have hnot_sub : ¬ J ⊆ I := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨t, htJ, htI⟩ := Finset.not_subset.mp hnot_sub
    have hnot_sub' : ¬ I ⊆ J := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨r, hrI, hrJ⟩ := Finset.not_subset.mp hnot_sub'
    obtain ⟨p⟩ := hG r t
    set I' := insert t (I.erase r)
    have hmove : Relation.ReflTransGen (IsGraphMove G) I I' :=
      reflTransGen_isGraphMove_of_walk p hrI htI
    have hI'_card : I'.card = J.card := by
      have ht_erase : t ∉ I.erase r := fun hmem ↦ htI (Finset.mem_of_mem_erase hmem)
      rw [Finset.card_insert_of_notMem ht_erase, Finset.card_erase_of_mem hrI]
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨r, hrI⟩
      omega
    have hinter_eq : I' ∩ J = insert t (I ∩ J) := by
      ext x
      simp only [I', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hxI⟩, hxJ⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxI, hxJ⟩
      · rintro (rfl | ⟨hxI, hxJ⟩)
        · exact ⟨Or.inl rfl, htJ⟩
        · exact ⟨Or.inr ⟨fun hxr ↦ hrJ (hxr ▸ hxJ), hxI⟩, hxJ⟩
    have ht_not_inter : t ∉ I ∩ J := fun hmem ↦ htI (Finset.mem_inter.mp hmem).1
    have hinter_card : (I' ∩ J).card = (I ∩ J).card + 1 := by
      rw [hinter_eq, Finset.card_insert_of_notMem ht_not_inter]
    have hm' : J.card - (I' ∩ J).card = m := by omega
    exact hmove.trans (ih I' hI'_card hm')

end GraphMove

section GraphDelete

variable {V : Type*}

private theorem exists_walk_length_lt_of_mem_support {G : SimpleGraph V}
    {r s s' : V} (w : G.Walk r s') (hmem : s ∈ w.support) (hrs : s ≠ r) :
    ∃ w₂ : G.Walk s s', w₂.length < w.length := by
  induction w with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
    exact absurd hmem hrs
  | @cons r u s' hadj w' ih =>
    have hmem' : s ∈ w'.support := by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
      exact hmem.resolve_left hrs
    by_cases hsu : s = u
    · subst hsu
      exact ⟨w', by simp⟩
    · obtain ⟨w₂, hlt⟩ := ih hmem' hsu
      exact ⟨w₂, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- **Lemma 4.4 (`\ref{lem-graph-delete}`)**: let `G` be a connected simple graph and
`I : Finset V` with `2 ≤ I.card`. Suppose every `t ∉ I` is adjacent either to no vertex of `I`
or to at least two distinct vertices of `I`. Then there exists `s ∈ I` such that the induced
subgraph `G.induce ({s}ᶜ : Set V)` is connected. -/
theorem lem_graph_delete {G : SimpleGraph V} (hG : G.Connected) {I : Finset V}
    (hI_card : 2 ≤ I.card)
    (hI_adj : ∀ t ∉ I, (∀ r ∈ I, ¬ G.Adj r t) ∨
      (∃ r ∈ I, ∃ r' ∈ I, r ≠ r' ∧ G.Adj r t ∧ G.Adj r' t)) :
    ∃ s ∈ I, (G.induce ({s}ᶜ : Set V)).Connected := by
  classical
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hprod_ne : (I ×ˢ I).Nonempty := hI_ne.product hI_ne
  obtain ⟨⟨s, s'⟩, hss'_mem, hmax⟩ :=
    Finset.exists_max_image (I ×ˢ I) (fun q : V × V ↦ G.dist q.1 q.2) hprod_ne
  have hsI : s ∈ I := (Finset.mem_product.mp hss'_mem).1
  have hs'I : s' ∈ I := (Finset.mem_product.mp hss'_mem).2
  have hs_ne_s' : s ≠ s' := by
    rintro rfl
    obtain ⟨s₁, hs₁I, hs₁s⟩ := Finset.exists_mem_ne hI_card s
    have hle : G.dist s s₁ ≤ G.dist s s :=
      hmax (s, s₁) (Finset.mem_product.mpr ⟨hsI, hs₁I⟩)
    rw [SimpleGraph.dist_self] at hle
    have hpos : 0 < G.dist s s₁ := (hG s s₁).pos_dist_of_ne hs₁s.symm
    omega
  -- Claim 1: every `r ∈ I \ {s}` is reachable from `s'` in `G.induce ({s}ᶜ)`.
  have hclaim1 : ∀ r ∈ I, ∀ hrs : r ≠ s,
      (G.induce ({s}ᶜ : Set V)).Reachable ⟨s', hs_ne_s'.symm⟩ ⟨r, hrs⟩ := by
    intro r hrI hrs
    obtain ⟨w, hw⟩ := (hG r s').exists_walk_length_eq_dist
    have hs_not_w : s ∉ w.support := by
      intro hmem
      obtain ⟨w₂, hlt⟩ := exists_walk_length_lt_of_mem_support w hmem hrs.symm
      have hdist_le : G.dist s s' ≤ w₂.length := SimpleGraph.dist_le w₂
      have hle_max : G.dist r s' ≤ G.dist s s' :=
        hmax (r, s') (Finset.mem_product.mpr ⟨hrI, hs'I⟩)
      omega
    let w' : (G.induce ({s}ᶜ : Set V)).Walk ⟨r, hrs⟩ ⟨s', hs_ne_s'.symm⟩ :=
      w.induce ({s}ᶜ : Set V) fun v hv hvs ↦ hs_not_w (hvs ▸ hv)
    exact w'.reachable.symm
  -- Claim 2: every `t ≠ s` is reachable from `s'` in `G.induce ({s}ᶜ)`.
  have hclaim2 : ∀ (d : ℕ) (t : V) (hts : t ≠ s), G.dist t s = d →
      (G.induce ({s}ᶜ : Set V)).Reachable ⟨s', hs_ne_s'.symm⟩ ⟨t, hts⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro t hts hdist
      by_cases htI : t ∈ I
      · exact hclaim1 t htI hts
      · obtain ⟨w, hw⟩ := (hG t s).exists_walk_length_eq_dist
        cases w with
        | nil => exact absurd rfl hts
        | @cons _ u _ hadj w' =>
          have hdist_u : G.dist u s < d := by
            have hle : G.dist u s ≤ w'.length := SimpleGraph.dist_le w'
            simp only [SimpleGraph.Walk.length_cons] at hw
            omega
          by_cases hus : u = s
          · subst hus
            rcases hI_adj t htI with hno | ⟨r, hrI, r', hr'I, hrr', hrt, hr't⟩
            · exact absurd hadj.symm (hno u hsI)
            · by_cases hru : r = u
              · subst hru
                have hr'u : r' ≠ r := hrr'.symm
                have hreach_r' := hclaim1 r' hr'I hr'u
                have hadj_ind : (G.induce ({r}ᶜ : Set V)).Adj ⟨r', hr'u⟩ ⟨t, hts⟩ := hr't
                exact hreach_r'.trans hadj_ind.reachable
              · have hreach_r := hclaim1 r hrI hru
                have hadj_ind : (G.induce ({u}ᶜ : Set V)).Adj ⟨r, hru⟩ ⟨t, hts⟩ := hrt
                exact hreach_r.trans hadj_ind.reachable
          · have hreach_u := ih (G.dist u s) hdist_u u hus rfl
            have hadj_ind : (G.induce ({s}ᶜ : Set V)).Adj ⟨u, hus⟩ ⟨t, hts⟩ := hadj.symm
            exact hreach_u.trans hadj_ind.reachable
  refine ⟨s, hsI, ?_⟩
  have : Nonempty ({s}ᶜ : Set V) := ⟨⟨s', hs_ne_s'.symm⟩⟩
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  exact (hclaim2 (G.dist a.1 s) a.1 a.2 rfl).symm.trans (hclaim2 (G.dist b.1 s) b.1 b.2 rfl)

/-- **Remark 4.5**: every finite connected simple graph on at least two vertices has a
non-separating vertex `s` whose deletion leaves a connected induced subgraph. -/
theorem exists_connected_induce_compl_singleton [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ s : V, (G.induce ({s}ᶜ : Set V)).Connected := by
  obtain ⟨s, -, hs⟩ := lem_graph_delete hG (I := Finset.univ) (by simpa using hcard)
    fun t ht ↦ absurd (Finset.mem_univ t) ht
  exact ⟨s, hs⟩

end GraphDelete

end Papers.arxiv_2306_16946
