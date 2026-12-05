module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhanyamol Antony, Anita Das, Shirish
   Gosavi, Dalu Jacob, Shashanka Kulamarva, "Spanning caterpillar in biconvex bipartite graphs",
   arXiv:2312.10956, https://arxiv.org/abs/2312.10956v1, DOI:
   https://doi.org/10.1016/j.dam.2024.05.016. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.DominatingPath
public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.Basic
public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.Permutation
public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.StraightOrdering
public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.StraightPath
public import PaperLib.Combinatorics.SimpleGraph.BurningBound

/-!
# Spanning Caterpillar in Biconvex Bipartite Graphs

Formalization of the main theorem (`thm:BiconBipCaterpillar`), its complete case-by-case proof,
and its bipartite-permutation and chain-graph corollaries from `arXiv:2312.10956v1`.

## Main declarations

- `Papers.arxiv_2312_10956.spanning_caterpillar_of_card_le_six`: small-graph case `n ≤ 6`.
- `Papers.arxiv_2312_10956.spanning_caterpillar_of_singleton_part`: singleton-part star case.
- `Papers.arxiv_2312_10956.spanning_caterpillar_case2_1_1`,
  `Papers.arxiv_2312_10956.spanning_caterpillar_case2_1_2`,
  `Papers.arxiv_2312_10956.spanning_caterpillar_case2_1`: common-neighbor end-pair cases.
- `Papers.arxiv_2312_10956.claim_y0_lt_y1`,
  `Papers.arxiv_2312_10956.spanning_caterpillar_subgraphs_G0_G1_connected`,
  `Papers.arxiv_2312_10956.spanning_caterpillar_case2_2_1`,
  `Papers.arxiv_2312_10956.spanning_caterpillar_case2_2_2`,
  `Papers.arxiv_2312_10956.spanning_caterpillar_case2_2`,
  `Papers.arxiv_2312_10956.spanning_caterpillar_case2`: disjoint endpoint-neighborhood cases.
- `Papers.arxiv_2312_10956.thm_BiconBipCaterpillar`,
  `Papers.arxiv_2312_10956.thm_BiconBipCaterpillar_le`,
  `Papers.arxiv_2312_10956.cor_bipartite_permutation_spanning_caterpillar`,
  `Papers.arxiv_2312_10956.cor_chain_graph_spanning_caterpillar`: main theorem and corollaries.

## Source correspondence

`Sections/Introduction.tex` and
`Sections/Biconvex.tex`:
- `\label{thm:BiconBipCaterpillar}` and Section 2 (`n ≤ 6`, Case 1, Case 2.1.1, Case 2.1.2,
  Case 2.2.1, Claim, `G_0 = G - A_1`, `G_1 = G - A_0`, Case 2.2.2).
- Section 1 and Section 3 subclass transfer to
  bipartite permutation graphs and chain graphs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10956

open SimpleGraph

/-! ### 1. Spanning Tree Transfer, Small Graphs (`n ≤ 6`), and Singleton-Part Stars -/

section SmallAndSingleton

private lemma exists_isSpanning_isCaterpillar_of_le {V : Type*} {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsCaterpillar) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  let H : G.Subgraph :=
    { verts := Set.univ
      Adj := T.Adj
      adj_sub := @hTG
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := T.symm }
  let e : T ≃g H.coe :=
    { toEquiv := (Equiv.Set.univ V).symm
      map_rel_iff' := Iff.rfl }
  exact ⟨H, Subgraph.isSpanning_iff.mpr rfl, e.isCaterpillar_iff.mp hT⟩

private lemma exists_isSpanning_isCaterpillar_of_dominating_walk {V : Type*}
    {G : SimpleGraph V} (hconn : G.Connected) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hdom : ∀ w : V, w ∈ p.support ∨ ∃ y ∈ p.support, G.Adj w y) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  have : Nonempty V := hconn.nonempty
  exact hp.exists_isSpanning_isCaterpillar hdom

/-- Small-order case: every finite connected simple graph on at most `6` vertices admits a
spanning caterpillar. -/
theorem spanning_caterpillar_of_card_le_six {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : Nat.card V ≤ 6) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  exact exists_isSpanning_isCaterpillar_of_le hTG (hT.isCaterpillar_of_natCard_le_six hcard)

private lemma natCard_add_natCard_eq {V : Type*} [Finite V] {A B : Set V}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Set.univ) :
    Nat.card A + Nat.card B = Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦
        if hv : v ∈ A then .inl ⟨v, hv⟩
        else .inr ⟨v, ((Set.mem_union _ _ _).mp (huniv ▸ Set.mem_univ v)).resolve_left hv⟩
      left_inv := fun s ↦ by
        rcases s with a | b
        · simp [a.2]
        · have hbA : b.1 ∉ A := Set.disjoint_right.mp hdisj b.2
          simp [hbA]
      right_inv := fun v ↦ by
        by_cases hv : v ∈ A <;> simp [hv] }

private lemma spanning_caterpillar_of_singleton_left {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hconn : G.Connected) (hn : 7 ≤ Nat.card V) (hA1 : Nat.card A = 1) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  have hsum : Nat.card A + Nat.card B = Nat.card V := natCard_add_natCard_eq hbip.disjoint huniv
  have hB6 : 6 ≤ Nat.card B := by omega
  have hB_ne : B.Nonempty := by
    by_contra hB
    rw [Set.not_nonempty_iff_eq_empty] at hB
    simp [hB] at hB6
  obtain ⟨ha₁_sub, ⟨a₁⟩⟩ := Nat.card_eq_one_iff_unique.mp hA1
  have ha₁_uniq : ∀ a : A, a = a₁ := fun a ↦ @Subsingleton.elim A ha₁_sub a a₁
  have hA_ne : A.Nonempty := ⟨a₁.1, a₁.2⟩
  have hG_eq : G = starGraph a₁.1 := by
    ext u v
    constructor
    · intro huv
      rcases hbip.mem_of_adj huv with ⟨huA, _⟩ | ⟨_, hvA⟩
      · have hu_eq : u = a₁.1 := congrArg Subtype.val (ha₁_uniq ⟨u, huA⟩)
        exact starGraph_adj.mpr ⟨G.ne_of_adj huv, Or.inl hu_eq⟩
      · have hv_eq : v = a₁.1 := congrArg Subtype.val (ha₁_uniq ⟨v, hvA⟩)
        exact starGraph_adj.mpr ⟨G.ne_of_adj huv, Or.inr hv_eq⟩
    · intro huv
      rw [starGraph_adj] at huv
      rcases huv with ⟨hne, rfl | rfl⟩
      · have hvA : v ∉ A := fun hvA ↦ hne (congrArg Subtype.val (ha₁_uniq ⟨v, hvA⟩)).symm
        have hvB : v ∈ B := ((Set.mem_union _ _ _).mp (huniv ▸ Set.mem_univ v)).resolve_left hvA
        obtain ⟨a, haA, hav⟩ := hbip.exists_adj_mem_left_of_connected hconn hA_ne hvB
        have ha_eq : a = a₁.1 := congrArg Subtype.val (ha₁_uniq ⟨a, haA⟩)
        exact (ha_eq ▸ hav)
      · have huA : u ∉ A := fun huA ↦ hne (congrArg Subtype.val (ha₁_uniq ⟨u, huA⟩))
        have huB : u ∈ B := ((Set.mem_union _ _ _).mp (huniv ▸ Set.mem_univ u)).resolve_left huA
        obtain ⟨a, haA, hau⟩ := hbip.exists_adj_mem_left_of_connected hconn hA_ne huB
        have ha_eq : a = a₁.1 := congrArg Subtype.val (ha₁_uniq ⟨a, haA⟩)
        exact (ha_eq ▸ hau).symm
  have hcat : G.IsCaterpillar := hG_eq ▸ isCaterpillar_starGraph a₁.1
  exact exists_isSpanning_isCaterpillar_of_le le_rfl hcat

/-- Singleton-part case: if `G` is a finite connected bipartite graph of order at least `7` with a
bipartition `(A, B)` in which one part has cardinality `1`, then `G` is a star and admits a
spanning caterpillar. -/
theorem spanning_caterpillar_of_singleton_part {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hconn : G.Connected) (hn : 7 ≤ Nat.card V) (h1 : Nat.card A = 1 ∨ Nat.card B = 1) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  rcases h1 with hA1 | hB1
  · exact spanning_caterpillar_of_singleton_left hbip huniv hconn hn hA1
  · exact spanning_caterpillar_of_singleton_left hbip.symm (Set.union_comm A B ▸ huniv)
      hconn hn hB1

end SmallAndSingleton

/-! ### 2. Case 2.1: Common-Neighbor End-Pairs -/

section Case21

private lemma one_le_natCard_parts_of_two_le_card {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} (hbip : G.IsBipartiteWith A B) (hconn : G.Connected) (hcard : 2 ≤ Nat.card V) :
    1 ≤ Nat.card A ∧ 1 ≤ Nat.card B := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn.preconnected u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ huw _ =>
    have hAB : (u ∈ A ∧ w ∈ B) ∨ (u ∈ B ∧ w ∈ A) := hbip.mem_of_adj huw
    have hAne : A.Nonempty := hAB.elim (fun h ↦ ⟨u, h.1⟩) (fun h ↦ ⟨w, h.2⟩)
    have hBne : B.Nonempty := hAB.elim (fun h ↦ ⟨w, h.2⟩) (fun h ↦ ⟨u, h.1⟩)
    have hA_pos : 0 < Nat.card A := by
      have : Nonempty A := ⟨hAne.some, hAne.some_mem⟩
      exact Nat.card_pos
    have hB_pos : 0 < Nat.card B := by
      have : Nonempty B := ⟨hBne.some, hBne.some_mem⟩
      exact Nat.card_pos
    exact ⟨hA_pos, hB_pos⟩

private lemma exists_extremum_left {α : Type*} [Finite α] [LinearOrder α] (h2 : 2 ≤ Nat.card α) :
    ∃ x₁ xₙ : α, x₁ < xₙ ∧ (∀ x : α, x₁ ≤ x) ∧ ∀ x : α, x ≤ xₙ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hne : (Finset.univ : Finset α).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card]
    omega
  refine ⟨Finset.univ.min' hne, Finset.univ.max' hne, ?_,
    fun x ↦ Finset.min'_le _ x (Finset.mem_univ x),
    fun x ↦ Finset.le_max' _ x (Finset.mem_univ x)⟩
  by_contra hle
  push Not at hle
  have hss : Subsingleton α := ⟨fun x y ↦ by
    have h1 := Finset.min'_le _ x (Finset.mem_univ x)
    have h2' := Finset.le_max' _ x (Finset.mem_univ x)
    have h3 := Finset.min'_le _ y (Finset.mem_univ y)
    have h4 := Finset.le_max' _ y (Finset.mem_univ y)
    exact le_antisymm (le_trans h2' (le_trans hle h3)) (le_trans h4 (le_trans hle h1))⟩
  have hle1 : Fintype.card α ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hss
  rw [Nat.card_eq_fintype_card] at h2
  omega

private lemma exists_first_neighbor_left {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] (hb : G.IsBipartiteWith A B) (hconn : G.Connected)
    (hA : A.Nonempty) (b : B) :
    ∃ a_f : A, G.Adj a_f.1 b.1 ∧ ∀ a : A, G.Adj a.1 b.1 → a_f ≤ a := by
  classical
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨a₀, ha₀, hadj₀⟩ := hb.exists_adj_mem_left_of_connected hconn hA b.2
  let S : Finset A := Finset.univ.filter fun a : A ↦ G.Adj a.1 b.1
  have hS : S.Nonempty := ⟨⟨a₀, ha₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₀⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun a ha ↦ ?_⟩
  exact Finset.min'_le S a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

private lemma exists_last_neighbor_left {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] (hb : G.IsBipartiteWith A B) (hconn : G.Connected)
    (hA : A.Nonempty) (b : B) :
    ∃ a_l : A, G.Adj a_l.1 b.1 ∧ ∀ a : A, G.Adj a.1 b.1 → a ≤ a_l := by
  classical
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨a₀, ha₀, hadj₀⟩ := hb.exists_adj_mem_left_of_connected hconn hA b.2
  let S : Finset A := Finset.univ.filter fun a : A ↦ G.Adj a.1 b.1
  have hS : S.Nonempty := ⟨⟨a₀, ha₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₀⟩⟩
  refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun a ha ↦ ?_⟩
  exact Finset.le_max' S a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

/-- Common-neighbor end-pairs subcase when both `(a₁, a_{n₁})` and `(b₁, b_{n₂})` admit common
neighbors `b_c ∈ B` and `a_c ∈ A`: the single edge `a_c — b_c` is a dominating path and yields a
spanning caterpillar. -/
theorem spanning_caterpillar_case2_1_1 {V : Type*} {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B)
    (hconn : G.Connected) {a₁ aₙ₁ : A} (ha₁ : ∀ a : A, a₁ ≤ a) (haₙ₁ : ∀ a : A, a ≤ aₙ₁)
    {b₁ bₙ₂ : B} (hb₁ : ∀ b : B, b₁ ≤ b) (hbₙ₂ : ∀ b : B, b ≤ bₙ₂)
    {b_c : B} (hb_c₁ : G.Adj a₁.1 b_c.1) (hb_cₙ : G.Adj aₙ₁.1 b_c.1)
    {a_c : A} (ha_c₁ : G.Adj a_c.1 b₁.1) (ha_cₙ : G.Adj a_c.1 bₙ₂.1) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  have hallA : ∀ a : A, G.Adj a.1 b_c.1 := fun a ↦
    hG.adj_of_le_of_le_left (ha₁ a) (haₙ₁ a) hb_c₁ hb_cₙ
  have hallB : ∀ b : B, G.Adj a_c.1 b.1 := fun b ↦
    hG.adj_of_le_of_le_right (hb₁ b) (hbₙ₂ b) ha_c₁ ha_cₙ
  have hadj : G.Adj a_c.1 b_c.1 := hallA a_c
  let p : G.Walk a_c.1 b_c.1 := Walk.cons hadj .nil
  have hne : a_c.1 ≠ b_c.1 := G.ne_of_adj hadj
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hne]
  refine exists_isSpanning_isCaterpillar_of_dominating_walk hconn p hp fun v ↦ ?_
  rcases ((Set.mem_union _ _ _).mp (hG.union_eq_univ ▸ Set.mem_univ v)) with hvA | hvB
  · exact Or.inr ⟨b_c.1, by simp [p], hallA ⟨v, hvA⟩⟩
  · exact Or.inr ⟨a_c.1, by simp [p], (hallB ⟨v, hvB⟩).symm⟩

/-- Common-neighbor end-pairs subcase when `a₁` and `a_{n₁}` share a common neighbor `b_c ∈ B`
while `b₁` and `b_{n₂}` have disjoint neighborhoods: `b₁ — a_f — b_c — a_l — b_{n₂}` is a
dominating simple path of length `4` and yields a spanning caterpillar. -/
theorem spanning_caterpillar_case2_1_2 {V : Type*} {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B)
    (hconn : G.Connected) {a₁ aₙ₁ : A} (ha₁ : ∀ a : A, a₁ ≤ a) (haₙ₁ : ∀ a : A, a ≤ aₙ₁)
    {b₁ bₙ₂ : B} (hb₁ : ∀ b : B, b₁ ≤ b) (hbₙ₂ : ∀ b : B, b ≤ bₙ₂) (hb_lt : b₁ < bₙ₂)
    {b_c : B} (hb_c₁ : G.Adj a₁.1 b_c.1) (hb_cₙ : G.Adj aₙ₁.1 b_c.1)
    (hno_ac : ∀ a : A, ¬ (G.Adj a.1 b₁.1 ∧ G.Adj a.1 bₙ₂.1))
    {a_f a_l : A} (haf : G.Adj a_f.1 b₁.1) (hal : G.Adj a_l.1 bₙ₂.1) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  have hallA : ∀ a : A, G.Adj a.1 b_c.1 := fun a ↦
    hG.adj_of_le_of_le_left (ha₁ a) (haₙ₁ a) hb_c₁ hb_cₙ
  have hfc : G.Adj a_f.1 b_c.1 := hallA a_f
  have hlc : G.Adj a_l.1 b_c.1 := hallA a_l
  have hne_bc₁ : b₁.1 ≠ b_c.1 := by
    intro h
    exact hno_ac a_l ⟨h ▸ hlc, hal⟩
  have hne_bcn : b_c.1 ≠ bₙ₂.1 := by
    intro h
    exact hno_ac a_f ⟨haf, h ▸ hfc⟩
  have hne_b₁n : b₁.1 ≠ bₙ₂.1 := fun h ↦ hb_lt.ne (Subtype.ext h)
  have hne_af_al : a_f.1 ≠ a_l.1 := by
    intro h
    exact hno_ac a_f ⟨haf, h ▸ hal⟩
  have hdisj : ∀ (x : A) (y : B), x.1 ≠ y.1 := fun x y h ↦
    Set.disjoint_left.mp hG.disjoint x.2 (h ▸ y.2)
  let p : G.Walk b₁.1 bₙ₂.1 :=
    Walk.cons haf.symm (Walk.cons hfc (Walk.cons hlc.symm (Walk.cons hal .nil)))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hne_bc₁, hne_bcn, hne_b₁n, hne_af_al, hdisj a_f b₁, hdisj a_f b_c,
      hdisj a_f bₙ₂, hdisj a_l b₁, hdisj a_l b_c, hdisj a_l bₙ₂, Ne.symm]
  refine exists_isSpanning_isCaterpillar_of_dominating_walk hconn p hp fun v ↦ ?_
  rcases ((Set.mem_union _ _ _).mp (hG.union_eq_univ ▸ Set.mem_univ v)) with hvA | hvB
  · exact Or.inr ⟨b_c.1, by simp [p], hallA ⟨v, hvA⟩⟩
  · let b : B := ⟨v, hvB⟩
    rcases le_total b b_c with hle | hge
    · have hadj : G.Adj a_f.1 b.1 := hG.adj_of_le_of_le_right (hb₁ b) hle haf hfc
      exact Or.inr ⟨a_f.1, by simp [p], hadj.symm⟩
    · have hadj : G.Adj a_l.1 b.1 := hG.adj_of_le_of_le_right hge (hbₙ₂ b) hlc hal
      exact Or.inr ⟨a_l.1, by simp [p], hadj.symm⟩

/-- Whenever at least one of the endpoint pairs `(a₁, a_{n₁})` or `(b₁, b_{n₂})` shares a common
neighbor, `G` admits a spanning caterpillar. -/
theorem spanning_caterpillar_case2_1 {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B)
    (hconn : G.Connected) {a₁ aₙ₁ : A} (ha₁ : ∀ a : A, a₁ ≤ a) (haₙ₁ : ∀ a : A, a ≤ aₙ₁)
    (ha_lt : a₁ < aₙ₁) {b₁ bₙ₂ : B} (hb₁ : ∀ b : B, b₁ ≤ b) (hbₙ₂ : ∀ b : B, b ≤ bₙ₂)
    (hb_lt : b₁ < bₙ₂)
    (hcommon : (∃ b_c : B, G.Adj a₁.1 b_c.1 ∧ G.Adj aₙ₁.1 b_c.1) ∨
      (∃ a_c : A, G.Adj a_c.1 b₁.1 ∧ G.Adj a_c.1 bₙ₂.1)) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  have hA_ne : A.Nonempty := ⟨a₁.1, a₁.2⟩
  have hB_ne : B.Nonempty := ⟨b₁.1, b₁.2⟩
  have has_left : (∃ b_c : B, G.Adj a₁.1 b_c.1 ∧ G.Adj aₙ₁.1 b_c.1) →
      ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
    rintro ⟨b_c, hb_c₁, hb_cₙ⟩
    by_cases hac : ∃ a_c : A, G.Adj a_c.1 b₁.1 ∧ G.Adj a_c.1 bₙ₂.1
    · obtain ⟨a_c, ha_c₁, ha_cₙ⟩ := hac
      exact spanning_caterpillar_case2_1_1 hG hconn ha₁ haₙ₁ hb₁ hbₙ₂ hb_c₁ hb_cₙ ha_c₁ ha_cₙ
    · push Not at hac
      obtain ⟨a_f, haf, -⟩ := exists_first_neighbor_left hG.isBipartiteWith hconn hA_ne b₁
      obtain ⟨a_l, hal, -⟩ := exists_last_neighbor_left hG.isBipartiteWith hconn hA_ne bₙ₂
      exact spanning_caterpillar_case2_1_2 hG hconn ha₁ haₙ₁ hb₁ hbₙ₂ hb_lt hb_c₁ hb_cₙ
        (fun a ⟨h1, h2⟩ ↦ hac a h1 h2) haf hal
  rcases hcommon with hbc | ⟨a_c, ha_c₁, ha_cₙ⟩
  · exact has_left hbc
  · by_cases hbc : ∃ b_c : B, G.Adj a₁.1 b_c.1 ∧ G.Adj aₙ₁.1 b_c.1
    · exact has_left hbc
    · push Not at hbc
      have hG' := hG.symm
      obtain ⟨b_f, hbf, -⟩ := exists_first_neighbor_left hG'.isBipartiteWith hconn hB_ne a₁
      obtain ⟨b_l, hbl, -⟩ := exists_last_neighbor_left hG'.isBipartiteWith hconn hB_ne aₙ₁
      exact spanning_caterpillar_case2_1_2 hG' hconn hb₁ hbₙ₂ ha₁ haₙ₁ ha_lt
        ha_c₁.symm ha_cₙ.symm (fun b ⟨hb1, hbn⟩ ↦ hbc b hb1.symm hbn.symm) hbf hbl

end Case21

/-! ### 3. Alternating Straight-Path Domination and Vertex Replacement -/

section AltWalkAndReplacement

private def altWalk {V : Type*} {G : SimpleGraph V} {A B : Set V} :
    ∀ {n : ℕ} (b' : Fin (n + 1) → B) (a : Fin n → A)
      (_ : ∀ i : Fin n, G.Adj (b' i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b' i.succ).1),
      G.Walk (b' 0).1 (b' (Fin.last n)).1
  | 0, _, _, _ => .nil
  | n + 1, b', a, hadj =>
    Walk.cons ((Fin.castSucc_zero : (0 : Fin (n + 1)).castSucc = 0) ▸ (hadj 0).1)
      (Walk.cons (hadj 0).2
        (altWalk (b' ∘ Fin.succ) (a ∘ Fin.succ) fun i ↦ ⟨(hadj i.succ).1, (hadj i.succ).2⟩))

private lemma mem_altWalk_support_iff {V : Type*} {G : SimpleGraph V} {A B : Set V} :
    ∀ {n : ℕ} (b' : Fin (n + 1) → B) (a : Fin n → A)
      (hadj : ∀ i : Fin n, G.Adj (b' i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b' i.succ).1)
      (v : V),
      v ∈ (altWalk b' a hadj).support ↔
        (∃ j : Fin (n + 1), v = (b' j).1) ∨ (∃ i : Fin n, v = (a i).1)
  | 0, b', a, hadj, v => by
    simp only [altWalk, Walk.support_nil, List.mem_singleton]
    constructor
    · intro hv; exact Or.inl ⟨0, hv⟩
    · rintro (⟨j, hj⟩ | ⟨i, _⟩)
      · rw [Fin.eq_zero j] at hj; exact hj
      · exact Fin.elim0 i
  | n + 1, b', a, hadj, v => by
    dsimp only [altWalk]
    rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons]
    have ih := mem_altWalk_support_iff (b' ∘ Fin.succ) (a ∘ Fin.succ)
      (fun i ↦ ⟨(hadj i.succ).1, (hadj i.succ).2⟩) v
    rw [ih]
    constructor
    · rintro (rfl | rfl | ⟨j, hj⟩ | ⟨i, hi⟩)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inl ⟨j.succ, hj⟩
      · exact Or.inr ⟨i.succ, hi⟩
    · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
      · cases j using Fin.cases with
        | zero => exact Or.inl hj
        | succ j' => exact Or.inr (Or.inr (Or.inl ⟨j', hj⟩))
      · cases i using Fin.cases with
        | zero => exact Or.inr (Or.inl hi)
        | succ i' => exact Or.inr (Or.inr (Or.inr ⟨i', hi⟩))

private lemma altWalk_isPath {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) :
    ∀ {n : ℕ} (b' : Fin (n + 1) → B) (a : Fin n → A)
      (_ : Function.Injective b') (_ : Function.Injective a)
      (hadj : ∀ i : Fin n, G.Adj (b' i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b' i.succ).1),
      (altWalk b' a hadj).IsPath
  | 0, _, _, _, _, _ => Walk.IsPath.nil
  | n + 1, b', a, hb', ha, hadj => by
    have h0₁ : G.Adj (b' 0).1 (a 0).1 := by simpa using (hadj 0).1
    have h0₂ : G.Adj (a 0).1 (b' (Fin.succ 0)).1 := by simpa using (hadj 0).2
    let rest := altWalk (b' ∘ Fin.succ) (a ∘ Fin.succ)
      fun i ↦ ⟨(hadj i.succ).1, (hadj i.succ).2⟩
    have hrest : rest.IsPath := altWalk_isPath hdisj (b' ∘ Fin.succ) (a ∘ Fin.succ)
      (hb'.comp (Fin.succ_injective (n + 1))) (ha.comp (Fin.succ_injective n)) _
    have hnotA : (a 0).1 ∉ rest.support := by
      rw [mem_altWalk_support_iff]
      rintro (⟨j, hj⟩ | ⟨i, hi⟩)
      · exact Set.disjoint_left.mp hdisj (a 0).2 (hj ▸ (b' j.succ).2)
      · exact Fin.succ_ne_zero i (ha (Subtype.ext hi.symm))
    have hcons1 : (Walk.cons h0₂ rest).IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      exact ⟨hnotA, (Walk.isPath_def _).mp hrest⟩
    have hnotB : (b' 0).1 ∉ (Walk.cons h0₂ rest).support := by
      rw [Walk.support_cons, List.mem_cons]
      rintro (h0 | hrest_mem)
      · exact Set.disjoint_left.mp hdisj (a 0).2 (h0 ▸ (b' 0).2)
      · rw [mem_altWalk_support_iff] at hrest_mem
        rcases hrest_mem with ⟨j, hj⟩ | ⟨i, hi⟩
        · exact Fin.succ_ne_zero j (hb' (Subtype.ext hj.symm))
        · exact Set.disjoint_right.mp hdisj (b' 0).2 (hi ▸ (a i.succ).2)
    change (Walk.cons h0₁ (Walk.cons h0₂ rest)).IsPath
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    exact ⟨hnotB, (Walk.isPath_def _).mp hcons1⟩

private lemma exists_between_strictMono {β : Type*} [LinearOrder β] :
    ∀ {n : ℕ} (f : Fin (n + 1) → β), StrictMono f →
      ∀ r : β, f 0 ≤ r → r ≤ f (Fin.last n) → (∀ j, r ≠ f j) →
        ∃ i : Fin n, f i.castSucc < r ∧ r < f i.succ
  | 0, f, _, r, h0, hlast, hne => by
    exfalso
    have h0' : f 0 = f (Fin.last 0) := rfl
    exact hne 0 (le_antisymm (h0' ▸ hlast) h0)
  | n + 1, f, hf, r, h0, hlast, hne => by
    have hlt0 : f 0 < r := lt_of_le_of_ne h0 (hne 0).symm
    by_cases h1 : r ≤ f (Fin.succ 0)
    · exact ⟨0, hlt0, lt_of_le_of_ne h1 (hne (Fin.succ 0))⟩
    · push Not at h1
      obtain ⟨i, hi1, hi2⟩ :=
        exists_between_strictMono (f ∘ Fin.succ)
          (fun _ _ hij ↦ hf (Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hij)))) r
          (le_of_lt h1) hlast (fun j ↦ hne j.succ)
      exact ⟨i.succ, hi1, hi2⟩

private lemma update_castSucc_strictMono {β : Type*} [LinearOrder β] {n : ℕ}
    {f : Fin (n + 1) → β} (hf : StrictMono f) {i : Fin n} {y : β}
    (hlo : f i.castSucc < y) (hhi : y < f i.succ) :
    StrictMono (Function.update f i.castSucc y) := by
  intro j k hjk
  by_cases hj : j = i.castSucc
  · subst hj
    rw [Function.update_self, Function.update_of_ne hjk.ne']
    exact lt_of_lt_of_le hhi (hf.monotone (show i.succ ≤ k from Nat.succ_le_of_lt hjk))
  · rw [Function.update_of_ne hj]
    by_cases hk : k = i.castSucc
    · subst hk
      rw [Function.update_self]
      exact lt_trans (hf hjk) hlo
    · rw [Function.update_of_ne hk]
      exact hf hjk

private lemma update_succ_strictMono {β : Type*} [LinearOrder β] {n : ℕ}
    {f : Fin (n + 1) → β} (hf : StrictMono f) {i : Fin n} {y : β}
    (hlo : f i.castSucc < y) (hhi : y < f i.succ) :
    StrictMono (Function.update f i.succ y) := by
  intro j k hjk
  by_cases hj : j = i.succ
  · subst hj
    rw [Function.update_self, Function.update_of_ne hjk.ne']
    exact lt_trans hhi (hf hjk)
  · rw [Function.update_of_ne hj]
    by_cases hk : k = i.succ
    · subst hk
      rw [Function.update_self]
      exact lt_of_le_of_lt (hf.monotone (show j ≤ i.castSucc from Nat.le_of_lt_succ hjk)) hlo
    · rw [Function.update_of_ne hk]
      exact hf hjk

private lemma exists_dominating_walk_of_valid_b_seq {V : Type*} {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B)
    {m : ℕ} (hm2 : 2 ≤ m) {b' : Fin (m + 1) → B} {a : Fin m → A}
    (hb'_mono : StrictMono b') (ha_mono : StrictMono a)
    (hadj' : ∀ i : Fin m, G.Adj (b' i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b' i.succ).1)
    {a_f a_l : A} (haf_le : a_f ≤ a ⟨0, by omega⟩) (hal_le : a ⟨m - 1, by omega⟩ ≤ a_l)
    (haf_adj : G.Adj a_f.1 (b' 0).1) (hal_adj : G.Adj a_l.1 (b' (Fin.last m)).1)
    (hb_low : ∀ r : B, r < b' 0 → ∃ i : Fin m, G.Adj (a i).1 r.1)
    (hb_high : ∀ r : B, b' (Fin.last m) < r → ∃ i : Fin m, G.Adj (a i).1 r.1) :
    ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧
      (∀ b_r : B, b_r.1 ∈ P.support ∨ ∃ y ∈ P.support, G.Adj b_r.1 y) ∧
      (∀ a_s : A, a_f ≤ a_s → a_s ≤ a_l → a_s.1 ∈ P.support ∨ ∃ y ∈ P.support, G.Adj a_s.1 y) ∧
      (∀ j : Fin (m + 1), (b' j).1 ∈ P.support) ∧
      (∀ i : Fin m, (a i).1 ∈ P.support) := by
  have : NeZero m := ⟨by omega⟩
  let i_first : Fin m := ⟨0, by omega⟩
  let i_last : Fin m := ⟨m - 1, by omega⟩
  have hi_last : i_last.succ = Fin.last m := Fin.ext (by simp [i_last]; omega)
  let w₀ := altWalk b' a hadj'
  have hw₀ : w₀.IsPath :=
    altWalk_isPath hG.disjoint b' a hb'_mono.injective ha_mono.injective hadj'
  have h1 : ∃ (u₁ : V) (w₁ : G.Walk u₁ (b' (Fin.last m)).1), w₁.IsPath ∧
      (∀ v, v ∈ w₀.support → v ∈ w₁.support) ∧
      (a_f < a i_first → a_f.1 ∈ w₁.support) ∧
      (∀ v, v ∈ w₁.support → v ∈ w₀.support ∨ v = a_f.1) := by
    by_cases hf : a_f < a i_first
    · have hnotin : a_f.1 ∉ w₀.support := by
        rw [mem_altWalk_support_iff]
        rintro (⟨j, hj⟩ | ⟨i, hi⟩)
        · exact Set.disjoint_left.mp hG.disjoint a_f.2 (hj ▸ (b' j).2)
        · have h0i : a i_first ≤ a i := ha_mono.monotone (Fin.zero_le i)
          have hfi : a_f = a i := Subtype.ext hi
          exact not_lt_of_ge (hfi ▸ h0i) hf
      refine ⟨a_f.1, Walk.cons haf_adj w₀, ?_, fun v hv ↦ ?_, fun _ ↦ ?_, fun v hv ↦ ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨hnotin, (Walk.isPath_def _).mp hw₀⟩
      · rw [Walk.support_cons, List.mem_cons]; exact Or.inr hv
      · rw [Walk.support_cons, List.mem_cons]; exact Or.inl rfl
      · rw [Walk.support_cons, List.mem_cons] at hv
        exact hv.elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl h)
    · exact ⟨(b' 0).1, w₀, hw₀, fun _ h ↦ h, fun h ↦ absurd h hf, fun _ h ↦ Or.inl h⟩
  obtain ⟨u₁, w₁, hw₁, hw₀_sub, haf_mem, hw₁_sub⟩ := h1
  have h2 : ∃ (v₂ : V) (w₂ : G.Walk u₁ v₂), w₂.IsPath ∧
      (∀ v, v ∈ w₁.support → v ∈ w₂.support) ∧
      (a i_last < a_l → a_l.1 ∈ w₂.support) := by
    by_cases hl : a i_last < a_l
    · have hnotin : a_l.1 ∉ w₁.reverse.support := by
        rw [Walk.support_reverse, List.mem_reverse]
        intro hmem
        rcases hw₁_sub a_l.1 hmem with hmem₀ | heq
        · rw [mem_altWalk_support_iff] at hmem₀
          rcases hmem₀ with ⟨j, hj⟩ | ⟨i, hi⟩
          · exact Set.disjoint_left.mp hG.disjoint a_l.2 (hj ▸ (b' j).2)
          · have hil : a i ≤ a i_last :=
              ha_mono.monotone (show i ≤ i_last from Nat.le_pred_of_lt i.isLt)
            have hli : a_l = a i := Subtype.ext hi
            exact not_lt_of_ge (hli ▸ hil) hl
        · have h0_lt : i_first < i_last := by change (0 : ℕ) < m - 1; omega
          have hfl : a_f < a_l := lt_of_le_of_lt haf_le (lt_trans (ha_mono h0_lt) hl)
          exact hfl.ne' (Subtype.ext heq)
      let w_rev : G.Walk a_l.1 u₁ := Walk.cons hal_adj w₁.reverse
      have hw_rev : w_rev.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨hnotin, (Walk.isPath_def _).mp hw₁.reverse⟩
      refine ⟨a_l.1, w_rev.reverse, hw_rev.reverse, fun v hv ↦ ?_, fun _ ↦ ?_⟩
      · rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons]
        exact Or.inr (Walk.support_reverse w₁ ▸ List.mem_reverse.mpr hv)
      · rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons]
        exact Or.inl rfl
    · exact ⟨(b' (Fin.last m)).1, w₁, hw₁, fun _ h ↦ h, fun h ↦ absurd h hl⟩
  obtain ⟨v₂, P, hP, hw₁_sub', hal_mem⟩ := h2
  have hb_sup : ∀ j : Fin (m + 1), (b' j).1 ∈ P.support := fun j ↦
    hw₁_sub' _ (hw₀_sub _ ((mem_altWalk_support_iff b' a hadj' (b' j).1).mpr
      (Or.inl ⟨j, rfl⟩)))
  have ha_sup : ∀ i : Fin m, (a i).1 ∈ P.support := fun i ↦
    hw₁_sub' _ (hw₀_sub _ ((mem_altWalk_support_iff b' a hadj' (a i).1).mpr
      (Or.inr ⟨i, rfl⟩)))
  refine ⟨u₁, v₂, P, hP, fun b_r ↦ ?_, fun a_s hfa hsa ↦ ?_, hb_sup, ha_sup⟩
  · by_cases hmem : ∃ j : Fin (m + 1), b_r = b' j
    · obtain ⟨j, rfl⟩ := hmem
      exact Or.inl (hb_sup j)
    · push Not at hmem
      by_cases hlow : b_r < b' 0
      · obtain ⟨i, hi⟩ := hb_low b_r hlow
        exact Or.inr ⟨(a i).1, ha_sup i, hi.symm⟩
      · push Not at hlow
        by_cases hhigh : b' (Fin.last m) < b_r
        · obtain ⟨i, hi⟩ := hb_high b_r hhigh
          exact Or.inr ⟨(a i).1, ha_sup i, hi.symm⟩
        · push Not at hhigh
          obtain ⟨i, hi1, hi2⟩ := exists_between_strictMono b' hb'_mono b_r hlow hhigh hmem
          have hadj := hG.adj_of_le_of_le_right hi1.le hi2.le (hadj' i).1.symm (hadj' i).2
          exact Or.inr ⟨(a i).1, ha_sup i, hadj.symm⟩
  · by_cases hs0 : a_s < a i_first
    · by_cases hsf : a_s = a_f
      · subst hsf
        exact Or.inl (hw₁_sub' _ (haf_mem hs0))
      · have h0_eq : i_first.castSucc = 0 := Fin.ext (by simp [i_first])
        have hadj0 : G.Adj (a i_first).1 (b' 0).1 := (h0_eq ▸ (hadj' i_first).1).symm
        have hadj := hG.adj_of_le_of_le_left hfa hs0.le haf_adj hadj0
        exact Or.inr ⟨(b' 0).1, hb_sup 0, hadj⟩
    · push Not at hs0
      by_cases hsl : a i_last < a_s
      · by_cases hsa' : a_s = a_l
        · subst hsa'
          exact Or.inl (hal_mem hsl)
        · have hadjl : G.Adj (a i_last).1 (b' (Fin.last m)).1 := hi_last ▸ (hadj' i_last).2
          have hadj := hG.adj_of_le_of_le_left hsl.le hsa hadjl hal_adj
          exact Or.inr ⟨(b' (Fin.last m)).1, hb_sup (Fin.last m), hadj⟩
      · push Not at hsl
        let a' : Fin ((m - 1) + 1) → A := fun i ↦ a ⟨i.1, by omega⟩
        have ha'_mono : StrictMono a' := fun i j hij ↦ ha_mono hij
        by_cases hmem : ∃ i : Fin ((m - 1) + 1), a_s = a' i
        · obtain ⟨i, rfl⟩ := hmem
          exact Or.inl (ha_sup ⟨i.1, by omega⟩)
        · push Not at hmem
          obtain ⟨i, hi1, hi2⟩ := exists_between_strictMono a' ha'_mono a_s hs0
            (by simpa [a', i_last, Fin.last] using hsl) hmem
          let i₀ : Fin m := ⟨i.1, by omega⟩
          let i₁ : Fin m := ⟨i.1 + 1, by omega⟩
          have hj_eq : i₀.succ = i₁.castSucc := Fin.ext rfl
          have hadj1 : G.Adj (a i₀).1 (b' i₀.succ).1 := (hadj' i₀).2
          have hadj2 : G.Adj (a i₁).1 (b' i₀.succ).1 := (hj_eq ▸ (hadj' i₁).1).symm
          have hadj := hG.adj_of_le_of_le_left hi1.le hi2.le hadj1 hadj2
          exact Or.inr ⟨(b' i₀.succ).1, hb_sup i₀.succ, hadj⟩

private lemma update_castSucc_invariants {V : Type*} {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B)
    {m : ℕ} (hm : 1 ≤ m) {a : Fin m → A} (ha_mono : StrictMono a) {a₁ a_f a_l : A}
    (ha₁ : ∀ x : A, a₁ ≤ x) (haf_le : a_f ≤ a ⟨0, by omega⟩)
    {b' : Fin (m + 1) → B} (hb'_mono : StrictMono b')
    (hadj' : ∀ i : Fin m, G.Adj (b' i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b' i.succ).1)
    (haf_adj : G.Adj a_f.1 (b' 0).1) (hal_adj : G.Adj a_l.1 (b' (Fin.last m)).1)
    (hb_low : ∀ r : B, r < b' 0 → ∃ i : Fin m, G.Adj (a i).1 r.1)
    (hb_high : ∀ r : B, b' (Fin.last m) < r → ∃ i : Fin m, G.Adj (a i).1 r.1)
    {i₀ : Fin m} {y₀ : B} (hy₀_lo : b' i₀.castSucc < y₀) (hy₀_hi : y₀ < b' i₀.succ)
    (hy₀_adj : G.Adj a₁.1 y₀.1) :
    let b'' := Function.update b' i₀.castSucc y₀
    StrictMono b'' ∧
      (∀ i : Fin m, G.Adj (b'' i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b'' i.succ).1) ∧
      G.Adj a_f.1 (b'' 0).1 ∧ G.Adj a_l.1 (b'' (Fin.last m)).1 ∧
      (∀ r : B, r < b'' 0 → ∃ i : Fin m, G.Adj (a i).1 r.1) ∧
      (∀ r : B, b'' (Fin.last m) < r → ∃ i : Fin m, G.Adj (a i).1 r.1) := by
  have : NeZero m := ⟨by omega⟩
  intro b''
  have hmono : StrictMono b'' := update_castSucc_strictMono hb'_mono hy₀_lo hy₀_hi
  have hy₀_a₀ : G.Adj (a i₀).1 y₀.1 :=
    hG.adj_of_le_of_le_right hy₀_lo.le hy₀_hi.le (hadj' i₀).1.symm (hadj' i₀).2
  have hadj'' : ∀ i : Fin m,
      G.Adj (b'' i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b'' i.succ).1 := by
    intro i
    refine ⟨?_, ?_⟩
    · by_cases hi : i.castSucc = i₀.castSucc
      · dsimp only [b'']
        rw [hi, Function.update_self]
        have hi' : i = i₀ := Fin.ext (congrArg (fun x : Fin (m + 1) ↦ x.val) hi)
        exact hi' ▸ hy₀_a₀.symm
      · dsimp only [b'']
        rw [Function.update_of_ne hi]
        exact (hadj' i).1
    · by_cases hi : i.succ = i₀.castSucc
      · dsimp only [b'']
        rw [hi, Function.update_self]
        have hlt : i < i₀ := Nat.lt_of_succ_le (le_of_eq (congrArg Fin.val hi))
        exact hG.adj_of_le_of_le_left (ha₁ (a i)) (ha_mono hlt).le hy₀_adj hy₀_a₀
      · dsimp only [b'']
        rw [Function.update_of_ne hi]
        exact (hadj' i).2
  have haf'' : G.Adj a_f.1 (b'' 0).1 := by
    by_cases h0 : (0 : Fin (m + 1)) = i₀.castSucc
    · dsimp only [b'']
      rw [h0, Function.update_self]
      have hi0 : i₀ = ⟨0, by omega⟩ := Fin.ext (congrArg Fin.val h0).symm
      exact hG.adj_of_le_of_le_left (ha₁ a_f) haf_le hy₀_adj (hi0 ▸ hy₀_a₀)
    · dsimp only [b'']
      rw [Function.update_of_ne h0]
      exact haf_adj
  have hne_last : Fin.last m ≠ i₀.castSucc :=
    fun h ↦ absurd (congrArg Fin.val h) (by simp; omega)
  have hal'' : G.Adj a_l.1 (b'' (Fin.last m)).1 := by
    dsimp only [b'']
    rw [Function.update_of_ne hne_last]
    exact hal_adj
  have hlow'' : ∀ r : B, r < b'' 0 → ∃ i : Fin m, G.Adj (a i).1 r.1 := by
    intro r hr
    by_cases h0 : (0 : Fin (m + 1)) = i₀.castSucc
    · have hi0 : i₀ = 0 := Fin.ext (congrArg Fin.val h0).symm
      dsimp only [b''] at hr
      rw [h0, Function.update_self] at hr
      rcases lt_or_ge r (b' 0) with hr0 | hr0
      · exact hb_low r hr0
      · refine ⟨0, hG.adj_of_le_of_le_right hr0 (lt_trans hr (hi0 ▸ hy₀_hi)).le
          (hadj' 0).1.symm (hadj' 0).2⟩
    · dsimp only [b''] at hr
      rw [Function.update_of_ne h0] at hr
      exact hb_low r hr
  have hhigh'' : ∀ r : B, b'' (Fin.last m) < r → ∃ i : Fin m, G.Adj (a i).1 r.1 := by
    intro r hr
    dsimp only [b''] at hr
    rw [Function.update_of_ne hne_last] at hr
    exact hb_high r hr
  exact ⟨hmono, hadj'', haf'', hal'', hlow'', hhigh''⟩

private lemma update_succ_invariants {V : Type*} {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B)
    {m : ℕ} (hm : 1 ≤ m) {a : Fin m → A} (ha_mono : StrictMono a) {aₙ₁ a_f a_l : A}
    (haₙ₁ : ∀ x : A, x ≤ aₙ₁) (hal_le : a ⟨m - 1, by omega⟩ ≤ a_l)
    {b' : Fin (m + 1) → B} (hb'_mono : StrictMono b')
    (hadj' : ∀ i : Fin m, G.Adj (b' i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b' i.succ).1)
    (haf_adj : G.Adj a_f.1 (b' 0).1) (hal_adj : G.Adj a_l.1 (b' (Fin.last m)).1)
    (hb_low : ∀ r : B, r < b' 0 → ∃ i : Fin m, G.Adj (a i).1 r.1)
    (hb_high : ∀ r : B, b' (Fin.last m) < r → ∃ i : Fin m, G.Adj (a i).1 r.1)
    {i₁ : Fin m} {y₁ : B} (hy₁_lo : b' i₁.castSucc < y₁) (hy₁_hi : y₁ < b' i₁.succ)
    (hy₁_adj : G.Adj aₙ₁.1 y₁.1) :
    let b'' := Function.update b' i₁.succ y₁
    StrictMono b'' ∧
      (∀ i : Fin m, G.Adj (b'' i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b'' i.succ).1) ∧
      G.Adj a_f.1 (b'' 0).1 ∧ G.Adj a_l.1 (b'' (Fin.last m)).1 ∧
      (∀ r : B, r < b'' 0 → ∃ i : Fin m, G.Adj (a i).1 r.1) ∧
      (∀ r : B, b'' (Fin.last m) < r → ∃ i : Fin m, G.Adj (a i).1 r.1) := by
  intro b''
  have hmono : StrictMono b'' := update_succ_strictMono hb'_mono hy₁_lo hy₁_hi
  have hy₁_a₁ : G.Adj (a i₁).1 y₁.1 :=
    hG.adj_of_le_of_le_right hy₁_lo.le hy₁_hi.le (hadj' i₁).1.symm (hadj' i₁).2
  have hadj'' : ∀ i : Fin m,
      G.Adj (b'' i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b'' i.succ).1 := by
    intro i
    refine ⟨?_, ?_⟩
    · by_cases hi : i.castSucc = i₁.succ
      · dsimp only [b'']
        rw [hi, Function.update_self]
        have hlt : i₁ < i := Nat.lt_of_succ_le (le_of_eq (congrArg Fin.val hi).symm)
        exact (hG.adj_of_le_of_le_left (ha_mono hlt).le (haₙ₁ (a i)) hy₁_a₁ hy₁_adj).symm
      · dsimp only [b'']
        rw [Function.update_of_ne hi]
        exact (hadj' i).1
    · by_cases hi : i.succ = i₁.succ
      · dsimp only [b'']
        rw [hi, Function.update_self]
        have hi' : i = i₁ := Fin.ext (Nat.succ.inj (congrArg Fin.val hi))
        exact hi' ▸ hy₁_a₁
      · dsimp only [b'']
        rw [Function.update_of_ne hi]
        exact (hadj' i).2
  have hne0 : (0 : Fin (m + 1)) ≠ i₁.succ := (Fin.succ_ne_zero i₁).symm
  have haf'' : G.Adj a_f.1 (b'' 0).1 := by
    dsimp only [b'']
    rw [Function.update_of_ne hne0]
    exact haf_adj
  have hal'' : G.Adj a_l.1 (b'' (Fin.last m)).1 := by
    by_cases hl : Fin.last m = i₁.succ
    · dsimp only [b'']
      rw [hl, Function.update_self]
      have hil : i₁ = ⟨m - 1, by omega⟩ := Fin.ext (by
        have hval := congrArg Fin.val hl
        dsimp
        rw [Fin.val_last, Fin.val_succ] at hval
        omega)
      exact hG.adj_of_le_of_le_left (hil ▸ hal_le) (haₙ₁ a_l) (hil ▸ (hil ▸ hy₁_a₁)) hy₁_adj
    · dsimp only [b'']
      rw [Function.update_of_ne hl]
      exact hal_adj
  have hlow'' : ∀ r : B, r < b'' 0 → ∃ i : Fin m, G.Adj (a i).1 r.1 := by
    intro r hr
    dsimp only [b''] at hr
    rw [Function.update_of_ne hne0] at hr
    exact hb_low r hr
  have hhigh'' : ∀ r : B, b'' (Fin.last m) < r → ∃ i : Fin m, G.Adj (a i).1 r.1 := by
    intro r hr
    by_cases hl : Fin.last m = i₁.succ
    · dsimp only [b''] at hr
      rw [hl, Function.update_self] at hr
      rcases lt_or_ge (b' (Fin.last m)) r with hr1 | hr1
      · exact hb_high r hr1
      · refine ⟨i₁, hG.adj_of_le_of_le_right (lt_trans hy₁_lo hr).le (hl ▸ hr1)
          (hadj' i₁).1.symm (hadj' i₁).2⟩
    · dsimp only [b''] at hr
      rw [Function.update_of_ne hl] at hr
      exact hb_high r hr
  exact ⟨hmono, hadj'', haf'', hal'', hlow'', hhigh''⟩

private lemma induce_connected_of_subset {V : Type*} {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B)
    (hconn : G.Connected) {b₁ bₙ₂ : B} (hb₁ : ∀ b : B, b₁ ≤ b) (hbₙ₂ : ∀ b : B, b ≤ bₙ₂)
    {m : ℕ} (b : Fin (m + 1) → B) (a : Fin m → A) (hb_mono : StrictMono b)
    (hb0 : b 0 = b₁) (hblast : b (Fin.last m) = bₙ₂)
    (hadj : ∀ i : Fin m, G.Adj (b i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b i.succ).1)
    {S : Set V} (hB_sub : B ⊆ S) (ha_sub : ∀ i : Fin m, (a i).1 ∈ S) :
    (G.induce S).Connected := by
  have hB_ne : B.Nonempty := ⟨b₁.1, b₁.2⟩
  let u₀ : S := ⟨(b 0).1, hB_sub (b 0).2⟩
  have hreach_b : ∀ k : ℕ, ∀ hk : k ≤ m,
      (G.induce S).Reachable u₀ ⟨(b ⟨k, by omega⟩).1, hB_sub (b _).2⟩ := by
    intro k hk
    induction k with
    | zero => exact Reachable.refl u₀
    | succ k ih =>
      have hk' : k ≤ m := by omega
      have h1 := ih hk'
      let i : Fin m := ⟨k, by omega⟩
      have hadj1 : (G.induce S).Adj ⟨(b i.castSucc).1, hB_sub (b _).2⟩
          ⟨(a i).1, ha_sub i⟩ := (hadj i).1
      have hadj2 : (G.induce S).Adj ⟨(a i).1, ha_sub i⟩
          ⟨(b i.succ).1, hB_sub (b _).2⟩ := (hadj i).2
      exact h1.trans (hadj1.reachable.trans hadj2.reachable)
  have hreach_B : ∀ r : B, (G.induce S).Reachable u₀ ⟨r.1, hB_sub r.2⟩ := by
    intro r
    by_cases hmem : ∃ j : Fin (m + 1), r = b j
    · obtain ⟨j, rfl⟩ := hmem
      exact hreach_b j.1 (by omega)
    · push Not at hmem
      obtain ⟨i, hi1, hi2⟩ := exists_between_strictMono b hb_mono r
        (hb0 ▸ hb₁ r) (hblast ▸ hbₙ₂ r) hmem
      have hadj_ar : (G.induce S).Adj ⟨(a i).1, ha_sub i⟩ ⟨r.1, hB_sub r.2⟩ :=
        hG.adj_of_le_of_le_right hi1.le hi2.le (hadj i).1.symm (hadj i).2
      have hba : (G.induce S).Adj ⟨(b i.castSucc).1, hB_sub (b _).2⟩
          ⟨(a i).1, ha_sub i⟩ := (hadj i).1
      exact (hreach_b i.1 (by omega)).trans (hba.reachable.trans hadj_ar.reachable)
  have hpre : (G.induce S).Preconnected := by
    intro x y
    have hreach_pt : ∀ z : S, (G.induce S).Reachable u₀ z := fun z ↦ by
      rcases ((Set.mem_union _ _ _).mp (hG.union_eq_univ ▸ Set.mem_univ z.1)) with hzA | hzB
      · obtain ⟨r, hrB, hzr⟩ := hG.isBipartiteWith.exists_adj_mem_right_of_connected hconn hB_ne hzA
        have hadj_rz : (G.induce S).Adj ⟨r, hB_sub hrB⟩ z := hzr.symm
        exact (hreach_B ⟨r, hrB⟩).trans hadj_rz.reachable
      · exact hreach_B ⟨z.1, hzB⟩
    exact (hreach_pt x).symm.trans (hreach_pt y)
  have : Nonempty S := ⟨u₀⟩
  exact ⟨hpre⟩

end AltWalkAndReplacement

/-! ### 4. Case 2.2: Disjoint Endpoint Neighborhoods -/

section Case22

/-- Cross-edge exclusion claim: if `a₁ < a_{n₁}` have disjoint neighborhoods, `y₀ ∈ N(a₁)`, and
`y₁ ∈ N(a_{n₁})`, then `y₀ < y₁` under a biconvex `S`-ordering. -/
theorem claim_y0_lt_y1 {V : Type*} {G : SimpleGraph V} {A B : Set V}
    [LinearOrder A] [LinearOrder B] (hS : G.IsBiconvexSOrdering A B)
    {a₁ aₙ₁ : A} (ha_lt : a₁ < aₙ₁) (hdisj : ∀ b : B, ¬ (G.Adj a₁.1 b.1 ∧ G.Adj aₙ₁.1 b.1))
    {y₀ y₁ : B} (hy₀ : G.Adj a₁.1 y₀.1) (hy₁ : G.Adj aₙ₁.1 y₁.1) : y₀ < y₁ := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with hy_eq | hlt
  · exact hdisj y₀ ⟨hy₀, hy_eq ▸ hy₁⟩
  · exact (hS.adj_or_adj_of_cross ha_lt hlt hy₀ hy₁).elim
      (fun h ↦ hdisj y₁ ⟨h, hy₁⟩) (fun h ↦ hdisj y₀ ⟨hy₀, h⟩)

/-- Induced subgraphs `G₀ = G - A₁` and `G₁ = G - A₀` remain connected and inherit biconvex
`S`-orderings. -/
theorem spanning_caterpillar_subgraphs_G0_G1_connected {V : Type*}
    {G : SimpleGraph V} {A B : Set V} [LinearOrder A] [LinearOrder B]
    (hS : G.IsBiconvexSOrdering A B) (hconn : G.Connected)
    {b₁ bₙ₂ : B} (hb₁ : ∀ b : B, b₁ ≤ b) (hbₙ₂ : ∀ b : B, b ≤ bₙ₂) (hb_lt : b₁ < bₙ₂)
    {a_f a_l : A} (haf_first : ∀ a : A, G.Adj a.1 b₁.1 → a_f ≤ a)
    (hal_last : ∀ a : A, G.Adj a.1 bₙ₂.1 → a ≤ a_l) :
    let A₀ : Set A := {x : A | x < a_f}
    let A₁ : Set A := {x : A | a_l < x}
    let S₀ : Set V := Set.univ \ Subtype.val '' A₁
    let S₁ : Set V := Set.univ \ Subtype.val '' A₀
    (G.induce S₀).Connected ∧ (G.induce S₁).Connected ∧
      (@IsBiconvexSOrdering S₀ (G.induce S₀) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)
        restrictSetLinearOrder restrictSetLinearOrder) ∧
      (@IsBiconvexSOrdering S₁ (G.induce S₁) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)
        restrictSetLinearOrder restrictSetLinearOrder) := by
  intro A₀ A₁ S₀ S₁
  obtain ⟨m, _, b, a, hm1, _, _, _, _, hb_mono, ha_mono, hb0, hblast, _, _, hadj⟩ :=
    Walk.IsSPath.exists_bipartite_alternating_isSPath_even hS
      (hconn.preconnected b₁.1 bₙ₂.1) b₁.2 bₙ₂.2 hb_lt
  have : NeZero m := ⟨by omega⟩
  have hB_S₀ : B ⊆ S₀ := fun x hxB ↦ ⟨Set.mem_univ x, by
    rintro ⟨y, -, hyx⟩
    exact Set.disjoint_left.mp hS.disjoint y.2 (hyx ▸ hxB)⟩
  have hB_S₁ : B ⊆ S₁ := fun x hxB ↦ ⟨Set.mem_univ x, by
    rintro ⟨y, -, hyx⟩
    exact Set.disjoint_left.mp hS.disjoint y.2 (hyx ▸ hxB)⟩
  have ha_S₀ : ∀ i : Fin m, (a i).1 ∈ S₀ := fun i ↦ ⟨Set.mem_univ _, by
    rintro ⟨y, hy1, hyi⟩
    have hy_eq : y = a i := Subtype.ext hyi
    have hi_le : a i ≤ a ⟨m - 1, by omega⟩ :=
      ha_mono.monotone (show i ≤ ⟨m - 1, by omega⟩ from Nat.le_pred_of_lt i.isLt)
    have hlast_adj : G.Adj (a ⟨m - 1, by omega⟩).1 bₙ₂.1 := by
      have h := (hadj ⟨m - 1, by omega⟩).2
      have hs : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by simp; omega)
      rw [hs, hblast] at h
      exact h
    have hle : a i ≤ a_l := le_trans hi_le (hal_last _ hlast_adj)
    exact not_lt_of_ge hle (hy_eq ▸ hy1)⟩
  have ha_S₁ : ∀ i : Fin m, (a i).1 ∈ S₁ := fun i ↦ ⟨Set.mem_univ _, by
    rintro ⟨y, hy0, hyi⟩
    have hy_eq : y = a i := Subtype.ext hyi
    have h0_le : a 0 ≤ a i := ha_mono.monotone (Fin.zero_le i)
    have h0_adj : G.Adj (a 0).1 b₁.1 := by
      have h := (hadj 0).1
      rw [Fin.castSucc_zero, hb0] at h
      exact h.symm
    have hle : a_f ≤ a i := le_trans (haf_first _ h0_adj) h0_le
    exact not_lt_of_ge hle (hy_eq ▸ hy0)⟩
  exact ⟨induce_connected_of_subset hS.isBiconvexOrdering hconn hb₁ hbₙ₂ b a hb_mono
      hb0 hblast hadj hB_S₀ ha_S₀,
    induce_connected_of_subset hS.isBiconvexOrdering hconn hb₁ hbₙ₂ b a hb_mono
      hb0 hblast hadj hB_S₁ ha_S₁,
    hS.induce S₀, hS.induce S₁⟩

private lemma exists_dominating_walk_from_endpoints {V : Type*} {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hG : G.IsBiconvexOrdering A B)
    {m : ℕ} (hm2 : 2 ≤ m) {b' : Fin (m + 1) → B} {a : Fin m → A}
    (hb'_mono : StrictMono b') (ha_mono : StrictMono a)
    (hadj' : ∀ i : Fin m, G.Adj (b' i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b' i.succ).1)
    {a₁ aₙ₁ a_f a_l : A} (ha₁ : ∀ x : A, a₁ ≤ x) (haₙ₁ : ∀ x : A, x ≤ aₙ₁)
    (haf_le : a_f ≤ a ⟨0, by omega⟩) (hal_le : a ⟨m - 1, by omega⟩ ≤ a_l)
    (haf_adj : G.Adj a_f.1 (b' 0).1) (hal_adj : G.Adj a_l.1 (b' (Fin.last m)).1)
    (hb_low : ∀ r : B, r < b' 0 → ∃ i : Fin m, G.Adj (a i).1 r.1)
    (hb_high : ∀ r : B, b' (Fin.last m) < r → ∃ i : Fin m, G.Adj (a i).1 r.1)
    (hdom0 : ({x : A | x < a_f}.Nonempty) → ∃ j₀ : Fin (m + 1), G.Adj a₁.1 (b' j₀).1)
    (hdom1 : ({x : A | a_l < x}.Nonempty) → ∃ j₁ : Fin (m + 1), G.Adj aₙ₁.1 (b' j₁).1) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨u, v, P, hP, hB_dom, hmid_dom, hb_sup, _⟩ :=
    exists_dominating_walk_of_valid_b_seq hG hm2 hb'_mono ha_mono hadj'
      haf_le hal_le haf_adj hal_adj hb_low hb_high
  have hb_adj_a : ∀ j : Fin (m + 1), ∃ i : Fin m, G.Adj (a i).1 (b' j).1 := fun j ↦ by
    by_cases h0 : j = 0
    · have h0' : (0 : Fin m).castSucc = j := h0 ▸ (Fin.castSucc_zero : (0 : Fin m).castSucc = 0)
      exact ⟨0, (h0' ▸ (hadj' 0).1).symm⟩
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ h0 (Fin.ext h))
      have hjs : (⟨j.1 - 1, by omega⟩ : Fin m).succ = j := Fin.ext (by simp; omega)
      exact ⟨⟨j.1 - 1, by omega⟩, hjs ▸ (hadj' ⟨j.1 - 1, by omega⟩).2⟩
  have hP_dom : ∀ w : V, w ∈ P.support ∨ ∃ y ∈ P.support, G.Adj w y := by
    intro w
    rcases ((Set.mem_union _ _ _).mp (hG.union_eq_univ ▸ Set.mem_univ w)) with hwA | hwB
    · let a_s : A := ⟨w, hwA⟩
      by_cases hlt_f : a_s < a_f
      · obtain ⟨j₀, hj₀⟩ := hdom0 ⟨a_s, hlt_f⟩
        obtain ⟨i_p, hip_adj⟩ := hb_adj_a j₀
        have hip_ge : a_f ≤ a i_p := le_trans haf_le (ha_mono.monotone (Fin.zero_le i_p))
        have hadj_s : G.Adj a_s.1 (b' j₀).1 :=
          hG.adj_of_le_of_le_left (ha₁ a_s) (lt_of_lt_of_le hlt_f hip_ge).le hj₀ hip_adj
        exact Or.inr ⟨(b' j₀).1, hb_sup j₀, hadj_s⟩
      · push Not at hlt_f
        by_cases hlt_l : a_l < a_s
        · obtain ⟨j₁, hj₁⟩ := hdom1 ⟨a_s, hlt_l⟩
          obtain ⟨i_p, hip_adj⟩ := hb_adj_a j₁
          have hip_le : a i_p ≤ a_l := le_trans (ha_mono.monotone
            (show i_p ≤ ⟨m - 1, by omega⟩ from Nat.le_pred_of_lt i_p.isLt)) hal_le
          have hadj_s : G.Adj a_s.1 (b' j₁).1 :=
            hG.adj_of_le_of_le_left (le_trans hip_le hlt_l.le) (haₙ₁ a_s) hip_adj hj₁
          exact Or.inr ⟨(b' j₁).1, hb_sup j₁, hadj_s⟩
        · push Not at hlt_l
          exact hmid_dom a_s hlt_f hlt_l
    · exact hB_dom ⟨w, hwB⟩
  exact hP.exists_isSpanning_isCaterpillar hP_dom

private lemma case2_2_alt_seq {V : Type*} {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hS : G.IsBiconvexSOrdering A B)
    (hconn : G.Connected) {b₁ bₙ₂ : B} (hb₁ : ∀ b : B, b₁ ≤ b) (hbₙ₂ : ∀ b : B, b ≤ bₙ₂)
    (hb_lt : b₁ < bₙ₂) (hnoB : ∀ a : A, ¬ (G.Adj a.1 b₁.1 ∧ G.Adj a.1 bₙ₂.1))
    {a_f a_l : A} (haf_first : ∀ a : A, G.Adj a.1 b₁.1 → a_f ≤ a)
    (hal_last : ∀ a : A, G.Adj a.1 bₙ₂.1 → a ≤ a_l) :
    ∃ (m : ℕ) (hm2 : 2 ≤ m) (b : Fin (m + 1) → B) (a : Fin m → A),
      StrictMono b ∧ StrictMono a ∧ b 0 = b₁ ∧ b (Fin.last m) = bₙ₂ ∧
      a_f ≤ a ⟨0, by omega⟩ ∧ a ⟨m - 1, by omega⟩ ≤ a_l ∧
      (∀ i : Fin m, G.Adj (b i.castSucc).1 (a i).1 ∧ G.Adj (a i).1 (b i.succ).1) ∧
      (∀ r : B, r < b 0 → ∃ i : Fin m, G.Adj (a i).1 r.1) ∧
      (∀ r : B, b (Fin.last m) < r → ∃ i : Fin m, G.Adj (a i).1 r.1) := by
  obtain ⟨m, _, b, a, hm1, _, _, _, _, hb_mono, ha_mono, hb0, hblast, _, _, hadj⟩ :=
    Walk.IsSPath.exists_bipartite_alternating_isSPath_even hS
      (hconn.preconnected b₁.1 bₙ₂.1) b₁.2 bₙ₂.2 hb_lt
  have : NeZero m := ⟨by omega⟩
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm_eq : m = 1 := by omega
    subst hm_eq
    have h0 := hadj 0
    have hl : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [Fin.castSucc_zero, hb0] at h0
    rw [hl, hblast] at h0
    exact hnoB (a 0) ⟨h0.1.symm, h0.2⟩
  have haf_le : a_f ≤ a ⟨0, by omega⟩ := by
    have h := (hadj 0).1
    rw [Fin.castSucc_zero, hb0] at h
    exact haf_first (a ⟨0, by omega⟩) h.symm
  have hal_le : a ⟨m - 1, by omega⟩ ≤ a_l := by
    have hlast := (hadj ⟨m - 1, by omega⟩).2
    have hs : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by simp; omega)
    rw [hs, hblast] at hlast
    exact hal_last _ hlast
  have hb_low0 : ∀ r : B, r < b 0 → ∃ i : Fin m, G.Adj (a i).1 r.1 :=
    fun r hr ↦ absurd (hb0 ▸ hb₁ r) (not_le_of_gt hr)
  have hb_high0 : ∀ r : B, b (Fin.last m) < r → ∃ i : Fin m, G.Adj (a i).1 r.1 :=
    fun r hr ↦ absurd (hblast ▸ hbₙ₂ r) (not_le_of_gt hr)
  exact ⟨m, hm2, b, a, hb_mono, ha_mono, hb0, hblast, haf_le, hal_le, hadj, hb_low0, hb_high0⟩

/-- Disjoint endpoint-neighborhood subcase where exactly one of `A₀ = {x < a_f}` and
`A₁ = {x > a_l}` is nonempty: at most one vertex replacement produces a dominating path. -/
theorem spanning_caterpillar_case2_2_1 {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hS : G.IsBiconvexSOrdering A B)
    (hconn : G.Connected) {a₁ aₙ₁ : A} (ha₁ : ∀ a : A, a₁ ≤ a) (haₙ₁ : ∀ a : A, a ≤ aₙ₁)
    {b₁ bₙ₂ : B} (hb₁ : ∀ b : B, b₁ ≤ b) (hbₙ₂ : ∀ b : B, b ≤ bₙ₂) (hb_lt : b₁ < bₙ₂)
    (hnoB : ∀ a : A, ¬ (G.Adj a.1 b₁.1 ∧ G.Adj a.1 bₙ₂.1))
    {a_f a_l : A} (haf : G.Adj a_f.1 b₁.1) (haf_first : ∀ a : A, G.Adj a.1 b₁.1 → a_f ≤ a)
    (hal : G.Adj a_l.1 bₙ₂.1) (hal_last : ∀ a : A, G.Adj a.1 bₙ₂.1 → a ≤ a_l)
    (hxor : ({x : A | x < a_f}.Nonempty ∧ ¬ {x : A | a_l < x}.Nonempty) ∨
      (¬ {x : A | x < a_f}.Nonempty ∧ {x : A | a_l < x}.Nonempty)) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  obtain ⟨m, hm2, b, a, hb_mono, ha_mono, hb0, hblast, haf_le, hal_le, hadj, hb_low0,
      hb_high0⟩ :=
    case2_2_alt_seq hS hconn hb₁ hbₙ₂ hb_lt hnoB haf_first hal_last
  have hB_ne : B.Nonempty := ⟨b₁.1, b₁.2⟩
  rcases hxor with ⟨hA₀, hA₁⟩ | ⟨hA₀, hA₁⟩
  · by_cases hadj₁ : ∃ j₀ : Fin (m + 1), G.Adj a₁.1 (b j₀).1
    · exact exists_dominating_walk_from_endpoints hS.isBiconvexOrdering hm2 hb_mono ha_mono hadj
        ha₁ haₙ₁ haf_le hal_le (hb0 ▸ haf) (hblast ▸ hal) hb_low0 hb_high0
        (fun _ ↦ hadj₁) (fun h ↦ absurd h hA₁)
    · push Not at hadj₁
      obtain ⟨y₀, hy₀, -⟩ := exists_first_neighbor_left hS.symm.isBipartiteWith hconn hB_ne a₁
      have hne_y₀ : ∀ j : Fin (m + 1), y₀ ≠ b j := fun j hj ↦ hadj₁ j (hj ▸ hy₀.symm)
      obtain ⟨i₀, hy₀_lo, hy₀_hi⟩ := exists_between_strictMono b hb_mono y₀
        (hb0 ▸ hb₁ y₀) (hblast ▸ hbₙ₂ y₀) hne_y₀
      obtain ⟨hmono, hadj', haf', hal', hlow', hhigh'⟩ :=
        update_castSucc_invariants hS.isBiconvexOrdering (by omega) ha_mono ha₁ haf_le hb_mono
          hadj (hb0 ▸ haf) (hblast ▸ hal) hb_low0 hb_high0 hy₀_lo hy₀_hi hy₀.symm
      exact exists_dominating_walk_from_endpoints hS.isBiconvexOrdering hm2 hmono ha_mono hadj'
        ha₁ haₙ₁ haf_le hal_le haf' hal' hlow' hhigh'
        (fun _ ↦ ⟨i₀.castSucc, by rw [Function.update_self]; exact hy₀.symm⟩)
        (fun h ↦ absurd h hA₁)
  · by_cases hadjₙ : ∃ j₁ : Fin (m + 1), G.Adj aₙ₁.1 (b j₁).1
    · exact exists_dominating_walk_from_endpoints hS.isBiconvexOrdering hm2 hb_mono ha_mono hadj
        ha₁ haₙ₁ haf_le hal_le (hb0 ▸ haf) (hblast ▸ hal) hb_low0 hb_high0
        (fun h ↦ absurd h hA₀) (fun _ ↦ hadjₙ)
    · push Not at hadjₙ
      obtain ⟨y₁, hy₁, -⟩ := exists_last_neighbor_left hS.symm.isBipartiteWith hconn hB_ne aₙ₁
      have hne_y₁ : ∀ j : Fin (m + 1), y₁ ≠ b j := fun j hj ↦ hadjₙ j (hj ▸ hy₁.symm)
      obtain ⟨i₁, hy₁_lo, hy₁_hi⟩ := exists_between_strictMono b hb_mono y₁
        (hb0 ▸ hb₁ y₁) (hblast ▸ hbₙ₂ y₁) hne_y₁
      obtain ⟨hmono, hadj', haf', hal', hlow', hhigh'⟩ :=
        update_succ_invariants hS.isBiconvexOrdering (by omega) ha_mono haₙ₁ hal_le hb_mono hadj
          (hb0 ▸ haf) (hblast ▸ hal) hb_low0 hb_high0 hy₁_lo hy₁_hi hy₁.symm
      exact exists_dominating_walk_from_endpoints hS.isBiconvexOrdering hm2 hmono ha_mono hadj'
        ha₁ haₙ₁ haf_le hal_le haf' hal' hlow' hhigh'
        (fun h ↦ absurd h hA₀)
        (fun _ ↦ ⟨i₁.succ, by rw [Function.update_self]; exact hy₁.symm⟩)

/-- Disjoint endpoint-neighborhood subcase where both `A₀ = {x < a_f}` and `A₁ = {x > a_l}` are
nonempty: combining the left and right replacement operations yields a valid dominating path. -/
theorem spanning_caterpillar_case2_2_2 {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hS : G.IsBiconvexSOrdering A B)
    (hconn : G.Connected) {a₁ aₙ₁ : A} (ha₁ : ∀ a : A, a₁ ≤ a) (haₙ₁ : ∀ a : A, a ≤ aₙ₁)
    (ha_lt : a₁ < aₙ₁) {b₁ bₙ₂ : B} (hb₁ : ∀ b : B, b₁ ≤ b) (hbₙ₂ : ∀ b : B, b ≤ bₙ₂)
    (hb_lt : b₁ < bₙ₂)
    (hnoA : ∀ b : B, ¬ (G.Adj a₁.1 b.1 ∧ G.Adj aₙ₁.1 b.1))
    (hnoB : ∀ a : A, ¬ (G.Adj a.1 b₁.1 ∧ G.Adj a.1 bₙ₂.1))
    {a_f a_l : A} (haf : G.Adj a_f.1 b₁.1) (haf_first : ∀ a : A, G.Adj a.1 b₁.1 → a_f ≤ a)
    (hal : G.Adj a_l.1 bₙ₂.1) (hal_last : ∀ a : A, G.Adj a.1 bₙ₂.1 → a ≤ a_l)
    (hboth : {x : A | x < a_f}.Nonempty ∧ {x : A | a_l < x}.Nonempty) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  obtain ⟨hconn₀, hconn₁, hS₀, hS₁⟩ := spanning_caterpillar_subgraphs_G0_G1_connected
    hS hconn hb₁ hbₙ₂ hb_lt haf_first hal_last
  obtain ⟨m, hm2, b, a, hb_mono, ha_mono, hb0, hblast, haf_le, hal_le, hadj, hb_low0,
      hb_high0⟩ :=
    case2_2_alt_seq hS hconn hb₁ hbₙ₂ hb_lt hnoB haf_first hal_last
  have haf_le_al : a_f ≤ a_l := le_trans haf_le (le_trans
    (ha_mono.monotone (show (⟨0, by omega⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ from Nat.zero_le _))
    hal_le)
  obtain ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ := hboth
  have ha₁_S₀ : a₁.1 ∈ Set.univ \ Subtype.val '' {x : A | a_l < x} :=
    ⟨Set.mem_univ _, by
      rintro ⟨x, hx, hxa⟩
      have hlt : a_l < a₁ := (Subtype.ext hxa) ▸ hx
      exact not_lt_of_ge (le_trans (le_trans (ha₁ x₀) hx₀.le) haf_le_al) hlt⟩
  have haₙ₁_S₁ : aₙ₁.1 ∈ Set.univ \ Subtype.val '' {x : A | x < a_f} :=
    ⟨Set.mem_univ _, by
      rintro ⟨x, hx, hxa⟩
      have hlt : aₙ₁ < a_f := (Subtype.ext hxa) ▸ hx
      exact not_lt_of_ge (le_trans haf_le_al (le_trans hx₁.le (haₙ₁ x₁))) hlt⟩
  have find_y₀ : ∃ y₀ : B, G.Adj y₀.1 a₁.1 := by
    let S₀ : Set V := Set.univ \ Subtype.val '' {x : A | a_l < x}
    have hB₀_ne : (Subtype.val ⁻¹' B : Set S₀).Nonempty :=
      ⟨⟨b₁.1, Set.mem_univ _, by
        rintro ⟨x, -, hxb⟩; exact Set.disjoint_left.mp hS.disjoint x.2 (hxb ▸ b₁.2)⟩, b₁.2⟩
    let a₁₀ : (Subtype.val ⁻¹' A : Set S₀) := ⟨⟨a₁.1, ha₁_S₀⟩, a₁.2⟩
    obtain ⟨y₀', hy₀', -⟩ := @exists_first_neighbor_left S₀ _ (G.induce S₀)
      (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' A) restrictSetLinearOrder
      (@IsBiconvexSOrdering.isBipartiteWith S₀ (G.induce S₀) _ _
        restrictSetLinearOrder restrictSetLinearOrder hS₀).symm hconn₀ hB₀_ne a₁₀
    exact ⟨⟨y₀'.1.1, y₀'.2⟩, hy₀'⟩
  have find_y₁ : ∃ y₁ : B, G.Adj y₁.1 aₙ₁.1 := by
    let S₁ : Set V := Set.univ \ Subtype.val '' {x : A | x < a_f}
    have hB₁_ne : (Subtype.val ⁻¹' B : Set S₁).Nonempty :=
      ⟨⟨b₁.1, Set.mem_univ _, by
        rintro ⟨x, -, hxb⟩; exact Set.disjoint_left.mp hS.disjoint x.2 (hxb ▸ b₁.2)⟩, b₁.2⟩
    let aₙ₁₁ : (Subtype.val ⁻¹' A : Set S₁) := ⟨⟨aₙ₁.1, haₙ₁_S₁⟩, aₙ₁.2⟩
    obtain ⟨y₁', hy₁', -⟩ := @exists_last_neighbor_left S₁ _ (G.induce S₁)
      (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' A) restrictSetLinearOrder
      (@IsBiconvexSOrdering.isBipartiteWith S₁ (G.induce S₁) _ _
        restrictSetLinearOrder restrictSetLinearOrder hS₁).symm hconn₁ hB₁_ne aₙ₁₁
    exact ⟨⟨y₁'.1.1, y₁'.2⟩, hy₁'⟩
  by_cases hadj₁ : ∃ j₀ : Fin (m + 1), G.Adj a₁.1 (b j₀).1
  · obtain ⟨j₀, hj₀⟩ := hadj₁
    by_cases hadjₙ : ∃ j₁ : Fin (m + 1), G.Adj aₙ₁.1 (b j₁).1
    · exact exists_dominating_walk_from_endpoints hS.isBiconvexOrdering hm2 hb_mono ha_mono hadj
        ha₁ haₙ₁ haf_le hal_le (hb0 ▸ haf) (hblast ▸ hal) hb_low0 hb_high0
        (fun _ ↦ ⟨j₀, hj₀⟩) (fun _ ↦ hadjₙ)
    · push Not at hadjₙ
      obtain ⟨y₁, hy₁⟩ := find_y₁
      have hne_y₁ : ∀ j : Fin (m + 1), y₁ ≠ b j := fun j hj ↦ hadjₙ j (hj ▸ hy₁.symm)
      obtain ⟨i₁, hy₁_lo, hy₁_hi⟩ := exists_between_strictMono b hb_mono y₁
        (hb0 ▸ hb₁ y₁) (hblast ▸ hbₙ₂ y₁) hne_y₁
      have hlt_01 : b j₀ < y₁ := claim_y0_lt_y1 hS ha_lt hnoA hj₀ hy₁.symm
      have hne_j₀ : j₀ ≠ i₁.succ := fun h ↦
        (lt_trans hlt_01 hy₁_hi).ne (congrArg b h)
      obtain ⟨hmono, hadj', haf', hal', hlow', hhigh'⟩ :=
        update_succ_invariants hS.isBiconvexOrdering (by omega) ha_mono haₙ₁ hal_le hb_mono hadj
          (hb0 ▸ haf) (hblast ▸ hal) hb_low0 hb_high0 hy₁_lo hy₁_hi hy₁.symm
      exact exists_dominating_walk_from_endpoints hS.isBiconvexOrdering hm2 hmono ha_mono hadj'
        ha₁ haₙ₁ haf_le hal_le haf' hal' hlow' hhigh'
        (fun _ ↦ ⟨j₀, by rw [Function.update_of_ne hne_j₀]; exact hj₀⟩)
        (fun _ ↦ ⟨i₁.succ, by rw [Function.update_self]; exact hy₁.symm⟩)
  · push Not at hadj₁
    obtain ⟨y₀, hy₀⟩ := find_y₀
    have hne_y₀ : ∀ j : Fin (m + 1), y₀ ≠ b j := fun j hj ↦ hadj₁ j (hj ▸ hy₀.symm)
    obtain ⟨i₀, hy₀_lo, hy₀_hi⟩ := exists_between_strictMono b hb_mono y₀
      (hb0 ▸ hb₁ y₀) (hblast ▸ hbₙ₂ y₀) hne_y₀
    obtain ⟨hmono₀, hadj₀, haf₀, hal₀, hlow₀, hhigh₀⟩ :=
      update_castSucc_invariants hS.isBiconvexOrdering (by omega) ha_mono ha₁ haf_le hb_mono hadj
        (hb0 ▸ haf) (hblast ▸ hal) hb_low0 hb_high0 hy₀_lo hy₀_hi hy₀.symm
    let b₀' := Function.update b i₀.castSucc y₀
    by_cases hadjₙ : ∃ j₁ : Fin (m + 1), G.Adj aₙ₁.1 (b j₁).1
    · obtain ⟨j₁, hj₁⟩ := hadjₙ
      have hlt_01 : y₀ < b j₁ := claim_y0_lt_y1 hS ha_lt hnoA hy₀.symm hj₁
      have hne_j₁ : j₁ ≠ i₀.castSucc := fun h ↦
        (lt_trans hy₀_lo hlt_01).ne' (congrArg b h)
      exact exists_dominating_walk_from_endpoints hS.isBiconvexOrdering hm2 hmono₀ ha_mono hadj₀
        ha₁ haₙ₁ haf_le hal_le haf₀ hal₀ hlow₀ hhigh₀
        (fun _ ↦ ⟨i₀.castSucc, by rw [Function.update_self]; exact hy₀.symm⟩)
        (fun _ ↦ ⟨j₁, by rw [Function.update_of_ne hne_j₁]; exact hj₁⟩)
    · push Not at hadjₙ
      obtain ⟨y₁, hy₁⟩ := find_y₁
      have hne_y₁ : ∀ j : Fin (m + 1), y₁ ≠ b j := fun j hj ↦ hadjₙ j (hj ▸ hy₁.symm)
      obtain ⟨i₁, hy₁_lo, hy₁_hi⟩ := exists_between_strictMono b hb_mono y₁
        (hb0 ▸ hb₁ y₁) (hblast ▸ hbₙ₂ y₁) hne_y₁
      have hy₀_lt_y₁ : y₀ < y₁ := claim_y0_lt_y1 hS ha_lt hnoA hy₀.symm hy₁.symm
      have hne_idx : i₀.castSucc ≠ i₁.succ := fun h ↦
        (lt_trans hy₀_lo (lt_trans hy₀_lt_y₁ hy₁_hi)).ne (congrArg b h)
      have hlo' : b₀' i₁.castSucc < y₁ := by
        by_cases hc : i₁.castSucc = i₀.castSucc
        · simpa [b₀', hc] using hy₀_lt_y₁
        · simpa [b₀', hc] using hy₁_lo
      have hhi' : y₁ < b₀' i₁.succ := by
        simpa [b₀', hne_idx.symm] using hy₁_hi
      obtain ⟨hmono₁, hadj₁', haf₁, hal₁, hlow₁, hhigh₁⟩ :=
        update_succ_invariants hS.isBiconvexOrdering (by omega) ha_mono haₙ₁ hal_le hmono₀ hadj₀
          haf₀ hal₀ hlow₀ hhigh₀ hlo' hhi' hy₁.symm
      exact exists_dominating_walk_from_endpoints hS.isBiconvexOrdering hm2 hmono₁ ha_mono hadj₁'
        ha₁ haₙ₁ haf_le hal_le haf₁ hal₁ hlow₁ hhigh₁
        (fun _ ↦ ⟨i₀.castSucc, by
          rw [Function.update_of_ne hne_idx, Function.update_self]; exact hy₀.symm⟩)
        (fun _ ↦ ⟨i₁.succ, by rw [Function.update_self]; exact hy₁.symm⟩)

/-- Whenever both endpoint pairs `(a₁, a_{n₁})` and `(b₁, b_{n₂})` have disjoint neighborhoods,
`G` admits a spanning caterpillar. -/
theorem spanning_caterpillar_case2_2 {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hS : G.IsBiconvexSOrdering A B)
    (hconn : G.Connected) {a₁ aₙ₁ : A} (ha₁ : ∀ a : A, a₁ ≤ a) (haₙ₁ : ∀ a : A, a ≤ aₙ₁)
    (ha_lt : a₁ < aₙ₁) {b₁ bₙ₂ : B} (hb₁ : ∀ b : B, b₁ ≤ b) (hbₙ₂ : ∀ b : B, b ≤ bₙ₂)
    (hb_lt : b₁ < bₙ₂)
    (hnoA : ∀ b : B, ¬ (G.Adj a₁.1 b.1 ∧ G.Adj aₙ₁.1 b.1))
    (hnoB : ∀ a : A, ¬ (G.Adj a.1 b₁.1 ∧ G.Adj a.1 bₙ₂.1)) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  have hA_ne : A.Nonempty := ⟨a₁.1, a₁.2⟩
  obtain ⟨a_f, haf, haf_first⟩ := exists_first_neighbor_left hS.isBipartiteWith hconn hA_ne b₁
  obtain ⟨a_l, hal, hal_last⟩ := exists_last_neighbor_left hS.isBipartiteWith hconn hA_ne bₙ₂
  by_cases hA₀ : {x : A | x < a_f}.Nonempty
  · by_cases hA₁ : {x : A | a_l < x}.Nonempty
    · exact spanning_caterpillar_case2_2_2 hS hconn ha₁ haₙ₁ ha_lt hb₁ hbₙ₂ hb_lt hnoA hnoB
        haf haf_first hal hal_last ⟨hA₀, hA₁⟩
    · exact spanning_caterpillar_case2_2_1 hS hconn ha₁ haₙ₁ hb₁ hbₙ₂ hb_lt hnoB
        haf haf_first hal hal_last (Or.inl ⟨hA₀, hA₁⟩)
  · by_cases hA₁ : {x : A | a_l < x}.Nonempty
    · exact spanning_caterpillar_case2_2_1 hS hconn ha₁ haₙ₁ hb₁ hbₙ₂ hb_lt hnoB
        haf haf_first hal hal_last (Or.inr ⟨hA₀, hA₁⟩)
    · obtain ⟨m, hm2, b, a, hb_mono, ha_mono, hb0, hblast, haf_le, hal_le, hadj, hb_low0,
          hb_high0⟩ :=
        case2_2_alt_seq hS hconn hb₁ hbₙ₂ hb_lt hnoB haf_first hal_last
      exact exists_dominating_walk_from_endpoints hS.isBiconvexOrdering hm2 hb_mono ha_mono hadj
        ha₁ haₙ₁ haf_le hal_le (hb0 ▸ haf) (hblast ▸ hal) hb_low0 hb_high0
        (fun h ↦ absurd h hA₀) (fun h ↦ absurd h hA₁)

/-- When both bipartition parts have cardinality at least `2`, every finite connected graph with
a biconvex `S`-ordering admits a spanning caterpillar. -/
theorem spanning_caterpillar_case2 {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} [LinearOrder A] [LinearOrder B] (hS : G.IsBiconvexSOrdering A B)
    (hconn : G.Connected) (hA2 : 2 ≤ Nat.card A) (hB2 : 2 ≤ Nat.card B) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  obtain ⟨a₁, aₙ₁, ha_lt, ha₁, haₙ₁⟩ := exists_extremum_left hA2
  obtain ⟨b₁, bₙ₂, hb_lt, hb₁, hbₙ₂⟩ := exists_extremum_left hB2
  by_cases hcommon : (∃ b_c : B, G.Adj a₁.1 b_c.1 ∧ G.Adj aₙ₁.1 b_c.1) ∨
      (∃ a_c : A, G.Adj a_c.1 b₁.1 ∧ G.Adj a_c.1 bₙ₂.1)
  · exact spanning_caterpillar_case2_1 hS.isBiconvexOrdering hconn ha₁ haₙ₁ ha_lt
      hb₁ hbₙ₂ hb_lt hcommon
  · push Not at hcommon
    exact spanning_caterpillar_case2_2 hS hconn ha₁ haₙ₁ ha_lt hb₁ hbₙ₂ hb_lt
      (fun b ⟨h1, h2⟩ ↦ hcommon.1 b h1 h2) (fun a ⟨h1, h2⟩ ↦ hcommon.2 a h1 h2)

end Case22

/-! ### 5. Main Theorem and Corollaries -/

section MainTheorem

/-- Every finite connected biconvex bipartite graph admits a spanning caterpillar subgraph. -/
theorem thm_BiconBipCaterpillar {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.IsBiconvexBipartite) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  by_cases h6 : Nat.card V ≤ 6
  · exact spanning_caterpillar_of_card_le_six hconn h6
  · have h7 : 7 ≤ Nat.card V := by omega
    obtain ⟨A, B, _, _, hS⟩ := hconn.exists_isBiconvexSOrdering hG
    obtain ⟨hA1, hB1⟩ :=
      one_le_natCard_parts_of_two_le_card hS.isBipartiteWith hconn (by omega)
    by_cases h1 : Nat.card A = 1 ∨ Nat.card B = 1
    · exact spanning_caterpillar_of_singleton_part hS.isBipartiteWith hS.union_eq_univ hconn h7 h1
    · push Not at h1
      exact spanning_caterpillar_case2 hS hconn (by omega) (by omega)

/-- Subgraph-order formulation of `thm_BiconBipCaterpillar`: every finite connected biconvex
bipartite graph contains a spanning caterpillar `T ≤ G`. -/
theorem thm_BiconBipCaterpillar_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.IsBiconvexBipartite) :
    ∃ T ≤ G, T.IsCaterpillar := by
  obtain ⟨H, hspan, hcat⟩ := thm_BiconBipCaterpillar hconn hG
  let T : SimpleGraph V :=
    { Adj := H.Adj
      symm := H.symm
      loopless := ⟨fun u h ↦ G.loopless.irrefl u (H.adj_sub h)⟩ }
  have hTG : T ≤ G := fun _ _ h ↦ H.adj_sub h
  have hu : H.verts = Set.univ := Subgraph.isSpanning_iff.mp hspan
  let e : H.coe ≃g T :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, hu ▸ Set.mem_univ v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨T, hTG, e.isCaterpillar_iff.mp hcat⟩

/-- Every finite connected bipartite permutation graph admits a spanning caterpillar. -/
theorem cor_bipartite_permutation_spanning_caterpillar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hperm : G.IsPermutationGraph)
    (hbip : G.IsBipartite) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar :=
  thm_BiconBipCaterpillar hconn (hperm.isBiconvexBipartite_of_isBipartite hbip)

/-- Every finite connected chain graph admits a spanning caterpillar. -/
theorem cor_chain_graph_spanning_caterpillar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hchain : G.IsChainGraph) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar :=
  thm_BiconBipCaterpillar hconn hchain.isBiconvexBipartite

end MainTheorem

end Papers.arxiv_2312_10956
