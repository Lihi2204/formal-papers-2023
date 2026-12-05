module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliannejadi, Mehdi Alaeiyan, Alireza
   Gilani, "Generalized T-Edge Distance-Balanced Graphs", arXiv:2312.14863 (v1),
   https://arxiv.org/abs/2312.14863. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14863.SubsetComplement
public import PaperLib.Combinatorics.SimpleGraph.LexProduct

/-!
# Generalized $t$-Edge Distance-Balanced Graph Products

This module formalizes Section 3 of Zohreh Aliannejadi, Mehdi Alaeiyan, and Alireza Gilani,
*Generalized $t$-Edge Distance-Balanced Graphs* (`arXiv:2312.14863v1`), inside
`namespace Papers.arxiv_2312_14863` under standard Lean axioms, covering Cartesian products,
lexicographic edge-pair distance formulas, lexicographic products with edgeless or single-vertex
right factors, and sharp characterizations and counterexamples.

## Main declarations

* **Cartesian products**: `Papers.arxiv_2312_14863.isGenEdgeDistBalanced_boxProd_iff`,
  `Papers.arxiv_2312_14863.isCoorientedGenBalanced_boxProd`,
  `Papers.arxiv_2312_14863.isGenEdgeDistBalanced_boxProd_of_cooriented`,
  `Papers.arxiv_2312_14863.isGenEdgeDistBalanced_boxProd_g420_g420`,
  `Papers.arxiv_2312_14863.not_isGenDistBalanced_boxProd_k1_k23`,
  `Papers.arxiv_2312_14863.isGenEdgeDistBalanced_boxProd_g420_g18_3`.
* **Lexicographic distances**: `Papers.arxiv_2312_14863.edgePairEDist_lexProd_of_nontrivial`,
  `Papers.arxiv_2312_14863.edgePairDist_lexProd_of_nontrivial`,
  `Papers.arxiv_2312_14863.lexProd_dist_hypothesis_sharpness`.
* **Lexicographic products**: `Papers.arxiv_2312_14863.closerEdgeCard_lexProd_bot`,
  `Papers.arxiv_2312_14863.closerEdgeCard_lexProd_bot_eq_degree`,
  `Papers.arxiv_2312_14863.isGenEdgeDistBalanced_lexProd_bot_iff`,
  `Papers.arxiv_2312_14863.isGenEdgeDistBalanced_lexProd_unique_right_iff`,
  `Papers.arxiv_2312_14863.not_isGenEdgeDistBalanced_lexProd_k23_e2`,
  `Papers.arxiv_2312_14863.isGenEdgeDistBalanced_lexProd_p3_e2_not_left`,
  `Papers.arxiv_2312_14863.isGenEdgeDistBalanced_lexProd_k1_k23`,
  `Papers.arxiv_2312_14863.not_isGenEdgeDistBalanced_lexProd_top_fin_two`.

## Source correspondence

Corresponds to Section 3 (`template.tex:179--283`) of
`template.tex` (`arXiv:2312.14863v1`):
* Cartesian product distances (`template.tex:183, 187--195`, via `SimpleGraph.edist_boxProd`,
  `SimpleGraph.edgePairEDist_boxProd`, `SimpleGraph.edgePairDist_boxProd`), Equations (3)--(6)
  (`template.tex:221--225`, via `SimpleGraph.closerEdgeCard_boxProd_left` and
  `SimpleGraph.closerEdgeCard_boxProd_right`), and Proposition 3.1 (`template.tex:197--243`):
  `isGenEdgeDistBalanced_boxProd_iff`, `isCoorientedGenBalanced_boxProd`,
  `isGenEdgeDistBalanced_boxProd_of_cooriented`, `isGenEdgeDistBalanced_boxProd_g420_g420`,
  `not_isGenDistBalanced_boxProd_k1_k23`, `isGenEdgeDistBalanced_boxProd_g420_g18_3`.
* Lexicographic vertex and edge-pair distance formulas (`template.tex:247, 256--265`, with
  `SimpleGraph.dist_lexProd_of_nontrivial`, plus `[Nontrivial V]` / `SimpleGraph.dist`-totalization
  hypothesis-sharpness witness): `edgePairEDist_lexProd_of_nontrivial`,
  `edgePairDist_lexProd_of_nontrivial`, `lexProd_dist_hypothesis_sharpness`.
* Proposition 3.2 (`template.tex:267--282`), exact closer-edge identity, and counterexamples:
  `closerEdgeCard_lexProd_bot`, `closerEdgeCard_lexProd_bot_eq_degree`,
  `isGenEdgeDistBalanced_lexProd_bot_iff`, `isGenEdgeDistBalanced_lexProd_unique_right_iff`,
  `not_isGenEdgeDistBalanced_lexProd_k23_e2`, `isGenEdgeDistBalanced_lexProd_p3_e2_not_left`,
  `isGenEdgeDistBalanced_lexProd_k1_k23`, `not_isGenEdgeDistBalanced_lexProd_top_fin_two`.

See `README.md#formalization-notes` (Section 3, items 7--8) for detailed notes on
Proposition 3.1 and Proposition 3.2.
-/

public section

namespace Papers.arxiv_2312_14863

open SimpleGraph

/-! ### 1. Cartesian Product Characterization, Sufficiency, and Counterexamples -/

section BoxProduct

variable {V W : Type*}

/-- Exact linear-ratio characterization of `IsGenEdgeDistBalanced (G □ H) t` on a Cartesian
product `G □ H` of finite connected simple graphs. -/
theorem isGenEdgeDistBalanced_boxProd_iff [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (t : ℕ) :
    IsGenEdgeDistBalanced (G □ H) t ↔
      (∀ ⦃a₁ a₂ : V⦄, G.Adj a₁ a₂ →
        (G.closerEdgeCard a₁ a₂ * Nat.card W + G.closerVertexCard a₁ a₂ * Nat.card H.edgeSet =
          t * (G.closerEdgeCard a₂ a₁ * Nat.card W +
            G.closerVertexCard a₂ a₁ * Nat.card H.edgeSet) ∨
        G.closerEdgeCard a₂ a₁ * Nat.card W + G.closerVertexCard a₂ a₁ * Nat.card H.edgeSet =
          t * (G.closerEdgeCard a₁ a₂ * Nat.card W +
            G.closerVertexCard a₁ a₂ * Nat.card H.edgeSet))) ∧
      (∀ ⦃b₁ b₂ : W⦄, H.Adj b₁ b₂ →
        (H.closerEdgeCard b₁ b₂ * Nat.card V + H.closerVertexCard b₁ b₂ * Nat.card G.edgeSet =
          t * (H.closerEdgeCard b₂ b₁ * Nat.card V +
            H.closerVertexCard b₂ b₁ * Nat.card G.edgeSet) ∨
        H.closerEdgeCard b₂ b₁ * Nat.card V + H.closerVertexCard b₂ b₁ * Nat.card G.edgeSet =
          t * (H.closerEdgeCard b₁ b₂ * Nat.card V +
            H.closerVertexCard b₁ b₂ * Nat.card G.edgeSet))) := by
  rw [isGenEdgeDistBalanced_def]
  constructor
  · intro h
    obtain ⟨b₀⟩ := hH.nonempty
    obtain ⟨a₀⟩ := hG.nonempty
    refine ⟨fun a₁ a₂ ha ↦ ?_, fun b₁ b₂ hb ↦ ?_⟩
    · have hprod := h (boxProd_adj.mpr (Or.inl ⟨ha, rfl⟩) : (G □ H).Adj (a₁, b₀) (a₂, b₀))
      rwa [closerEdgeCard_boxProd_left hH, closerEdgeCard_boxProd_left hH] at hprod
    · have hprod := h (boxProd_adj.mpr (Or.inr ⟨hb, rfl⟩) : (G □ H).Adj (a₀, b₁) (a₀, b₂))
      rwa [closerEdgeCard_boxProd_right hG, closerEdgeCard_boxProd_right hG] at hprod
  · rintro ⟨h1, h2⟩ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hadj
    rcases boxProd_adj.mp hadj with ⟨hGa, rfl⟩ | ⟨hHb, rfl⟩
    · rw [closerEdgeCard_boxProd_left hH, closerEdgeCard_boxProd_left hH]; exact h1 hGa
    · rw [closerEdgeCard_boxProd_right hG, closerEdgeCard_boxProd_right hG]; exact h2 hHb

/-- If `G` and `H` are finite, connected, and co-oriented generalized `t`-balanced, then their
Cartesian product `G □ H` is co-oriented generalized `t`-balanced. -/
theorem isCoorientedGenBalanced_boxProd [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    {t : ℕ} (hGc : IsCoorientedGenBalanced G t) (hHc : IsCoorientedGenBalanced H t) :
    IsCoorientedGenBalanced (G □ H) t := by
  rw [isCoorientedGenBalanced_def]
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hadj
  rcases boxProd_adj.mp hadj with ⟨hGa, rfl⟩ | ⟨hHb, rfl⟩
  · rw [closerVertexCard_boxProd_left hH, closerVertexCard_boxProd_left hH,
      closerEdgeCard_boxProd_left hH, closerEdgeCard_boxProd_left hH]
    rcases (isCoorientedGenBalanced_def G t).mp hGc hGa with ⟨hv, he⟩ | ⟨hv, he⟩
    · exact Or.inl ⟨by rw [hv]; ring, by rw [he, hv]; ring⟩
    · exact Or.inr ⟨by rw [hv]; ring, by rw [he, hv]; ring⟩
  · rw [closerVertexCard_boxProd_right hG, closerVertexCard_boxProd_right hG,
      closerEdgeCard_boxProd_right hG, closerEdgeCard_boxProd_right hG]
    rcases (isCoorientedGenBalanced_def H t).mp hHc hHb with ⟨hv, he⟩ | ⟨hv, he⟩
    · exact Or.inl ⟨by rw [hv]; ring, by rw [he, hv]; ring⟩
    · exact Or.inr ⟨by rw [hv]; ring, by rw [he, hv]; ring⟩

/-- If `G` and `H` are finite, connected, and co-oriented generalized `t`-balanced, then `G □ H`
is generalized `t`-edge distance-balanced. -/
theorem isGenEdgeDistBalanced_boxProd_of_cooriented [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    {t : ℕ} (hGc : IsCoorientedGenBalanced G t) (hHc : IsCoorientedGenBalanced H t) :
    IsGenEdgeDistBalanced (G □ H) t := by
  rw [isGenEdgeDistBalanced_def]
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hadj
  rcases boxProd_adj.mp hadj with ⟨hGa, rfl⟩ | ⟨hHb, rfl⟩
  · rw [closerEdgeCard_boxProd_left hH, closerEdgeCard_boxProd_left hH]
    rcases (isCoorientedGenBalanced_def G t).mp hGc hGa with ⟨hv, he⟩ | ⟨hv, he⟩
    · exact Or.inl (by rw [he, hv]; ring)
    · exact Or.inr (by rw [he, hv]; ring)
  · rw [closerEdgeCard_boxProd_right hG, closerEdgeCard_boxProd_right hG]
    rcases (isCoorientedGenBalanced_def H t).mp hHc hHb with ⟨hv, he⟩ | ⟨hv, he⟩
    · exact Or.inl (by rw [he, hv]; ring)
    · exact Or.inr (by rw [he, hv]; ring)

/-- The Cartesian product `subsetComplementGraph 4 5 □ subsetComplementGraph 4 5`
(`G_{4,20} □ G_{4,20}`) is generalized `2`-edge distance-balanced, with both factors finite,
connected, and edge-nonempty. -/
theorem isGenEdgeDistBalanced_boxProd_g420_g420 :
    IsGenEdgeDistBalanced (subsetComplementGraph 4 5 □ subsetComplementGraph 4 5) 2 :=
  isGenEdgeDistBalanced_boxProd_of_cooriented
    (connected_subsetComplementGraph (by decide) (by decide))
    (connected_subsetComplementGraph (by decide) (by decide))
    isCoorientedGenBalanced_subsetComplementGraph_four_five
    isCoorientedGenBalanced_subsetComplementGraph_four_five

private lemma connected_completeBipartite_fin_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Connected :=
  ⟨fun u v ↦ by
    rcases u with i | j <;> rcases v with i' | j'
    · exact (Adj.reachable
        (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl i) (.inr 0))).trans
        (Adj.reachable (by simp))
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact (Adj.reachable
        (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inr j) (.inl 0))).trans
        (Adj.reachable (by simp))⟩

/-- Edgeless single-vertex boundary witness for `isGenEdgeDistBalanced_boxProd_iff`: when the left
factor is `K₁ = (⊤ : SimpleGraph Unit)`, `K₁ □ K_{2,3}` is generalized `2`-edge distance-balanced
because `K₁` has empty edge set, even though `K_{2,3}` is not generalized `2`-distance-balanced. -/
theorem not_isGenDistBalanced_boxProd_k1_k23 :
    (⊤ : SimpleGraph Unit).Connected ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).Connected ∧
      IsGenEdgeDistBalanced
        ((⊤ : SimpleGraph Unit) □ completeBipartiteGraph (Fin 2) (Fin 3)) 2 ∧
      ¬ IsGenDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 := by
  have hconn23 := connected_completeBipartite_fin_two_three
  refine ⟨connected_top, hconn23, ?_, not_isGenDistBalanced_completeBipartite_fin_two_three_two⟩
  rw [isGenEdgeDistBalanced_boxProd_iff connected_top hconn23 2]
  refine ⟨fun a₁ a₂ ha ↦ by simp at ha, fun b₁ b₂ hb ↦ ?_⟩
  have hempty : IsEmpty (⊤ : SimpleGraph Unit).edgeSet := ⟨fun ⟨s, hs⟩ ↦ by
    induction s using Sym2.ind with | _ u v => simp at hs⟩
  simpa [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.card_unique] using
    (isGenEdgeDistBalanced_def (completeBipartiteGraph (Fin 2) (Fin 3)) 2).mp
      isGenEdgeDistBalanced_completeBipartite_fin_two_three hb

/-- Non-degenerate counterexample with finite, connected, edge-nonempty factors (`60` and `918`
edges respectively): `G_{4,20} □ G_{18,17,3}` is generalized `2`-edge distance-balanced even though
`G_{18,17,3}` is neither generalized `2`-edge distance-balanced nor generalized
`2`-distance-balanced. -/
theorem isGenEdgeDistBalanced_boxProd_g420_g18_3 :
    (subsetComplementGraph 4 5).Connected ∧
      (subsetComplementGraph 18 3).Connected ∧
      Nat.card (subsetComplementGraph 4 5).edgeSet = 60 ∧
      Nat.card (subsetComplementGraph 18 3).edgeSet = 918 ∧
      IsGenEdgeDistBalanced (subsetComplementGraph 4 5 □ subsetComplementGraph 18 3) 2 ∧
      ¬ IsGenEdgeDistBalanced (subsetComplementGraph 18 3) 2 ∧
      ¬ IsGenDistBalanced (subsetComplementGraph 18 3) 2 := by
  have hGconn := connected_subsetComplementGraph (a := 4) (k := 5) (by decide) (by decide)
  have hHconn := connected_subsetComplementGraph (a := 18) (k := 3) (by decide) (by decide)
  have hVG : Nat.card (Fin 4 ⊕ (Fin 4 × Fin 5)) = 24 := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hEG : Nat.card (subsetComplementGraph 4 5).edgeSet = 60 := by
    rw [natCard_edgeSet_subsetComplementGraph]
  have hEH : Nat.card (subsetComplementGraph 18 3).edgeSet = 918 := by
    rw [natCard_edgeSet_subsetComplementGraph]
  refine ⟨hGconn, hHconn, hEG, hEH, ?_,
    not_isGenEdgeDistBalanced_subsetComplementGraph_eighteen_three,
    not_isGenDistBalanced_subsetComplementGraph_eighteen_three⟩
  rw [isGenEdgeDistBalanced_boxProd_iff hGconn hHconn 2]
  refine ⟨fun a₁ a₂ ha ↦ ?_, fun b₁ b₂ hb ↦ ?_⟩
  · rcases (isCoorientedGenBalanced_def (subsetComplementGraph 4 5) 2).mp
        isCoorientedGenBalanced_subsetComplementGraph_four_five ha with ⟨hv, he⟩ | ⟨hv, he⟩
    · exact Or.inl (by rw [he, hv]; ring)
    · exact Or.inr (by rw [he, hv]; ring)
  · rcases b₁ with i | ⟨j, r⟩ <;> rcases b₂ with i' | ⟨j', r'⟩
    · simp at hb
    · rw [subsetComplementGraph_adj_inl_inr] at hb
      rw [closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide) hb,
        closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide) hb,
        closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide) hb,
        closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide) hb, hVG, hEG]
      exact Or.inl (by norm_num)
    · rw [subsetComplementGraph_adj_inr_inl] at hb
      rw [closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide) hb.symm,
        closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide) hb.symm,
        closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide) hb.symm,
        closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide) hb.symm, hVG, hEG]
      exact Or.inr (by norm_num)
    · simp at hb

end BoxProduct

/-! ### 2. Lexicographic Product Edge-Pair Distance Formulas -/

section LexProductDistances

variable {V W : Type*}

private lemma edist_lexProd_of_nontrivial [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (H : SimpleGraph W) [DecidableEq V] (x y : V × W) :
    (G.lexProd H).edist x y =
      if x.1 = y.1 then min 2 (H.edist x.2 y.2) else G.edist x.1 y.1 := by
  by_cases hfst : x.1 = y.1
  · simp only [hfst, ↓reduceIte]
    exact (Prod.ext hfst rfl : x = (y.1, x.2)).symm ▸
      edist_lexProd_same_of_nontrivial hG y.1 x.2 y.2
  · simp only [hfst, ↓reduceIte]; exact edist_lexProd_of_ne_fst hfst

/-- Extended edge-pair distance in `G.lexProd H` when `G` is connected on a nontrivial vertex type
`V`, expanding as the four-branch minimum over endpoint pairs with `min 2 (H.edist _ _)` on equal
first coordinates and `G.edist _ _` on distinct first coordinates. -/
theorem edgePairEDist_lexProd_of_nontrivial [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) [DecidableEq V] (p₁ q₁ p₂ q₂ : V × W) :
    (G.lexProd H).edgePairEDist s(p₁, q₁) s(p₂, q₂) =
      min (min (if p₁.1 = p₂.1 then min 2 (H.edist p₁.2 p₂.2) else G.edist p₁.1 p₂.1)
          (if p₁.1 = q₂.1 then min 2 (H.edist p₁.2 q₂.2) else G.edist p₁.1 q₂.1))
        (min (if q₁.1 = p₂.1 then min 2 (H.edist q₁.2 p₂.2) else G.edist q₁.1 p₂.1)
          (if q₁.1 = q₂.1 then min 2 (H.edist q₁.2 q₂.2) else G.edist q₁.1 q₂.1)) := by
  simp [edgePairEDist_mk, edist_lexProd_of_nontrivial hG H]

/-- Natural-number edge-pair distance in `G.lexProd H` when `G` is connected on a nontrivial
vertex type `V`, expanding as the four-branch minimum over endpoint pairs without requiring
connectivity of `H`. -/
theorem edgePairDist_lexProd_of_nontrivial [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (H : SimpleGraph W) [DecidableEq V] [DecidableEq W] [DecidableRel H.Adj]
    (p₁ q₁ p₂ q₂ : V × W) :
    (G.lexProd H).edgePairDist s(p₁, q₁) s(p₂, q₂) =
      min (min (if p₁.1 = p₂.1 then (if p₁.2 = p₂.2 then 0 else if H.Adj p₁.2 p₂.2 then 1 else 2)
            else G.dist p₁.1 p₂.1)
          (if p₁.1 = q₂.1 then (if p₁.2 = q₂.2 then 0 else if H.Adj p₁.2 q₂.2 then 1 else 2)
            else G.dist p₁.1 q₂.1))
        (min (if q₁.1 = p₂.1 then (if q₁.2 = p₂.2 then 0 else if H.Adj q₁.2 p₂.2 then 1 else 2)
            else G.dist q₁.1 p₂.1)
          (if q₁.1 = q₂.1 then (if q₁.2 = q₂.2 then 0 else if H.Adj q₁.2 q₂.2 then 1 else 2)
            else G.dist q₁.1 q₂.1)) := by
  simp [edgePairDist_mk, dist_lexProd_of_nontrivial hG]

private lemma val_sub_le_walk_length_pathGraph {n : ℕ} :
    ∀ {u v : Fin n} (p : (pathGraph n).Walk u v), v.1 - u.1 ≤ p.length
  | _, _, .nil => by omega
  | _, _, .cons h q => by
    have hw := pathGraph_adj.mp h
    have hq := val_sub_le_walk_length_pathGraph q
    simp only [Walk.length_cons]; omega

private lemma val_sub_le_dist_pathGraph {n : ℕ} (hn : n ≠ 0) (u v : Fin n) :
    v.1 - u.1 ≤ (pathGraph n).dist u v := by
  obtain ⟨p, hp⟩ := (connected_pathGraph.mpr hn u v).exists_walk_length_eq_dist
  exact hp ▸ val_sub_le_walk_length_pathGraph p

/-- Hypothesis-sharpness and `SimpleGraph.dist`-totalization boundary witness for
`edgePairEDist_lexProd_of_nontrivial` and `edgePairDist_lexProd_of_nontrivial`: dropping
`[Nontrivial V]` (`K₁[P₄]` and `K₁[P₆]`) or writing `min 2 (H.dist _ _)` with totalized
`SimpleGraph.dist = 0` on disconnected `H` (`K₂[E₂]`, instead of `H.edist` or the `0 / 1 / 2`
branch) changes the value. -/
theorem lexProd_dist_hypothesis_sharpness :
    ((⊤ : SimpleGraph Unit).lexProd (pathGraph 4)).Connected ∧
      ((⊤ : SimpleGraph Unit).lexProd (pathGraph 4)).dist ((), 0) ((), 3) = 3 ∧
      ((⊤ : SimpleGraph Unit).lexProd (pathGraph 4)).dist ((), 0) ((), 3) ≠
        min 2 ((pathGraph 4).dist 0 3) ∧
      ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).Connected ∧
      ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).dist (0, 0) (0, 1) = 2 ∧
      ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).dist (0, 0) (0, 1) ≠
        min 2 ((⊥ : SimpleGraph (Fin 2)).dist 0 1) ∧
      ((⊤ : SimpleGraph Unit).lexProd (pathGraph 6)).Connected ∧
      ((⊤ : SimpleGraph Unit).lexProd (pathGraph 6)).edgePairDist
        s(((), 0), ((), 1)) s(((), 4), ((), 5)) = 3 ∧
      ((⊤ : SimpleGraph Unit).lexProd (pathGraph 6)).edgePairDist
        s(((), 0), ((), 1)) s(((), 4), ((), 5)) ≠
          min (min (min 2 ((pathGraph 6).dist 0 4)) (min 2 ((pathGraph 6).dist 0 5)))
            (min (min 2 ((pathGraph 6).dist 1 4)) (min 2 ((pathGraph 6).dist 1 5))) := by
  have hconn4 : ((⊤ : SimpleGraph Unit).lexProd (pathGraph 4)).Connected := by
    rw [(lexProdUniqueLeftIso _ _).connected_iff]; exact connected_pathGraph.mpr (by decide)
  have hconn6 : ((⊤ : SimpleGraph Unit).lexProd (pathGraph 6)).Connected := by
    rw [(lexProdUniqueLeftIso _ _).connected_iff]; exact connected_pathGraph.mpr (by decide)
  have hconn_k2e2 : ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).Connected :=
    ⟨Preconnected.lexProd_of_nontrivial connected_top.preconnected _⟩
  have hdist_p4 : (pathGraph 4).dist 0 3 = 3 := by
    have h03 := dist_lexProd_subsingleton_vs_nontrivial_witness.1
    rwa [dist_lexProd_same_of_subsingleton] at h03
  have hdist_k2e2 :
      ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).dist (0, 0) (0, 1) = 2 := by
    rw [dist_lexProd_of_nontrivial connected_top]; decide
  have hd04 := val_sub_le_dist_pathGraph (n := 6) (by decide) 0 4
  have hd05 := val_sub_le_dist_pathGraph (n := 6) (by decide) 0 5
  have hd15 := val_sub_le_dist_pathGraph (n := 6) (by decide) 1 5
  have hd14_ge := val_sub_le_dist_pathGraph (n := 6) (by decide) 1 4
  have hd14_le : (pathGraph 6).dist 1 4 ≤ 3 :=
    (dist_le (Walk.cons (by decide : (pathGraph 6).Adj 1 2)
      (Walk.cons (by decide : (pathGraph 6).Adj 2 3)
        (Walk.cons (by decide : (pathGraph 6).Adj 3 4) Walk.nil)))).trans_eq (by simp)
  dsimp at hd04 hd05 hd15 hd14_ge
  have hepd6 : ((⊤ : SimpleGraph Unit).lexProd (pathGraph 6)).edgePairDist
      s(((), 0), ((), 1)) s(((), 4), ((), 5)) = 3 := by
    rw [edgePairDist_mk]; simp only [dist_lexProd_same_of_subsingleton]; omega
  have hrhs6 : min (min (min 2 ((pathGraph 6).dist 0 4)) (min 2 ((pathGraph 6).dist 0 5)))
      (min (min 2 ((pathGraph 6).dist 1 4)) (min 2 ((pathGraph 6).dist 1 5))) = 2 := by omega
  exact ⟨hconn4, dist_lexProd_subsingleton_vs_nontrivial_witness.1,
    by rw [dist_lexProd_subsingleton_vs_nontrivial_witness.1, hdist_p4]; decide,
    hconn_k2e2, hdist_k2e2, by rw [hdist_k2e2, dist_bot]; decide,
    hconn6, hepd6, by rw [hepd6, hrhs6]; decide⟩

end LexProductDistances

/-! ### 3. Lexicographic Product Characterization and Counterexamples -/

section LexProductBalanced

variable {V W : Type*}

private def lexProdBotEdgeProj (G : SimpleGraph V) (W : Type*) :
    (G.lexProd (⊥ : SimpleGraph W)).edgeSet → G.edgeSet :=
  fun ⟨s, hs⟩ ↦ ⟨Sym2.map Prod.fst s, by
    induction s using Sym2.ind with
    | _ p q => simp only [Sym2.map_mk, mem_edgeSet] at hs ⊢; exact lexProd_bot_adj.mp hs⟩

private def lexProdBotEdgeLift {G : SimpleGraph V} (W : Type*) {u v : V} (huv : G.Adj u v)
    (p : W × W) : (G.lexProd (⊥ : SimpleGraph W)).edgeSet :=
  ⟨s((u, p.1), (v, p.2)), lexProd_bot_adj.mpr huv⟩

private lemma lexProdBotEdgeLift_injective {G : SimpleGraph V} (W : Type*) {u v : V}
    (huv : G.Adj u v) : Function.Injective (lexProdBotEdgeLift W huv) := by
  rintro ⟨w₁, w₂⟩ ⟨w₁', w₂'⟩ h
  have hval := congrArg Subtype.val h
  simp only [lexProdBotEdgeLift, Sym2.eq_iff, Prod.mk.injEq] at hval
  rcases hval with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨h1, _⟩, _⟩
  · exact Prod.ext h1 h2
  · exact absurd h1 huv.ne

private lemma range_lexProdBotEdgeLift {G : SimpleGraph V} (W : Type*) {u v : V}
    (huv : G.Adj u v) :
    Set.range (lexProdBotEdgeLift W huv) = lexProdBotEdgeProj G W ⁻¹' {⟨s(u, v), huv⟩} := by
  ext ⟨s, hs⟩
  refine ⟨fun ⟨⟨w₁, w₂⟩, h⟩ ↦ by rw [← h]; rfl, fun hmem ↦ ?_⟩
  induction s using Sym2.ind with
  | _ p q =>
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hmem) with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · refine ⟨(p.2, q.2), Subtype.ext ?_⟩
      change s((u, p.2), (v, q.2)) = s(p, q); simp [Prod.ext_iff, hp, hq]
    · refine ⟨(q.2, p.2), Subtype.ext ?_⟩
      change s((u, q.2), (v, p.2)) = s(p, q); simp [Prod.ext_iff, hp, hq]

private lemma edgeEDist_lexProd_of_not_mem {G : SimpleGraph V} {H : SimpleGraph W} {a u v : V}
    (ha : a ∉ s(u, v)) (b w₁ w₂ : W) :
    (G.lexProd H).edgeEDist (a, b) s((u, w₁), (v, w₂)) = G.edgeEDist a s(u, v) := by
  have hau : a ≠ u := fun h ↦ ha (by simp [h])
  have hav : a ≠ v := fun h ↦ ha (by simp [h])
  rw [edgeEDist_mk, edist_lexProd_of_ne_fst hau, edist_lexProd_of_ne_fst hav, ← edgeEDist_mk]

private lemma edgeEDist_lexProd_bot_left [DecidableEq W] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {a v : V} (hav : G.Adj a v) (b w₁ w₂ : W) :
    (G.lexProd (⊥ : SimpleGraph W)).edgeEDist (a, b) s((a, w₁), (v, w₂)) =
      if b = w₁ then 0 else 1 := by
  rw [edgeEDist_mk, edist_lexProd_same_of_nontrivial hG a b w₁,
    min_two_edist_eq_ite (⊥ : SimpleGraph W) b w₁, edist_lexProd_of_ne_fst hav.ne,
    edist_eq_one_iff_adj.mpr hav]
  by_cases hw : b = w₁
  · simp [hw]
  · simp only [hw, ↓reduceIte, bot_adj]; exact min_eq_right (by decide : (1 : ℕ∞) ≤ 2)

private lemma edgeEDist_eq_one_of_adj_mem {G : SimpleGraph V} {x y u v : V}
    (hxy : G.Adj x y) (hy : y ∈ s(u, v)) (hx : x ∉ s(u, v)) : G.edgeEDist x s(u, v) = 1 := by
  rcases Sym2.mem_iff.mp hy with rfl | rfl
  · have hv : x ≠ v := fun h ↦ hx (by simp [h])
    rw [edgeEDist_mk, edist_eq_one_iff_adj.mpr hxy,
      min_eq_left (Order.one_le_iff_pos.mpr (edist_pos_of_ne hv))]
  · have hu : x ≠ u := fun h ↦ hx (by simp [h])
    rw [edgeEDist_mk, edist_eq_one_iff_adj.mpr hxy,
      min_eq_right (Order.one_le_iff_pos.mpr (edist_pos_of_ne hu))]

private lemma ncard_closerEdgeSet_incident_left {G : SimpleGraph V} {a₁ a₂ : V}
    (hadj : G.Adj a₁ a₂) :
    {e : G.edgeSet | a₁ ∈ e.1 ∧ a₂ ∉ e.1}.ncard = Nat.card (G.neighborSet a₁) - 1 := by
  let f : G.neighborSet a₁ → G.edgeSet := fun v ↦ ⟨s(a₁, v.1), v.2⟩
  have hfinj : Function.Injective f := fun v₁ v₂ h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Subtype.ext h2
    · exact absurd h2.symm (G.ne_of_adj v₁.2)
  have himg : {e : G.edgeSet | a₁ ∈ e.1 ∧ a₂ ∉ e.1} =
      f '' {v : G.neighborSet a₁ | v.1 ≠ a₂} := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u w =>
      simp only [Set.mem_ofPred_eq, Sym2.mem_iff, Set.mem_image, Subtype.exists, f,
        Subtype.ext_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | rfl, ha2⟩
        · exact ⟨w, hs, fun h ↦ ha2 (Or.inr h.symm), rfl⟩
        · exact ⟨u, hs.symm, fun h ↦ ha2 (Or.inl h.symm), Sym2.eq_swap⟩
      · rintro ⟨v, _, hne, hseq⟩
        rcases Sym2.eq_iff.mp hseq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl rfl, fun h ↦ h.elim (fun h' ↦ hadj.ne h'.symm) (fun h' ↦ hne h'.symm)⟩
        · exact ⟨Or.inr rfl, fun h ↦ h.elim (fun h' ↦ hne h'.symm) (fun h' ↦ hadj.ne h'.symm)⟩
  have hdiff : {v : G.neighborSet a₁ | v.1 ≠ a₂} =
      (Set.univ : Set (G.neighborSet a₁)) \ {⟨a₂, hadj⟩} := by ext v; simp [Subtype.ext_iff]
  rw [himg, Set.ncard_image_of_injective _ hfinj, hdiff,
    Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ]

/-- Exact edge-closeness cardinality in `G.lexProd (⊥ : SimpleGraph W)` for finite `V` and `W`
with `Nontrivial V`, `Nonempty W`, and `G.Connected`:
`closerEdgeCard (a₁, b₁) (a₂, b₂) + |W| * (|W| - 1) * (deg_G(a₁) - 1) =
|W|^2 * G.closerEdgeCard a₁ a₂ + (|W| - 1)`. -/
theorem closerEdgeCard_lexProd_bot [Finite V] [Finite W] [Nontrivial V] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) {a₁ a₂ : V} (hadj : G.Adj a₁ a₂) (b₁ b₂ : W) :
    (G.lexProd (⊥ : SimpleGraph W)).closerEdgeCard (a₁, b₁) (a₂, b₂) +
        Nat.card W * (Nat.card W - 1) * (Nat.card (G.neighborSet a₁) - 1) =
      Nat.card W ^ 2 * G.closerEdgeCard a₁ a₂ + (Nat.card W - 1) := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype W
  let S := (G.lexProd (⊥ : SimpleGraph W)).closerEdgeSet (a₁, b₁) (a₂, b₂)
  let C₁ : Set G.edgeSet := {e | a₁ ∈ e.1 ∧ a₂ ∉ e.1}
  let C₀ : Set G.edgeSet := {e | e ∈ G.closerEdgeSet a₁ a₂ ∧ a₁ ∉ e.1}
  have hfib : ∀ e : G.edgeSet, (S ∩ lexProdBotEdgeProj G W ⁻¹' {e}).ncard =
      (if e = ⟨s(a₁, a₂), hadj⟩ then Nat.card W - 1 else 0) +
        (if e ∈ C₁ then Nat.card W else 0) + (if e ∈ C₀ then Nat.card W ^ 2 else 0) := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have hs' : G.Adj u v := (mem_edgeSet G).mp hs
      let f := lexProdBotEdgeLift W hs'
      have hcard_eq :
          (S ∩ lexProdBotEdgeProj G W ⁻¹' {⟨s(u, v), hs⟩}).ncard = (f ⁻¹' S).ncard := by
        rw [← range_lexProdBotEdgeLift W hs', ← Set.image_preimage_eq_inter_range,
          Set.ncard_image_of_injective _ (lexProdBotEdgeLift_injective W hs')]
      have hmem : ∀ w₁ w₂ : W, (w₁, w₂) ∈ f ⁻¹' S ↔
          (G.lexProd (⊥ : SimpleGraph W)).edgeEDist (a₁, b₁) s((u, w₁), (v, w₂)) <
            (G.lexProd (⊥ : SimpleGraph W)).edgeEDist (a₂, b₂) s((u, w₁), (v, w₂)) :=
        fun _ _ ↦ mem_closerEdgeSet _ _ _ _
      rw [hcard_eq]
      by_cases hmain : (⟨s(u, v), hs⟩ : G.edgeSet) = ⟨s(a₁, a₂), hadj⟩
      · have hn1 : (⟨s(u, v), hs⟩ : G.edgeSet) ∉ C₁ := fun h ↦ h.2 (hmain ▸ by simp)
        have hn0 : (⟨s(u, v), hs⟩ : G.edgeSet) ∉ C₀ := fun h ↦ h.2 (hmain ▸ by simp)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmain h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), add_zero, add_zero]
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hmain) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hset : f ⁻¹' S = (b₁, ·) '' ({b₂}ᶜ : Set W) := by
            ext ⟨w₁, w₂⟩; rw [hmem, edgeEDist_lexProd_bot_left hG hadj, Sym2.eq_swap,
              edgeEDist_lexProd_bot_left hG hadj.symm]
            by_cases hw1 : b₁ = w₁ <;> by_cases hw2 : b₂ = w₂ <;>
              simp [hw1, hw2, Ne.symm, eq_comm]
          rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
            Set.ncard_compl, Set.ncard_singleton]
        · have hset : f ⁻¹' S = (·, b₁) '' ({b₂}ᶜ : Set W) := by
            ext ⟨w₁, w₂⟩; rw [hmem, edgeEDist_lexProd_bot_left hG hadj.symm, Sym2.eq_swap,
              edgeEDist_lexProd_bot_left hG hadj]
            by_cases hw1 : b₂ = w₁ <;> by_cases hw2 : b₁ = w₂ <;>
              simp [hw1, hw2, Ne.symm, eq_comm]
          rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
            Set.ncard_compl, Set.ncard_singleton]
      · by_cases hC1 : (⟨s(u, v), hs⟩ : G.edgeSet) ∈ C₁
        · have hn0 : (⟨s(u, v), hs⟩ : G.edgeSet) ∉ C₀ := fun h ↦ h.2 hC1.1
          have hrhs := edgeEDist_eq_one_of_adj_mem hadj.symm hC1.1 hC1.2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmain),
            ite_eq_left_iff.mpr (fun h ↦ absurd hC1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), zero_add, add_zero]
          rcases Sym2.mem_iff.mp hC1.1 with rfl | rfl
          · have hset : f ⁻¹' S = (b₁, ·) '' Set.univ := by
              ext ⟨w₁, w₂⟩; rw [hmem, edgeEDist_lexProd_bot_left hG hs',
                edgeEDist_lexProd_of_not_mem hC1.2, hrhs]
              by_cases hw1 : b₁ = w₁ <;> simp [hw1]
            rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
              Set.ncard_univ]
          · have hset : f ⁻¹' S = (·, b₁) '' Set.univ := by
              ext ⟨w₁, w₂⟩; rw [hmem, edgeEDist_lexProd_of_not_mem hC1.2, hrhs, Sym2.eq_swap,
                edgeEDist_lexProd_bot_left hG hs'.symm]
              by_cases hw2 : b₁ = w₂ <;> simp [hw2]
            rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
              Set.ncard_univ]
        · by_cases hC0 : (⟨s(u, v), hs⟩ : G.edgeSet) ∈ C₀
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmain),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hC1),
              ite_eq_left_iff.mpr (fun h ↦ absurd hC0 h), zero_add, zero_add]
            have hed := (mem_closerEdgeSet G a₁ a₂ _).mp hC0.1
            have ha2 : a₂ ∉ s(u, v) := fun h ↦ not_lt_zero ((edgeEDist_eq_zero_iff G).mpr h ▸ hed)
            have hset : f ⁻¹' S = Set.univ := by
              ext ⟨w₁, w₂⟩; simp only [Set.mem_univ, iff_true, hmem,
                edgeEDist_lexProd_of_not_mem hC0.2, edgeEDist_lexProd_of_not_mem ha2]
              exact hed
            rw [hset, Set.ncard_univ, Nat.card_prod, sq]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmain),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hC1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hC0), add_zero, add_zero]
            have ha1 : a₁ ∉ s(u, v) := fun ha1 ↦ by
              have ha2 : a₂ ∈ s(u, v) := by by_contra hn; exact hC1 ⟨ha1, hn⟩
              rcases Sym2.mem_iff.mp ha1 with h1 | h1 <;> rcases Sym2.mem_iff.mp ha2 with h2 | h2
              · exact absurd (h1.trans h2.symm) hadj.ne
              · exact hmain (Subtype.ext (by subst h1 h2; rfl))
              · exact hmain (Subtype.ext (by subst h1 h2; exact Sym2.eq_swap))
              · exact absurd (h1.trans h2.symm) hadj.ne
            have hset : f ⁻¹' S = ∅ := by
              ext ⟨w₁, w₂⟩
              simp only [Set.mem_empty_iff_false, iff_false, hmem,
                edgeEDist_lexProd_of_not_mem ha1]
              by_cases ha2 : a₂ ∈ s(u, v)
              · rw [edgeEDist_eq_one_of_adj_mem hadj ha2 ha1]
                rcases Sym2.mem_iff.mp ha2 with rfl | rfl
                · rw [edgeEDist_lexProd_bot_left hG hs']; split_ifs <;> simp
                · rw [Sym2.eq_swap, edgeEDist_lexProd_bot_left hG hs'.symm]; split_ifs <;> simp
              · rw [edgeEDist_lexProd_of_not_mem ha2]
                exact fun hlt ↦ hC0 ⟨(mem_closerEdgeSet G a₁ a₂ _).mpr hlt, ha1⟩
            rw [hset, Set.ncard_empty]
  have hC1_sub : C₁ ⊆ G.closerEdgeSet a₁ a₂ := fun e ⟨ha1, ha2⟩ ↦
    (mem_closerEdgeSet G a₁ a₂ e).mpr <|
      ((edgeEDist_eq_zero_iff G).mpr ha1).symm ▸
        pos_iff_ne_zero.mpr fun h ↦ ha2 ((edgeEDist_eq_zero_iff G).mp h)
  have hG_part : G.closerEdgeCard a₁ a₂ = C₁.ncard + C₀.ncard := by
    have hdisj : Disjoint C₁ C₀ := Set.disjoint_left.mpr fun _ h1 h0 ↦ h0.2 h1.1
    have huniv : G.closerEdgeSet a₁ a₂ = C₁ ∪ C₀ := by
      ext e
      refine ⟨fun he ↦ ?_, fun h ↦ h.elim (fun h1 ↦ hC1_sub h1) (fun h0 ↦ h0.1)⟩
      by_cases ha1 : a₁ ∈ e.1
      · exact Or.inl ⟨ha1, fun ha2 ↦
          not_lt_zero ((edgeEDist_eq_zero_iff G).mpr ha2 ▸ (mem_closerEdgeSet G a₁ a₂ e).mp he)⟩
      · exact Or.inr ⟨he, ha1⟩
    rw [closerEdgeCard_def, huniv, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hsum_eq : S.ncard = ∑ e : G.edgeSet, (S ∩ lexProdBotEdgeProj G W ⁻¹' {e}).ncard := by
    rw [Set.ncard_eq_toFinset_card' S,
      Finset.card_eq_sum_card_fiberwise (f := lexProdBotEdgeProj G W)
        (t := (Finset.univ : Finset G.edgeSet)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Set.ncard_coe_finset]; congr 1; ext E; simp
  have hsplit : (∑ e : G.edgeSet, (S ∩ lexProdBotEdgeProj G W ⁻¹' {e}).ncard) =
      (Nat.card W - 1) + C₁.ncard * Nat.card W + C₀.ncard * Nat.card W ^ 2 := by
    simp only [hfib]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Set.mem_toFinset]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
      Set.ncard_eq_toFinset_card', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, Set.ncard_eq_toFinset_card']
  have hmul_w : Nat.card W + Nat.card W * (Nat.card W - 1) = Nat.card W ^ 2 := by
    calc Nat.card W + Nat.card W * (Nat.card W - 1)
        = Nat.card W * (1 + (Nat.card W - 1)) := by ring
      _ = Nat.card W * Nat.card W := by rw [add_comm, Nat.sub_add_cancel Nat.card_pos]
      _ = Nat.card W ^ 2 := (sq _).symm
  calc (G.lexProd (⊥ : SimpleGraph W)).closerEdgeCard (a₁, b₁) (a₂, b₂) +
        Nat.card W * (Nat.card W - 1) * (Nat.card (G.neighborSet a₁) - 1)
      = (Nat.card W - 1) + C₁.ncard * Nat.card W + C₀.ncard * Nat.card W ^ 2 +
          Nat.card W * (Nat.card W - 1) * C₁.ncard := by
        rw [closerEdgeCard_def, hsum_eq, hsplit, ncard_closerEdgeSet_incident_left hadj]
    _ = C₁.ncard * (Nat.card W + Nat.card W * (Nat.card W - 1)) +
          C₀.ncard * Nat.card W ^ 2 + (Nat.card W - 1) := by ring
    _ = Nat.card W ^ 2 * (C₁.ncard + C₀.ncard) + (Nat.card W - 1) := by rw [hmul_w]; ring
    _ = Nat.card W ^ 2 * G.closerEdgeCard a₁ a₂ + (Nat.card W - 1) := by rw [← hG_part]

/-- Degree-form corollary of `closerEdgeCard_lexProd_bot`. -/
theorem closerEdgeCard_lexProd_bot_eq_degree [Finite V] [Finite W] [Nontrivial V] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) {a₁ a₂ : V} (hadj : G.Adj a₁ a₂) (b₁ b₂ : W)
    [Fintype (G.neighborSet a₁)] :
    (G.lexProd (⊥ : SimpleGraph W)).closerEdgeCard (a₁, b₁) (a₂, b₂) +
        Nat.card W * (Nat.card W - 1) * (G.degree a₁ - 1) =
      Nat.card W ^ 2 * G.closerEdgeCard a₁ a₂ + (Nat.card W - 1) := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact closerEdgeCard_lexProd_bot hG hadj b₁ b₂

/-- Exact characterization of `IsGenEdgeDistBalanced (G.lexProd (⊥ : SimpleGraph W)) t` when `V`
is finite and nontrivial, `W` is finite and nonempty, and `G` is connected. -/
theorem isGenEdgeDistBalanced_lexProd_bot_iff [Finite V] [Finite W] [Nontrivial V] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) (t : ℕ) :
    IsGenEdgeDistBalanced (G.lexProd (⊥ : SimpleGraph W)) t ↔
      ∀ ⦃a₁ a₂ : V⦄, G.Adj a₁ a₂ →
        (Nat.card W ^ 2 * G.closerEdgeCard a₁ a₂ + (Nat.card W - 1) +
            t * (Nat.card W * (Nat.card W - 1) * (Nat.card (G.neighborSet a₂) - 1)) =
          t * (Nat.card W ^ 2 * G.closerEdgeCard a₂ a₁ + (Nat.card W - 1)) +
            Nat.card W * (Nat.card W - 1) * (Nat.card (G.neighborSet a₁) - 1)) ∨
        (Nat.card W ^ 2 * G.closerEdgeCard a₂ a₁ + (Nat.card W - 1) +
            t * (Nat.card W * (Nat.card W - 1) * (Nat.card (G.neighborSet a₁) - 1)) =
          t * (Nat.card W ^ 2 * G.closerEdgeCard a₁ a₂ + (Nat.card W - 1)) +
            Nat.card W * (Nat.card W - 1) * (Nat.card (G.neighborSet a₂) - 1)) := by
  rw [isGenEdgeDistBalanced_def]
  constructor
  · intro h a₁ a₂ hadj
    obtain ⟨b₀⟩ := ‹Nonempty W›
    have hprod := h (lexProd_bot_adj.mpr hadj :
      (G.lexProd (⊥ : SimpleGraph W)).Adj (a₁, b₀) (a₂, b₀))
    have h1 := closerEdgeCard_lexProd_bot hG hadj b₀ b₀
    have h2 := closerEdgeCard_lexProd_bot hG hadj.symm b₀ b₀
    exact hprod.imp (fun _ ↦ by nlinarith) (fun _ ↦ by nlinarith)
  · rintro h ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hadj
    have hadj' : G.Adj a₁ a₂ := lexProd_bot_adj.mp hadj
    have h1 := closerEdgeCard_lexProd_bot hG hadj' b₁ b₂
    have h2 := closerEdgeCard_lexProd_bot hG hadj'.symm b₂ b₁
    exact (h hadj').imp (fun _ ↦ by nlinarith) (fun _ ↦ by nlinarith)

/-- When `W` has a unique vertex, `G.lexProd H` is generalized `t`-edge distance-balanced iff
`G` is generalized `t`-edge distance-balanced. -/
theorem isGenEdgeDistBalanced_lexProd_unique_right_iff {V W : Type*} [Unique W]
    (G : SimpleGraph V) (H : SimpleGraph W) (t : ℕ) :
    IsGenEdgeDistBalanced (G.lexProd H) t ↔ IsGenEdgeDistBalanced G t :=
  (isGenEdgeDistBalanced_iff_of_iso (lexProdUniqueRightIso G H) t).symm

/-- Separation witness for lexicographic products with an edgeless right factor: `K_{2,3}` is
generalized `2`-edge distance-balanced and `E₂` is edgeless, yet `K_{2,3}[E₂]` is not generalized
`2`-edge distance-balanced (having closer-edge counts `(5, 3)` on every edge). -/
theorem not_isGenEdgeDistBalanced_lexProd_k23_e2 :
    IsGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 ∧
      ¬ IsGenEdgeDistBalanced
        ((completeBipartiteGraph (Fin 2) (Fin 3)).lexProd (⊥ : SimpleGraph (Fin 2))) 2 := by
  refine ⟨isGenEdgeDistBalanced_completeBipartite_fin_two_three, fun h ↦ ?_⟩
  have hconn := connected_completeBipartite_fin_two_three
  have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl 0) (.inr 0) := by simp
  have hprod := (isGenEdgeDistBalanced_def
      ((completeBipartiteGraph (Fin 2) (Fin 3)).lexProd (⊥ : SimpleGraph (Fin 2))) 2).mp h
    (lexProd_bot_adj.mpr hadj :
      ((completeBipartiteGraph (Fin 2) (Fin 3)).lexProd (⊥ : SimpleGraph (Fin 2))).Adj
        (.inl 0, (0 : Fin 2)) (.inr 0, (0 : Fin 2)))
  have h1 := closerEdgeCard_lexProd_bot hconn hadj (0 : Fin 2) (0 : Fin 2)
  have h2 := closerEdgeCard_lexProd_bot hconn hadj.symm (0 : Fin 2) (0 : Fin 2)
  have hc1 : (completeBipartiteGraph (Fin 2) (Fin 3)).closerEdgeCard (.inl 0) (.inr 0) = 2 := by
    rw [closerEdgeCard_completeBipartiteGraph_inl_inr, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hc2 : (completeBipartiteGraph (Fin 2) (Fin 3)).closerEdgeCard (.inr 0) (.inl 0) = 1 := by
    rw [closerEdgeCard_completeBipartiteGraph_inr_inl, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hd1 : Nat.card ((completeBipartiteGraph (Fin 2) (Fin 3)).neighborSet (.inl 0)) = 3 := by
    have hset : (completeBipartiteGraph (Fin 2) (Fin 3)).neighborSet (.inl 0) =
        Set.range Sum.inr := by ext (i | j) <;> simp [mem_neighborSet]
    rw [Nat.card_coe_set_eq, hset, ← Set.image_univ,
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hd2 : Nat.card ((completeBipartiteGraph (Fin 2) (Fin 3)).neighborSet (.inr 0)) = 2 := by
    have hset : (completeBipartiteGraph (Fin 2) (Fin 3)).neighborSet (.inr 0) =
        Set.range Sum.inl := by ext (i | j) <;> simp [mem_neighborSet]
    rw [Nat.card_coe_set_eq, hset, ← Set.image_univ,
      Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hW : Nat.card (Fin 2) = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hc1, hd1, hW] at h1; rw [hc2, hd2, hW] at h2
  rcases hprod with hL | hR <;> omega

private def pathGraphThreeLexProdBotIsoCompleteBipartite :
    ((pathGraph 3).lexProd (⊥ : SimpleGraph (Fin 2))) ≃g
      completeBipartiteGraph (Fin 2) (Fin 4) where
  toFun p := match p.1 with
    | 0 => .inr ⟨p.2.1, by omega⟩
    | 1 => .inl p.2
    | 2 => .inr ⟨2 + p.2.1, by omega⟩
  invFun
    | .inl w => (1, w)
    | .inr j => if h : j.1 < 2 then (0, ⟨j.1, h⟩) else (2, ⟨j.1 - 2, by omega⟩)
  left_inv p := by rcases p with ⟨i, w⟩; fin_cases i <;> fin_cases w <;> rfl
  right_inv x := by rcases x with w | j <;> [fin_cases w; fin_cases j] <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i₁, w₁⟩; rcases y with ⟨i₂, w₂⟩
    fin_cases i₁ <;> fin_cases w₁ <;> fin_cases i₂ <;> fin_cases w₂ <;>
      simp [completeBipartiteGraph_adj, pathGraph_adj]

/-- Separation witness showing that a generalized `3`-edge distance-balanced lexicographic product
need not have a generalized `3`-edge distance-balanced left factor:
`(pathGraph 3).lexProd (⊥ : SimpleGraph (Fin 2))` is isomorphic to `K_{2,4}` and hence generalized
`3`-edge distance-balanced, yet `pathGraph 3` is not. -/
theorem isGenEdgeDistBalanced_lexProd_p3_e2_not_left :
    IsGenEdgeDistBalanced ((pathGraph 3).lexProd (⊥ : SimpleGraph (Fin 2))) 3 ∧
      ¬ IsGenEdgeDistBalanced (pathGraph 3) 3 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [← isGenEdgeDistBalanced_iff_of_iso pathGraphThreeLexProdBotIsoCompleteBipartite 3]
    exact (isNicelyGenEdgeDistBalanced_completeBipartiteGraph
      (α := Fin 2) (β := Fin 4) (t := 3) (by simp) (by simp)).isGenEdgeDistBalanced
  · have hedge : ∀ e : (pathGraph 3).edgeSet,
        e = ⟨s(0, 1), by decide⟩ ∨ e = ⟨s(1, 2), by decide⟩ := by
      rintro ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
        rw [mem_edgeSet] at hs
        fin_cases u <;> fin_cases v <;> simp [pathGraph_adj] at hs <;> simp
    have hed0 : ∀ x : Fin 3,
        (pathGraph 3).edist 0 x = if x = 0 then 0 else if x = 1 then 1 else 2 := fun x ↦ by
      fin_cases x
      · simp
      · exact edist_eq_one_iff_adj.mpr (by decide)
      · exact edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩
    have hed1 : ∀ x : Fin 3, (pathGraph 3).edist 1 x = if x = 1 then 0 else 1 := fun x ↦ by
      fin_cases x <;> [exact edist_eq_one_iff_adj.mpr (by decide); simp;
        exact edist_eq_one_iff_adj.mpr (by decide)]
    have hset01 : (pathGraph 3).closerEdgeSet 0 1 = ∅ := by
      ext e; rcases hedge e with rfl | rfl <;> simp [mem_closerEdgeSet, edgeEDist_mk, hed0, hed1]
    have hset10 : (pathGraph 3).closerEdgeSet 1 0 = {⟨s(1, 2), by decide⟩} := by
      ext e; rcases hedge e with rfl | rfl <;> simp [mem_closerEdgeSet, edgeEDist_mk, hed0, hed1]
    have hc01 : (pathGraph 3).closerEdgeCard 0 1 = 0 := by
      rw [closerEdgeCard_def, hset01, Set.ncard_empty]
    have hc10 : (pathGraph 3).closerEdgeCard 1 0 = 1 := by
      rw [closerEdgeCard_def, hset10, Set.ncard_singleton]
    rcases (isGenEdgeDistBalanced_def (pathGraph 3) 3).mp h (by decide : (pathGraph 3).Adj 0 1)
      with hL | hR <;> omega

/-- Single-vertex base boundary witness: when the left factor is the edgeless `1`-vertex graph
`K₁ = (⊤ : SimpleGraph Unit)`, `K₁[K_{2,3}]` is isomorphic to `K_{2,3}` (`lexProdUniqueLeftIso`)
and hence generalized `2`-edge distance-balanced even though `K_{2,3}` is not edgeless. -/
theorem isGenEdgeDistBalanced_lexProd_k1_k23 :
    IsGenEdgeDistBalanced
        ((⊤ : SimpleGraph Unit).lexProd (completeBipartiteGraph (Fin 2) (Fin 3))) 2 ∧
      completeBipartiteGraph (Fin 2) (Fin 3) ≠ ⊥ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [← isGenEdgeDistBalanced_iff_of_iso
      (lexProdUniqueLeftIso (⊤ : SimpleGraph Unit) (completeBipartiteGraph (Fin 2) (Fin 3))) 2]
    exact isGenEdgeDistBalanced_completeBipartite_fin_two_three
  · have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl 0) (.inr 0) := by simp
    rw [h] at hadj; exact hadj

/-- General obstruction for lexicographic products over `K₂`: for any finite `W` with
`2 ≤ Nat.card W`, any `1 < t`, and any graph `H` on `W`, `(⊤ : SimpleGraph (Fin 2)).lexProd H`
is never generalized `t`-edge distance-balanced. -/
theorem not_isGenEdgeDistBalanced_lexProd_top_fin_two {W : Type*} [Finite W] (t : ℕ)
    (hW : 2 ≤ Nat.card W) (ht : 1 < t) (H : SimpleGraph W) :
    ¬ IsGenEdgeDistBalanced ((⊤ : SimpleGraph (Fin 2)).lexProd H) t := by
  intro hbal
  have hnt : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₀, w₁, hne⟩ := exists_pair_ne W
  let σ₀ : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.swap 0 1, map_rel_iff' := fun {a b} ↦ by simp }
  let σ := Iso.lexProdCongr σ₀ (Iso.refl (G := H))
  have heq_card : ((⊤ : SimpleGraph (Fin 2)).lexProd H).closerEdgeCard (1, w₀) (0, w₀) =
      ((⊤ : SimpleGraph (Fin 2)).lexProd H).closerEdgeCard (0, w₀) (1, w₀) := by
    simpa [σ, σ₀] using σ.closerEdgeCard_eq (0, w₀) (1, w₀)
  have hadj : ((⊤ : SimpleGraph (Fin 2)).lexProd H).Adj (0, w₀) (1, w₀) :=
    lexProd_adj.mpr (Or.inl (by simp))
  have hadj_w : ((⊤ : SimpleGraph (Fin 2)).lexProd H).Adj (0, w₀) (1, w₁) :=
    lexProd_adj.mpr (Or.inl (by simp))
  have hmem : ⟨s((0, w₀), (1, w₁)), hadj_w⟩ ∈
      ((⊤ : SimpleGraph (Fin 2)).lexProd H).closerEdgeSet (0, w₀) (1, w₀) := by
    rw [mem_closerEdgeSet, (edgeEDist_eq_zero_iff _).mpr (by simp)]
    refine pos_iff_ne_zero.mpr fun h ↦ ?_
    rcases Sym2.mem_iff.mp ((edgeEDist_eq_zero_iff _).mp h) with h01 | hw
    · have h01' : (1 : Fin 2) = 0 := congrArg Prod.fst h01
      exact absurd h01' (by decide)
    · exact hne (congrArg Prod.snd hw)
  have hcard_pos : 1 ≤ ((⊤ : SimpleGraph (Fin 2)).lexProd H).closerEdgeCard (0, w₀) (1, w₀) := by
    rw [closerEdgeCard_def]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmem⟩
  rcases (isGenEdgeDistBalanced_def ((⊤ : SimpleGraph (Fin 2)).lexProd H) t).mp hbal hadj with
      hL | hR <;> (rw [heq_card] at *; nlinarith)

end LexProductBalanced

end Papers.arxiv_2312_14863
