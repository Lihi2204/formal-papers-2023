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

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Nicely Generalized $t$-Edge Distance-Balanced Graphs

This module formalizes the nicely generalized $t$-edge distance-balanced (`Gt-NEDB`) theory in
Section 4 of Zohreh Aliannejadi, Mehdi Alaeiyan, and Alireza Gilani, *Generalized $t$-Edge
Distance-Balanced Graphs* (`arXiv:2312.14863v1`), inside `namespace Papers.arxiv_2312_14863`
under standard Lean axioms, covering bipartite `Gt-EDB` versus `Gt-NEDB` separation, equidistant
edge counts and edge-Szeged index formulas (Lemma 4.1), diameter bounds (Lemma 4.2), and Cartesian
products of `Gt-NEDB` graphs (Lemma 4.3).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2312_14863`:

* **Bipartite `Gt-EDB` vs `Gt-NEDB`**:
  `isGenEdgeDistBalanced_not_isNicelyGenEdgeDistBalanced_k2`,
  `isGenEdgeDistBalanced_not_isNicelyGenEdgeDistBalanced_bipartite_boxProd`.
* **Equidistant edge counts, uniqueness of $\acute{\gamma}$, and edge-Szeged index (Lemma 4.1)**:
  `Papers.arxiv_2312_14863.unique_gamma_of_isNicelyGenEdgeDistBalanced`,
  `Papers.arxiv_2312_14863.equidistEdgeCard_eq_of_isNicelyGenEdgeDistBalanced`,
  `Papers.arxiv_2312_14863.exists_edgeSzegedIndex_eq_of_isNicelyGenEdgeDistBalanced`,
  `Papers.arxiv_2312_14863.not_equidistEdgeCard_eq_sub_one_k23`.
* **Diameter bound (Lemma 4.2)**:
  `Papers.arxiv_2312_14863.diam_sub_one_le_of_isNicelyGenEdgeDistBalanced`,
  `Papers.arxiv_2312_14863.not_diam_sub_one_le_at_t_zero_k13`,
  `Papers.arxiv_2312_14863.diam_subsetComplementGraph_four_five_eq`.
* **Cartesian products of `Gt-NEDB` graphs (Lemma 4.3)**:
  `Papers.arxiv_2312_14863.isNicelyGenEdgeDistBalanced_boxProd_iff`,
  `Papers.arxiv_2312_14863.isNicelyGenEdgeDistBalanced_boxProd_of_cooriented_nicely`,
  `Papers.arxiv_2312_14863.isNicelyEdgeDistBalanced_boxProd_of_nicely`,
  `Papers.arxiv_2312_14863.isNicelyGenEdgeDistBalanced_boxProd_g420_g420`,
  `Papers.arxiv_2312_14863.not_isNicelyGenEdgeDistBalanced_boxProd_k23_k23`,
  `Papers.arxiv_2312_14863.isNicelyGenEdgeDistBalanced_boxProd_k1_k23_not_ndb`,
  `Papers.arxiv_2312_14863.isNicelyEdgeDistBalanced_boxProd_k2_k2_not_factors`.

## Source correspondence

Corresponds to the `Gt-NEDB` portion of Section 4 (`template.tex:284–330`) of
`template.tex` (`arXiv:2312.14863v1`):

* Introductory claim (`Gt-NEDB ⊆ Gt-EDB` and bipartite `Gt-EDB` vs `Gt-NEDB`):
  `IsNicelyGenEdgeDistBalanced.isGenEdgeDistBalanced`,
  `isGenEdgeDistBalanced_not_isNicelyGenEdgeDistBalanced_k2`,
  `isGenEdgeDistBalanced_not_isNicelyGenEdgeDistBalanced_bipartite_boxProd`.
* Lemma 4.1: `unique_gamma_of_isNicelyGenEdgeDistBalanced`,
  `equidistEdgeCard_eq_of_isNicelyGenEdgeDistBalanced`,
  `exists_edgeSzegedIndex_eq_of_isNicelyGenEdgeDistBalanced`,
  `not_equidistEdgeCard_eq_sub_one_k23`.
* Lemma 4.2: `diam_sub_one_le_of_isNicelyGenEdgeDistBalanced`,
  `not_diam_sub_one_le_at_t_zero_k13`, `diam_subsetComplementGraph_four_five_eq`.
* Lemma 4.3: `isNicelyGenEdgeDistBalanced_boxProd_iff`,
  `isNicelyGenEdgeDistBalanced_boxProd_of_cooriented_nicely`,
  `isNicelyEdgeDistBalanced_boxProd_of_nicely`,
  `isNicelyGenEdgeDistBalanced_boxProd_g420_g420`,
  `not_isNicelyGenEdgeDistBalanced_boxProd_k23_k23`,
  `isNicelyGenEdgeDistBalanced_boxProd_k1_k23_not_ndb`,
  `isNicelyEdgeDistBalanced_boxProd_k2_k2_not_factors`.

See `README.md#formalization-notes` for detailed notes on bipartite `Gt-EDB` graphs failing
`Gt-NEDB`, the equidistant-edge `- 1` discrepancy in Lemma 4.1, and the co-orientation and
`Gt-NDB` hypotheses in Lemma 4.3.
-/

public section

namespace Papers.arxiv_2312_14863

open SimpleGraph

/-! ### 1. Bipartite `Gt-EDB` versus `Gt-NEDB` and Lemma 4.1 -/

section NicelyIntroAndLemma41

variable {V : Type*}

private lemma connected_completeBipartite_of_nontrivial {α β : Type*} [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] (h : Nontrivial α ∨ Nontrivial β) :
    (completeBipartiteGraph α β).Connected :=
  connected_iff_ediam_ne_top.mpr (by rw [ediam_completeBipartiteGraph_eq_two h]; simp)

private lemma isBipartite_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsBipartite) (hH : H.IsBipartite) : (G □ H).IsBipartite := by
  obtain ⟨cG⟩ := hG
  obtain ⟨cH⟩ := hH
  refine ⟨Coloring.mk (fun p ↦ cG p.1 + cH p.2) fun {u v} huv ↦ ?_⟩
  rcases boxProd_adj.mp huv with ⟨hGa, hb⟩ | ⟨hHb, ha⟩
  · have hvalid : cG u.1 ≠ cG v.1 := cG.valid hGa
    have h1 := Fin.isLt (cG u.1)
    have h2 := Fin.isLt (cG v.1)
    have h3 := Fin.isLt (cH u.2)
    rw [hb]
    intro heq
    have hv := congrArg Fin.val heq
    exact hvalid (Fin.ext (by omega))
  · have hvalid : cH u.2 ≠ cH v.2 := cH.valid hHb
    have h1 := Fin.isLt (cH u.2)
    have h2 := Fin.isLt (cH v.2)
    have h3 := Fin.isLt (cG u.1)
    rw [ha]
    intro heq
    have hv := congrArg Fin.val heq
    exact hvalid (Fin.ext (by omega))

private lemma closerEdgeCard_top_fin_two (a b : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).closerEdgeCard a b = 0 := by
  have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have hedge : ∀ e : (⊤ : SimpleGraph (Fin 2)).edgeSet, e = ⟨s((0 : Fin 2), 1), h01⟩ := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at hs
      fin_cases u <;> fin_cases v <;> simp_all [Subtype.ext_iff]
  have hempty : (⊤ : SimpleGraph (Fin 2)).closerEdgeSet a b = ∅ := by
    ext e
    rcases hedge e with rfl
    fin_cases a <;> fin_cases b <;> simp [edgeEDist_mk]
  rw [closerEdgeCard_def, hempty, Set.ncard_empty]

private lemma natCard_edgeSet_top_fin_two :
    Nat.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 := by
  have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have huniv : (Set.univ : Set (⊤ : SimpleGraph (Fin 2)).edgeSet) =
      {⟨s((0 : Fin 2), 1), h01⟩} := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at hs
      fin_cases u <;> fin_cases v <;> simp_all [Subtype.ext_iff]
  rw [← Set.ncard_univ, huniv, Set.ncard_singleton]

private lemma closerVertexCard_top_fin_two_of_ne {a b : Fin 2} (hab : a ≠ b) :
    (⊤ : SimpleGraph (Fin 2)).closerVertexCard a b = 1 := by
  have hset : {w : Fin 2 | (⊤ : SimpleGraph (Fin 2)).edist w a <
      (⊤ : SimpleGraph (Fin 2)).edist w b} = {a} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rcases eq_or_ne w a with rfl | hwa
    · simp [edist_pos_of_ne hab]
    · have hwb : w = b := by fin_cases w <;> fin_cases a <;> fin_cases b <;> simp_all
      subst hwb; simp [hwa]
  rw [closerVertexCard_def, hset, Set.ncard_singleton]

private lemma isGenEdgeDistBalanced_boxProd_g420_g18_3 :
    IsGenEdgeDistBalanced (subsetComplementGraph 4 5 □ subsetComplementGraph 18 3) 2 := by
  rw [isGenEdgeDistBalanced_def]
  have hGconn := connected_subsetComplementGraph (a := 4) (k := 5) (by decide) (by decide)
  have hHconn := connected_subsetComplementGraph (a := 18) (k := 3) (by decide) (by decide)
  have hVG : Nat.card (Fin 4 ⊕ (Fin 4 × Fin 5)) = 24 := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hVH : Nat.card (Fin 18 ⊕ (Fin 18 × Fin 3)) = 72 := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hEG : Nat.card (subsetComplementGraph 4 5).edgeSet = 60 := by
    rw [natCard_edgeSet_subsetComplementGraph]
  have hEH : Nat.card (subsetComplementGraph 18 3).edgeSet = 918 := by
    rw [natCard_edgeSet_subsetComplementGraph]
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hadj
  rcases boxProd_adj.mp hadj with ⟨hGa, rfl⟩ | ⟨hHb, rfl⟩
  · rw [closerEdgeCard_boxProd_left hHconn, closerEdgeCard_boxProd_left hHconn, hVH, hEH]
    rcases a₁ with i | ⟨j, r⟩ <;> rcases a₂ with i' | ⟨j', r'⟩
    · simp at hGa
    · rw [subsetComplementGraph_adj_inl_inr] at hGa
      exact Or.inl (by
        rw [closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide) hGa,
          closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide) hGa,
          closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide) hGa,
          closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide) hGa])
    · rw [subsetComplementGraph_adj_inr_inl] at hGa
      exact Or.inr (by
        rw [closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide) hGa.symm,
          closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide) hGa.symm,
          closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide) hGa.symm,
          closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide) hGa.symm])
    · simp at hGa
  · rw [closerEdgeCard_boxProd_right hGconn, closerEdgeCard_boxProd_right hGconn, hVG, hEG]
    rcases b₁ with i | ⟨j, r⟩ <;> rcases b₂ with i' | ⟨j', r'⟩
    · simp at hHb
    · rw [subsetComplementGraph_adj_inl_inr] at hHb
      exact Or.inl (by
        rw [closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide) hHb,
          closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide) hHb,
          closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide) hHb,
          closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide) hHb])
    · rw [subsetComplementGraph_adj_inr_inl] at hHb
      exact Or.inr (by
        rw [closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide) hHb.symm,
          closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide) hHb.symm,
          closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide) hHb.symm,
          closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide) hHb.symm])
    · simp at hHb

/-- Zero-closer-edge boundary witness for `IsNicelyGenEdgeDistBalanced`: the single-edge graph
`K₂ = (⊤ : SimpleGraph (Fin 2))` is connected, bipartite, and satisfies `IsGenEdgeDistBalanced _ t`
for every `t : ℕ` (`0 = t * 0`), while `0 < γ` excludes `IsNicelyGenEdgeDistBalanced _ t`. -/
theorem isGenEdgeDistBalanced_not_isNicelyGenEdgeDistBalanced_k2 :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (⊤ : SimpleGraph (Fin 2)).IsBipartite ∧
      (∀ t : ℕ, IsGenEdgeDistBalanced (⊤ : SimpleGraph (Fin 2)) t) ∧
      (∀ t : ℕ, ¬ IsNicelyGenEdgeDistBalanced (⊤ : SimpleGraph (Fin 2)) t) := by
  have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have hbip : (⊤ : SimpleGraph (Fin 2)).IsBipartite :=
    ⟨Coloring.mk (fun i ↦ i) fun {u v} huv ↦ by simpa using huv⟩
  refine ⟨connected_top, hbip, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [isGenEdgeDistBalanced_def]
    intro a b _
    simp [closerEdgeCard_top_fin_two]
  · obtain ⟨γ, hγ, hspec⟩ := (isNicelyGenEdgeDistBalanced_def _ t).mp ht
    rcases hspec h01 with ⟨_, h⟩ | ⟨_, h⟩ <;>
      rw [closerEdgeCard_top_fin_two] at h <;> omega

/-- Nontrivial edge-rich bipartite counterexample: `G_{4,20} □ G_{18,17,3}` is connected,
bipartite, and `IsGenEdgeDistBalanced _ 2` with strictly positive closer-edge counts on every edge,
yet is not `IsNicelyGenEdgeDistBalanced _ 2` (`8208` vs `2736`). -/
theorem isGenEdgeDistBalanced_not_isNicelyGenEdgeDistBalanced_bipartite_boxProd :
    (subsetComplementGraph 4 5 □ subsetComplementGraph 18 3).Connected ∧
      (subsetComplementGraph 4 5 □ subsetComplementGraph 18 3).IsBipartite ∧
      IsGenEdgeDistBalanced (subsetComplementGraph 4 5 □ subsetComplementGraph 18 3) 2 ∧
      ¬ IsNicelyGenEdgeDistBalanced
          (subsetComplementGraph 4 5 □ subsetComplementGraph 18 3) 2 := by
  have hGconn := connected_subsetComplementGraph (a := 4) (k := 5) (by decide) (by decide)
  have hHconn := connected_subsetComplementGraph (a := 18) (k := 3) (by decide) (by decide)
  refine ⟨hGconn.boxProd hHconn,
    isBipartite_boxProd (isBipartite_subsetComplementGraph 4 5)
      (isBipartite_subsetComplementGraph 18 3),
    isGenEdgeDistBalanced_boxProd_g420_g18_3, fun h ↦ ?_⟩
  obtain ⟨γ, _, hspec⟩ := (isNicelyGenEdgeDistBalanced_def _ 2).mp h
  have hVG : Nat.card (Fin 4 ⊕ (Fin 4 × Fin 5)) = 24 := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hVH : Nat.card (Fin 18 ⊕ (Fin 18 × Fin 3)) = 72 := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hEG : Nat.card (subsetComplementGraph 4 5).edgeSet = 60 := by
    rw [natCard_edgeSet_subsetComplementGraph]
  have hEH : Nat.card (subsetComplementGraph 18 3).edgeSet = 918 := by
    rw [natCard_edgeSet_subsetComplementGraph]
  have hadjA : (subsetComplementGraph 4 5 □ subsetComplementGraph 18 3).Adj
      (.inl (0 : Fin 4), .inl (0 : Fin 18))
      (.inr ((1 : Fin 4), (0 : Fin 5)), .inl (0 : Fin 18)) :=
    boxProd_adj.mpr (Or.inl ⟨by decide, rfl⟩)
  have hadjB : (subsetComplementGraph 4 5 □ subsetComplementGraph 18 3).Adj
      (.inl (0 : Fin 4), .inl (0 : Fin 18))
      (.inl (0 : Fin 4), .inr ((1 : Fin 18), (0 : Fin 3))) :=
    boxProd_adj.mpr (Or.inr ⟨by decide, rfl⟩)
  have hA := hspec hadjA
  have hB := hspec hadjB
  rw [closerEdgeCard_boxProd_left hHconn, closerEdgeCard_boxProd_left hHconn,
    closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide)
      (by decide : (0 : Fin 4) ≠ 1) 0,
    closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide)
      (by decide : (0 : Fin 4) ≠ 1) 0,
    closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide)
      (by decide : (0 : Fin 4) ≠ 1) 0,
    closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide)
      (by decide : (0 : Fin 4) ≠ 1) 0,
    hVH, hEH] at hA
  rw [closerEdgeCard_boxProd_right hGconn, closerEdgeCard_boxProd_right hGconn,
    closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide)
      (by decide : (0 : Fin 18) ≠ 1) 0,
    closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide)
      (by decide : (0 : Fin 18) ≠ 1) 0,
    closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide)
      (by decide : (0 : Fin 18) ≠ 1) 0,
    closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide)
      (by decide : (0 : Fin 18) ≠ 1) 0,
    hVG, hEG] at hB
  omega

/-- On any graph with an edge `a ~ b`, the `Gt-NEDB` parameter `γ` is uniquely determined for
every `t : ℕ`. -/
theorem unique_gamma_of_isNicelyGenEdgeDistBalanced {G : SimpleGraph V}
    {t γ₁ γ₂ : ℕ} {a b : V} (hadj : G.Adj a b)
    (h₁ : ∀ ⦃x y : V⦄, G.Adj x y →
      (G.closerEdgeCard x y = t * γ₁ ∧ G.closerEdgeCard y x = γ₁) ∨
        (G.closerEdgeCard y x = t * γ₁ ∧ G.closerEdgeCard x y = γ₁))
    (h₂ : ∀ ⦃x y : V⦄, G.Adj x y →
      (G.closerEdgeCard x y = t * γ₂ ∧ G.closerEdgeCard y x = γ₂) ∨
        (G.closerEdgeCard y x = t * γ₂ ∧ G.closerEdgeCard x y = γ₂)) :
    γ₁ = γ₂ := by
  have hs₁ : G.closerEdgeCard a b + G.closerEdgeCard b a = (t + 1) * γ₁ := by
    rcases h₁ hadj with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rw [ha, hb] <;> ring
  have hs₂ : G.closerEdgeCard a b + G.closerEdgeCard b a = (t + 1) * γ₂ := by
    rcases h₂ hadj with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rw [ha, hb] <;> ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos t) (hs₁.symm.trans hs₂)

/-- On any finite graph satisfying the `Gt-NEDB` condition with parameter `γ`, every edge
`a ~ b` satisfies `(t + 1) * γ ≤ Nat.card G.edgeSet` and has
`G.equidistEdgeCard a b = Nat.card G.edgeSet - (t + 1) * γ`. -/
theorem equidistEdgeCard_eq_of_isNicelyGenEdgeDistBalanced [Finite V] {G : SimpleGraph V}
    {t γ : ℕ}
    (hspec : ∀ ⦃a b : V⦄, G.Adj a b →
      (G.closerEdgeCard a b = t * γ ∧ G.closerEdgeCard b a = γ) ∨
        (G.closerEdgeCard b a = t * γ ∧ G.closerEdgeCard a b = γ))
    {a b : V} (hadj : G.Adj a b) :
    (t + 1) * γ ≤ Nat.card G.edgeSet ∧
      G.equidistEdgeCard a b = Nat.card G.edgeSet - (t + 1) * γ := by
  have hpart := G.closerEdgeCard_add_add_equidistEdgeCard a b
  have hsum : G.closerEdgeCard a b + G.closerEdgeCard b a = (t + 1) * γ := by
    rcases hspec hadj with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rw [ha, hb] <;> ring
  exact ⟨by omega, by omega⟩

/-- Every finite nicely generalized `t`-edge distance-balanced graph `G` admits a positive balance
parameter `γ` such that `G.edgeSzegedIndex = t * γ ^ 2 * Nat.card G.edgeSet`. -/
theorem exists_edgeSzegedIndex_eq_of_isNicelyGenEdgeDistBalanced [Finite V]
    {G : SimpleGraph V} {t : ℕ} (h : IsNicelyGenEdgeDistBalanced G t) :
    ∃ γ : ℕ, 0 < γ ∧
      (∀ ⦃a b : V⦄, G.Adj a b →
        (G.closerEdgeCard a b = t * γ ∧ G.closerEdgeCard b a = γ) ∨
          (G.closerEdgeCard b a = t * γ ∧ G.closerEdgeCard a b = γ)) ∧
      G.edgeSzegedIndex = t * γ ^ 2 * Nat.card G.edgeSet := by
  obtain ⟨γ, hγ, hspec⟩ := (isNicelyGenEdgeDistBalanced_def G t).mp h
  refine ⟨γ, hγ, hspec, ?_⟩
  cases nonempty_fintype G.edgeSet
  rw [G.edgeSzegedIndex_eq_sum]
  have hterm : ∀ e : G.edgeSet,
      e.1.lift ⟨fun a b ↦ G.closerEdgeCard a b * G.closerEdgeCard b a,
        fun _ _ ↦ mul_comm _ _⟩ = t * γ ^ 2 := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at hs
      change G.closerEdgeCard a b * G.closerEdgeCard b a = t * γ ^ 2
      rcases hspec hs with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rw [ha, hb] <;> ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  ring

/-- Counterexample to the contradictory `- 1` equidistant-edge formula: on `K_{2,3}` (connected,
`IsNicelyGenEdgeDistBalanced _ 2` with unique parameter `γ = 1` and `6` edges), every edge
`a ~ b` has `equidistEdgeCard a b = 3 ≠ 6 - (2 + 1) * 1 - 1`. -/
theorem not_equidistEdgeCard_eq_sub_one_k23 :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Connected ∧
      IsNicelyGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 ∧
      ∀ ⦃a b : Fin 2 ⊕ Fin 3⦄, (completeBipartiteGraph (Fin 2) (Fin 3)).Adj a b →
        (completeBipartiteGraph (Fin 2) (Fin 3)).equidistEdgeCard a b = 3 ∧
        (completeBipartiteGraph (Fin 2) (Fin 3)).equidistEdgeCard a b ≠
          Nat.card (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet - (2 + 1) * 1 - 1 := by
  refine ⟨connected_completeBipartite_of_nontrivial (Or.inl inferInstance),
    isNicelyGenEdgeDistBalanced_completeBipartite_fin_two_three, fun a b hadj ↦ ?_⟩
  have hpart := (completeBipartiteGraph (Fin 2) (Fin 3)).closerEdgeCard_add_add_equidistEdgeCard a b
  have hcard : Nat.card (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet = 6 := by
    have he := encard_edgeSet_completeBipartiteGraph (W₁ := Fin 2) (W₂ := Fin 3)
    have hfin : (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet.Finite := Set.toFinite _
    rw [ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard, ← Nat.cast_mul,
      ← hfin.cast_ncard_eq, Nat.cast_inj, ← Nat.card_coe_set_eq] at he
    simpa [Nat.card_eq_fintype_card] using he
  have hsum : (completeBipartiteGraph (Fin 2) (Fin 3)).closerEdgeCard a b +
      (completeBipartiteGraph (Fin 2) (Fin 3)).closerEdgeCard b a = 3 := by
    rcases a with i | j <;> rcases b with i' | j'
    · simp at hadj
    · rw [closerEdgeCard_completeBipartiteGraph_inl_inr,
        closerEdgeCard_completeBipartiteGraph_inr_inl, Nat.card_fin, Nat.card_fin]
    · rw [closerEdgeCard_completeBipartiteGraph_inr_inl,
        closerEdgeCard_completeBipartiteGraph_inl_inr, Nat.card_fin, Nat.card_fin]
    · simp at hadj
  rw [hcard] at hpart ⊢
  exact ⟨by omega, by omega⟩

end NicelyIntroAndLemma41

/-! ### 2. Diameter Bound (Lemma 4.2) -/

section Lemma42

variable {V : Type*}

private lemma dist_getVert_add_le' {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (p : G.Walk u v) (i d : ℕ) (h : i + d ≤ p.length) :
    G.dist (p.getVert i) (p.getVert (i + d)) ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc G.dist (p.getVert i) (p.getVert (i + (d + 1)))
        ≤ G.dist (p.getVert i) (p.getVert (i + d)) +
            G.dist (p.getVert (i + d)) (p.getVert (i + d + 1)) := hconn.dist_triangle
      _ ≤ d + 1 := add_le_add (ih (by omega))
          (by rw [dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))])

private lemma dist_getVert_eq_sub' {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ p.length) : G.dist (p.getVert i) (p.getVert j) = j - i := by
  have h1 := dist_getVert_add_le' hconn p 0 i (by omega)
  have h2 := dist_getVert_add_le' hconn p i (j - i) (by omega)
  have h3 := dist_getVert_add_le' hconn p j (p.length - j) (by omega)
  simp only [p.getVert_zero, zero_add, Nat.add_sub_cancel' hij,
    Nat.add_sub_cancel' hj, p.getVert_length] at h1 h2 h3
  have htri1 : G.dist u v ≤ G.dist u (p.getVert j) + G.dist (p.getVert j) v :=
    hconn.dist_triangle
  have htri2 : G.dist u (p.getVert j) ≤
      G.dist u (p.getVert i) + G.dist (p.getVert i) (p.getVert j) :=
    hconn.dist_triangle
  omega

/-- Diameter bound for finite connected `Gt-NEDB` graphs: when `1 ≤ t` and every edge has
closer-edge counts `(t * γ, γ)` up to orientation, `G.diam - 1 ≤ t * γ`. -/
theorem diam_sub_one_le_of_isNicelyGenEdgeDistBalanced [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {t γ : ℕ} (ht : 1 ≤ t)
    (hspec : ∀ ⦃a b : V⦄, G.Adj a b →
      (G.closerEdgeCard a b = t * γ ∧ G.closerEdgeCard b a = γ) ∨
        (G.closerEdgeCard b a = t * γ ∧ G.closerEdgeCard a b = γ)) :
    G.diam - 1 ≤ t * γ := by
  by_cases hdiam : G.diam ≤ 1
  · omega
  · have : Nonempty V := hconn.nonempty
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    have hlen : p.length = G.diam := hp.trans huv
    let ek : Fin (G.diam - 1) → G.edgeSet := fun k ↦
      ⟨s(p.getVert (k.1 + 1), p.getVert (k.1 + 2)), p.adj_getVert_succ (by omega)⟩
    have hdu : ∀ k : Fin (G.diam - 1), G.edgeDist u (ek k).1 = k.1 + 1 := fun k ↦ by
      have d1 := dist_getVert_eq_sub' hconn p hp (i := 0) (j := k.1 + 1) (Nat.zero_le _) (by omega)
      have d2 := dist_getVert_eq_sub' hconn p hp (i := 0) (j := k.1 + 2) (Nat.zero_le _) (by omega)
      rw [p.getVert_zero] at d1 d2
      change G.edgeDist u s(p.getVert (k.1 + 1), p.getVert (k.1 + 2)) = k.1 + 1
      rw [edgeDist_mk, d1, d2]; exact min_eq_left (Nat.le_succ _)
    have hda1 : ∀ k : Fin (G.diam - 1), G.edgeDist (p.getVert 1) (ek k).1 = k.1 := fun k ↦ by
      have d1 := dist_getVert_eq_sub' hconn p hp (i := 1) (j := k.1 + 1) (by omega) (by omega)
      have d2 := dist_getVert_eq_sub' hconn p hp (i := 1) (j := k.1 + 2) (by omega) (by omega)
      change G.edgeDist (p.getVert 1) s(p.getVert (k.1 + 1), p.getVert (k.1 + 2)) = k.1
      rw [edgeDist_mk, d1, d2]; exact min_eq_left (by omega)
    have hinj : Function.Injective ek := fun k₁ k₂ hk ↦ Fin.ext (by
      have h1 : G.edgeDist u (ek k₁).1 = G.edgeDist u (ek k₂).1 :=
        congrArg (fun e : G.edgeSet ↦ G.edgeDist u e.1) hk
      rw [hdu, hdu] at h1; omega)
    have hsub : Set.range ek ⊆ G.closerEdgeSet (p.getVert 1) u := by
      rintro _ ⟨k, rfl⟩; rw [hconn.mem_closerEdgeSet_iff_dist, hda1 k, hdu k]; omega
    have hle_card : G.diam - 1 ≤ G.closerEdgeCard (p.getVert 1) u := by
      rw [closerEdgeCard_def]
      calc G.diam - 1 = (Set.univ : Set (Fin (G.diam - 1))).ncard := by simp
        _ = (Set.range ek).ncard := by rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj]
        _ ≤ (G.closerEdgeSet (p.getVert 1) u).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hadj01 : G.Adj (p.getVert 1) u := by
      have h0 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      rw [p.getVert_zero] at h0; exact h0.symm
    have hle_t : G.closerEdgeCard (p.getVert 1) u ≤ t * γ := by
      rcases hspec hadj01 with ⟨ha, _⟩ | ⟨_, ha⟩
      · omega
      · calc G.closerEdgeCard (p.getVert 1) u = γ := ha
          _ = 1 * γ := (one_mul γ).symm
          _ ≤ t * γ := Nat.mul_le_mul_right γ ht
    exact hle_card.trans hle_t

/-- Sharpness of `1 ≤ t` in the `Gt-NEDB` diameter bound: `K_{1, 3}` is connected, has
`diam = 2`, and is nicely generalized `0`-edge distance-balanced with `γ = 2`, yet
`diam - 1 = 1 > 0 * 2`. -/
theorem not_diam_sub_one_le_at_t_zero_k13 :
    (completeBipartiteGraph (Fin 1) (Fin 3)).Connected ∧
      (completeBipartiteGraph (Fin 1) (Fin 3)).diam = 2 ∧
      IsNicelyGenEdgeDistBalanced (completeBipartiteGraph (Fin 1) (Fin 3)) 0 ∧
      ¬ ((completeBipartiteGraph (Fin 1) (Fin 3)).diam - 1 ≤ 0 * 2) := by
  refine ⟨connected_completeBipartite_of_nontrivial (Or.inr inferInstance),
    diam_completeBipartiteGraph_eq_two (Or.inr inferInstance), ?_, ?_⟩
  · rw [isNicelyGenEdgeDistBalanced_def]
    refine ⟨2, by decide, fun u v huv ↦ ?_⟩
    rcases u with i | j <;> rcases v with i' | j'
    · simp at huv
    · exact Or.inr ⟨by rw [closerEdgeCard_completeBipartiteGraph_inr_inl, Nat.card_fin],
        by rw [closerEdgeCard_completeBipartiteGraph_inl_inr, Nat.card_fin]⟩
    · exact Or.inl ⟨by rw [closerEdgeCard_completeBipartiteGraph_inr_inl, Nat.card_fin],
        by rw [closerEdgeCard_completeBipartiteGraph_inl_inr, Nat.card_fin]⟩
    · simp at huv
  · rw [diam_completeBipartiteGraph_eq_two (Or.inr inferInstance)]
    decide

private lemma edist_sc45_inl_inr_le_three (i : Fin 4) (p : Fin 4 × Fin 5) :
    (subsetComplementGraph 4 5).edist (.inl i) (.inr p) ≤ 3 := by
  by_cases hij : i = p.1
  · let j' : Fin 4 := if i = 0 then 1 else 0
    let i' : Fin 4 := if i ≠ 2 ∧ j' ≠ 2 then 2 else 3
    have hj' : j' ≠ i := by fin_cases i <;> decide
    have hi'1 : i' ≠ i := by fin_cases i <;> decide
    have hi'2 : i' ≠ j' := by fin_cases i <;> decide
    let hw : (subsetComplementGraph 4 5).Walk (.inl i) (.inr p) :=
      Walk.cons (by simp [hj'.symm] :
          (subsetComplementGraph 4 5).Adj (.inl i) (.inr (j', 0)))
        (Walk.cons (by simp [hi'2.symm] :
            (subsetComplementGraph 4 5).Adj (.inr (j', 0)) (.inl i'))
          (Walk.cons (by simp [hij ▸ hi'1] :
              (subsetComplementGraph 4 5).Adj (.inl i') (.inr p)) .nil))
    exact (edist_le hw).trans (by simp [hw])
  · exact (edist_eq_one_iff_adj.mpr (by simp [hij])).le.trans (by simp)

/-- Non-vacuity witness for the `Gt-NEDB` diameter bound: `G_{4,20} = subsetComplementGraph 4 5`
is connected, has diameter `3`, and is `G2-NEDB` with `γ = 12`, satisfying `3 - 1 ≤ 2 * 12`. -/
theorem diam_subsetComplementGraph_four_five_eq :
    (subsetComplementGraph 4 5).Connected ∧
      (subsetComplementGraph 4 5).diam = 3 ∧
      IsNicelyGenEdgeDistBalanced (subsetComplementGraph 4 5) 2 ∧
      (subsetComplementGraph 4 5).diam - 1 ≤ 2 * 12 := by
  have hconn := connected_subsetComplementGraph (a := 4) (k := 5) (by decide) (by decide)
  have h2 : (subsetComplementGraph 4 5).ediam ≤ 3 := ediam_le_of_edist_le fun u v ↦ by
    rcases u with i | p <;> rcases v with j | q
    · by_cases hij : i = j
      · subst hij; simp
      · let m : Fin 4 := if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2
        have hm1 : m ≠ i := by fin_cases i <;> fin_cases j <;> decide
        have hm2 : m ≠ j := by fin_cases i <;> fin_cases j <;> decide
        let hw : (subsetComplementGraph 4 5).Walk (.inl i) (.inl j) :=
          Walk.cons
            (by simp [hm1.symm] : (subsetComplementGraph 4 5).Adj (.inl i) (.inr (m, 0)))
            (Walk.cons
              (by simp [hm2] : (subsetComplementGraph 4 5).Adj (.inr (m, 0)) (.inl j)) .nil)
        exact (edist_le hw).trans (by norm_num [hw])
    · exact edist_sc45_inl_inr_le_three i q
    · rw [edist_comm]; exact edist_sc45_inl_inr_le_three j p
    · by_cases hpq : p = q
      · subst hpq; simp
      · let m : Fin 4 := if p.1 ≠ 0 ∧ q.1 ≠ 0 then 0 else if p.1 ≠ 1 ∧ q.1 ≠ 1 then 1 else 2
        have hm1 : m ≠ p.1 := by
          rcases p with ⟨p1, _⟩; rcases q with ⟨q1, _⟩
          fin_cases p1 <;> fin_cases q1 <;> simp [m]
        have hm2 : m ≠ q.1 := by
          rcases p with ⟨p1, _⟩; rcases q with ⟨q1, _⟩
          fin_cases p1 <;> fin_cases q1 <;> simp [m]
        let hw : (subsetComplementGraph 4 5).Walk (.inr p) (.inr q) :=
          Walk.cons
            (by simp [hm1.symm] : (subsetComplementGraph 4 5).Adj (.inr p) (.inl m))
            (Walk.cons
              (by simp [hm2] : (subsetComplementGraph 4 5).Adj (.inl m) (.inr q)) .nil)
        exact (edist_le hw).trans (by norm_num [hw])
  have hgt2 : (2 : ℕ∞) < (subsetComplementGraph 4 5).edist (.inl 0) (.inr (0, 0)) := by
    rw [two_lt_edist_iff]
    refine ⟨by simp, by simp, ?_⟩
    ext (x | r) <;> simp [mem_commonNeighbors]
  have hdist3 : (subsetComplementGraph 4 5).dist (.inl 0) (.inr (0, 0)) = 3 := by
    have hed3 : (subsetComplementGraph 4 5).edist (.inl 0) (.inr (0, 0)) = 3 :=
      le_antisymm (edist_sc45_inl_inr_le_three 0 (0, 0))
        (by rw [show (3 : ℕ∞) = 2 + 1 from rfl]; exact Order.add_one_le_of_lt hgt2)
    rw [← Nat.cast_inj (R := ℕ∞), (hconn _ _).coe_dist_eq_edist, hed3]
    rfl
  have hdiam : (subsetComplementGraph 4 5).diam = 3 := by
    refine le_antisymm (ENat.toNat_le_of_le_natCast h2) ?_
    rw [← hdist3]
    exact dist_le_diam (connected_iff_ediam_ne_top.mp hconn)
  exact ⟨hconn, hdiam, isNicelyGenEdgeDistBalanced_subsetComplementGraph_four_five, by omega⟩

end Lemma42

/-! ### 3. Cartesian Products of `Gt-NEDB` Graphs (Lemma 4.3) -/

section Lemma43

variable {V W : Type*}

/-- Exact characterization of `IsNicelyGenEdgeDistBalanced _ t` on a Cartesian product `G □ H` of
finite connected graphs. -/
theorem isNicelyGenEdgeDistBalanced_boxProd_iff [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (t : ℕ) :
    IsNicelyGenEdgeDistBalanced (G □ H) t ↔
      ∃ γ : ℕ, 0 < γ ∧
        (∀ ⦃a₁ a₂ : V⦄, G.Adj a₁ a₂ →
          (G.closerEdgeCard a₁ a₂ * Nat.card W + G.closerVertexCard a₁ a₂ * Nat.card H.edgeSet =
              t * γ ∧
            G.closerEdgeCard a₂ a₁ * Nat.card W +
              G.closerVertexCard a₂ a₁ * Nat.card H.edgeSet = γ) ∨
          (G.closerEdgeCard a₂ a₁ * Nat.card W + G.closerVertexCard a₂ a₁ * Nat.card H.edgeSet =
              t * γ ∧
            G.closerEdgeCard a₁ a₂ * Nat.card W +
              G.closerVertexCard a₁ a₂ * Nat.card H.edgeSet = γ)) ∧
        (∀ ⦃b₁ b₂ : W⦄, H.Adj b₁ b₂ →
          (H.closerEdgeCard b₁ b₂ * Nat.card V + H.closerVertexCard b₁ b₂ * Nat.card G.edgeSet =
              t * γ ∧
            H.closerEdgeCard b₂ b₁ * Nat.card V +
              H.closerVertexCard b₂ b₁ * Nat.card G.edgeSet = γ) ∨
          (H.closerEdgeCard b₂ b₁ * Nat.card V + H.closerVertexCard b₂ b₁ * Nat.card G.edgeSet =
              t * γ ∧
            H.closerEdgeCard b₁ b₂ * Nat.card V +
              H.closerVertexCard b₁ b₂ * Nat.card G.edgeSet = γ)) := by
  rw [isNicelyGenEdgeDistBalanced_def]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨b₀⟩ := hH.nonempty
    obtain ⟨a₀⟩ := hG.nonempty
    refine ⟨fun a₁ a₂ ha ↦ ?_, fun b₁ b₂ hb ↦ ?_⟩
    · have hprod := h (boxProd_adj.mpr (Or.inl ⟨ha, rfl⟩) : (G □ H).Adj (a₁, b₀) (a₂, b₀))
      rwa [closerEdgeCard_boxProd_left hH, closerEdgeCard_boxProd_left hH] at hprod
    · have hprod := h (boxProd_adj.mpr (Or.inr ⟨hb, rfl⟩) : (G □ H).Adj (a₀, b₁) (a₀, b₂))
      rwa [closerEdgeCard_boxProd_right hG, closerEdgeCard_boxProd_right hG] at hprod
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hadj
    rcases boxProd_adj.mp hadj with ⟨hGa, rfl⟩ | ⟨hHb, rfl⟩
    · rw [closerEdgeCard_boxProd_left hH, closerEdgeCard_boxProd_left hH]
      exact h1 hGa
    · rw [closerEdgeCard_boxProd_right hG, closerEdgeCard_boxProd_right hG]
      exact h2 hHb

/-- Sufficiency criterion for `Gt-NEDB` Cartesian products: if `G` and `H` are finite, connected,
nicely co-oriented generalized `t`-balanced with parameters `(γ'G, γG)` and `(γ'H, γH)`
satisfying `0 < γ'G` and the scalar balance equation
`|W| * γ'G + |E(H)| * γG = |V| * γ'H + |E(G)| * γH`, then `G □ H` is nicely generalized `t`-edge
distance-balanced. -/
theorem isNicelyGenEdgeDistBalanced_boxProd_of_cooriented_nicely [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    {t γ'G γG γ'H γH : ℕ} (hγ'G : 0 < γ'G)
    (hGc : ∀ ⦃a₁ a₂ : V⦄, G.Adj a₁ a₂ →
      (G.closerEdgeCard a₁ a₂ = t * γ'G ∧ G.closerEdgeCard a₂ a₁ = γ'G ∧
        G.closerVertexCard a₁ a₂ = t * γG ∧ G.closerVertexCard a₂ a₁ = γG) ∨
      (G.closerEdgeCard a₂ a₁ = t * γ'G ∧ G.closerEdgeCard a₁ a₂ = γ'G ∧
        G.closerVertexCard a₂ a₁ = t * γG ∧ G.closerVertexCard a₁ a₂ = γG))
    (hHc : ∀ ⦃b₁ b₂ : W⦄, H.Adj b₁ b₂ →
      (H.closerEdgeCard b₁ b₂ = t * γ'H ∧ H.closerEdgeCard b₂ b₁ = γ'H ∧
        H.closerVertexCard b₁ b₂ = t * γH ∧ H.closerVertexCard b₂ b₁ = γH) ∨
      (H.closerEdgeCard b₂ b₁ = t * γ'H ∧ H.closerEdgeCard b₁ b₂ = γ'H ∧
        H.closerVertexCard b₂ b₁ = t * γH ∧ H.closerVertexCard b₁ b₂ = γH))
    (hbal : Nat.card W * γ'G + Nat.card H.edgeSet * γG =
      Nat.card V * γ'H + Nat.card G.edgeSet * γH) :
    IsNicelyGenEdgeDistBalanced (G □ H) t := by
  rw [isNicelyGenEdgeDistBalanced_boxProd_iff hG hH t]
  have : Nonempty W := hH.nonempty
  have hWpos : 0 < Nat.card W := Nat.card_pos
  refine ⟨Nat.card W * γ'G + Nat.card H.edgeSet * γG,
    Nat.add_pos_left (Nat.mul_pos hWpos hγ'G) _, fun a₁ a₂ ha ↦ ?_, fun b₁ b₂ hb ↦ ?_⟩
  · rcases hGc ha with ⟨he1, he2, hv1, hv2⟩ | ⟨he1, he2, hv1, hv2⟩
    · exact Or.inl ⟨by rw [he1, hv1]; ring, by rw [he2, hv2]; ring⟩
    · exact Or.inr ⟨by rw [he1, hv1]; ring, by rw [he2, hv2]; ring⟩
  · rcases hHc hb with ⟨he1, he2, hv1, hv2⟩ | ⟨he1, he2, hv1, hv2⟩
    · exact Or.inl ⟨by rw [he1, hv1, hbal]; ring, by rw [he2, hv2, hbal]; ring⟩
    · exact Or.inr ⟨by rw [he1, hv1, hbal]; ring, by rw [he2, hv2, hbal]; ring⟩

/-- Repaired `t = 1` specialization for `NEDB` Cartesian products (where co-orientation holds
automatically). -/
theorem isNicelyEdgeDistBalanced_boxProd_of_nicely [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    {γ'G γG γ'H γH : ℕ} (hγ'G : 0 < γ'G)
    (hGc : ∀ ⦃a₁ a₂ : V⦄, G.Adj a₁ a₂ →
      G.closerEdgeCard a₁ a₂ = γ'G ∧ G.closerVertexCard a₁ a₂ = γG)
    (hHc : ∀ ⦃b₁ b₂ : W⦄, H.Adj b₁ b₂ →
      H.closerEdgeCard b₁ b₂ = γ'H ∧ H.closerVertexCard b₁ b₂ = γH)
    (hbal : Nat.card W * γ'G + Nat.card H.edgeSet * γG =
      Nat.card V * γ'H + Nat.card G.edgeSet * γH) :
    (G □ H).IsNicelyEdgeDistBalanced := by
  rw [← isNicelyGenEdgeDistBalanced_one_iff]
  refine isNicelyGenEdgeDistBalanced_boxProd_of_cooriented_nicely hG hH hγ'G ?_ ?_ hbal
  · intro a₁ a₂ ha
    obtain ⟨he1, hv1⟩ := hGc ha
    obtain ⟨he2, hv2⟩ := hGc ha.symm
    exact Or.inl ⟨by simpa using he1, he2, by simpa using hv1, hv2⟩
  · intro b₁ b₂ hb
    obtain ⟨he1, hv1⟩ := hHc hb
    obtain ⟨he2, hv2⟩ := hHc hb.symm
    exact Or.inl ⟨by simpa using he1, he2, by simpa using hv1, hv2⟩

/-- Non-vacuity witness for `Gt-NEDB` Cartesian products: `G_{4,20} □ G_{4,20}` is finite,
connected, and nicely generalized `2`-edge distance-balanced (`γ = 768`). -/
theorem isNicelyGenEdgeDistBalanced_boxProd_g420_g420 :
    IsNicelyGenEdgeDistBalanced (subsetComplementGraph 4 5 □ subsetComplementGraph 4 5) 2 := by
  have hconn := connected_subsetComplementGraph (a := 4) (k := 5) (by decide) (by decide)
  have hco : ∀ ⦃u v : Fin 4 ⊕ (Fin 4 × Fin 5)⦄, (subsetComplementGraph 4 5).Adj u v →
      ((subsetComplementGraph 4 5).closerEdgeCard u v = 2 * 12 ∧
        (subsetComplementGraph 4 5).closerEdgeCard v u = 12 ∧
        (subsetComplementGraph 4 5).closerVertexCard u v = 2 * 8 ∧
        (subsetComplementGraph 4 5).closerVertexCard v u = 8) ∨
      ((subsetComplementGraph 4 5).closerEdgeCard v u = 2 * 12 ∧
        (subsetComplementGraph 4 5).closerEdgeCard u v = 12 ∧
        (subsetComplementGraph 4 5).closerVertexCard v u = 2 * 8 ∧
        (subsetComplementGraph 4 5).closerVertexCard u v = 8) := by
    rintro (i | ⟨j, r⟩) (i' | ⟨j', r'⟩) hadj
    · simp at hadj
    · rw [subsetComplementGraph_adj_inl_inr] at hadj
      exact Or.inl ⟨by
          rw [closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide) hadj],
        by rw [closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide) hadj],
        by rw [closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide) hadj],
        by rw [closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide) hadj]⟩
    · rw [subsetComplementGraph_adj_inr_inl] at hadj
      exact Or.inr ⟨by
          rw [closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide) hadj.symm],
        by rw [closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide) hadj.symm],
        by rw [closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide) hadj.symm],
        by rw [closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide) hadj.symm]⟩
    · simp at hadj
  exact isNicelyGenEdgeDistBalanced_boxProd_of_cooriented_nicely hconn hconn
    (by decide) hco hco rfl

/-- Counterexample to backward `Gt-NEDB` propagation without `Gt-NDB`: `K_{2,3}` is connected,
bipartite, edge-nonempty, and `IsNicelyGenEdgeDistBalanced _ 2` (`γ' = 1`), and taking both
factors equal to `K_{2,3}` makes the scalar balance equation hold for every `γ`, yet
`K_{2,3} □ K_{2,3}` is not `IsNicelyGenEdgeDistBalanced _ 2` (`closerEdgeCard` on edges is
`(28, 17)`). -/
theorem not_isNicelyGenEdgeDistBalanced_boxProd_k23_k23 :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Connected ∧
      IsNicelyGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 ∧
      ¬ IsNicelyGenEdgeDistBalanced
          (completeBipartiteGraph (Fin 2) (Fin 3) □ completeBipartiteGraph (Fin 2) (Fin 3)) 2 := by
  have hconn : (completeBipartiteGraph (Fin 2) (Fin 3)).Connected :=
    connected_completeBipartite_of_nontrivial (Or.inl inferInstance)
  refine ⟨hconn, isNicelyGenEdgeDistBalanced_completeBipartite_fin_two_three, fun h ↦ ?_⟩
  rw [isNicelyGenEdgeDistBalanced_boxProd_iff hconn hconn 2] at h
  obtain ⟨γ, _, h1, _⟩ := h
  have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl 0) (.inr 0) := by simp
  have hV : Nat.card (Fin 2 ⊕ Fin 3) = 5 := by
    rw [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hE : Nat.card (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet = 6 := by
    have he := encard_edgeSet_completeBipartiteGraph (W₁ := Fin 2) (W₂ := Fin 3)
    have hfin : (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet.Finite := Set.toFinite _
    rw [ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard, ← Nat.cast_mul,
      ← hfin.cast_ncard_eq, Nat.cast_inj, ← Nat.card_coe_set_eq] at he
    simpa [Nat.card_eq_fintype_card] using he
  have hpair := h1 hadj
  rw [closerEdgeCard_completeBipartiteGraph_inl_inr, closerEdgeCard_completeBipartiteGraph_inr_inl,
    closerVertexCard_completeBipartiteGraph_inl_inr,
    closerVertexCard_completeBipartiteGraph_inr_inl, Nat.card_fin, Nat.card_fin, hV, hE] at hpair
  omega

/-- Edgeless single-vertex factor boundary witness for `isNicelyGenEdgeDistBalanced_boxProd_iff`:
`K₁` and `K_{2,3}` are connected and `K₁ □ K_{2,3}` (`≃g K_{2,3}`) satisfies
`IsNicelyGenEdgeDistBalanced _ 2`, while `K_{2,3}` is not `IsNicelyGenDistBalanced _ 2`. -/
theorem isNicelyGenEdgeDistBalanced_boxProd_k1_k23_not_ndb :
    (⊤ : SimpleGraph Unit).Connected ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).Connected ∧
      IsNicelyGenEdgeDistBalanced
        ((⊤ : SimpleGraph Unit) □ completeBipartiteGraph (Fin 2) (Fin 3)) 2 ∧
      ¬ IsNicelyGenDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 := by
  let φ : ((⊤ : SimpleGraph Unit) □ completeBipartiteGraph (Fin 2) (Fin 3)) ≃g
      completeBipartiteGraph (Fin 2) (Fin 3) :=
    { toFun := Prod.snd
      invFun := ((), ·)
      left_inv := fun ⟨(), _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro ⟨(), b₁⟩ ⟨(), b₂⟩
        simp [boxProd_adj] }
  refine ⟨connected_top, connected_completeBipartite_of_nontrivial (Or.inl inferInstance),
    ?_, fun hndb ↦
    not_isGenDistBalanced_completeBipartite_fin_two_three_two hndb.isGenDistBalanced⟩
  rw [← isNicelyGenEdgeDistBalanced_iff_of_iso φ 2]
  exact isNicelyGenEdgeDistBalanced_completeBipartite_fin_two_three

/-- Classical `t = 1` boundary witness for `isNicelyGenEdgeDistBalanced_boxProd_iff`: `K₂` is
connected with `1` edge (`closerEdgeCard = 0`, so `¬ K₂.IsNicelyEdgeDistBalanced`), yet
`K₂ □ K₂` (`≃g C₄`) satisfies `IsNicelyEdgeDistBalanced` with `γ = 1`. -/
theorem isNicelyEdgeDistBalanced_boxProd_k2_k2_not_factors :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      Nat.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 ∧
      ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).IsNicelyEdgeDistBalanced ∧
      ¬ (⊤ : SimpleGraph (Fin 2)).IsNicelyEdgeDistBalanced := by
  refine ⟨connected_top, natCard_edgeSet_top_fin_two, ?_, fun h ↦
    isGenEdgeDistBalanced_not_isNicelyGenEdgeDistBalanced_k2.2.2.2 1
      ((isNicelyGenEdgeDistBalanced_one_iff _).mpr h)⟩
  rw [← isNicelyGenEdgeDistBalanced_one_iff,
    isNicelyGenEdgeDistBalanced_boxProd_iff connected_top connected_top 1]
  refine ⟨1, by decide, fun a₁ a₂ ha ↦ ?_, fun b₁ b₂ hb ↦ ?_⟩
  · have hne : a₁ ≠ a₂ := ha.ne
    exact Or.inl ⟨by rw [closerEdgeCard_top_fin_two,
        closerVertexCard_top_fin_two_of_ne hne, natCard_edgeSet_top_fin_two,
        Nat.card_eq_fintype_card, Fintype.card_fin],
      by rw [closerEdgeCard_top_fin_two, closerVertexCard_top_fin_two_of_ne hne.symm,
        natCard_edgeSet_top_fin_two, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
  · have hne : b₁ ≠ b₂ := hb.ne
    exact Or.inl ⟨by rw [closerEdgeCard_top_fin_two,
        closerVertexCard_top_fin_two_of_ne hne, natCard_edgeSet_top_fin_two,
        Nat.card_eq_fintype_card, Fintype.card_fin],
      by rw [closerEdgeCard_top_fin_two, closerVertexCard_top_fin_two_of_ne hne.symm,
        natCard_edgeSet_top_fin_two, Nat.card_eq_fintype_card, Fintype.card_fin]⟩

end Lemma43

end Papers.arxiv_2312_14863
