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
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Explicit Finite and Cartesian-Product Flip Graph Witnesses

Constructs:
1. The explicit `16`-vertex `(3, 4)`-flip graph (`fig1Graph`) and the explicit `12`-vertex
   `(2, 3)`-weak-flip graph (`fig4Graph`) from Caro, Lauri, Mifsud, Yuster, and Zarb,
   *Flip colouring of graphs* (`arXiv:2312.08777v1`).
2. The coloured Cartesian product `K_{r+x, r+x} □ K_{b+1-x}` (`twoColorProductGraph`,
   `twoColorProductColoring`) decomposing `K_{r+x, r+x}` into a blue `x`-factor and a red
   `r`-factor and colouring `K_{b+1-x}` blue.

## Main declarations

- **Explicit `16`-vertex `(3, 4)`-flip graph (`fig:flip_4_3_smallest`)**:
  - `Papers.arxiv_2312_08777.fig1Graph`, `Papers.arxiv_2312_08777.fig1Coloring`,
  - `Papers.arxiv_2312_08777.isSeqFlipColoring_fig1`,
  - `Papers.arxiv_2312_08777.isSeqFlipGraph_fig1`,
  - `Papers.arxiv_2312_08777.minFlipOrder_three_four_le_sixteen` ($h(3, 4) \le 16$).
- **Explicit `12`-vertex `(2, 3)`-weak-flip graph (`fig:3_2_weak_flip`)**:
  - `Papers.arxiv_2312_08777.fig4Graph`, `Papers.arxiv_2312_08777.fig4Coloring`,
  - `Papers.arxiv_2312_08777.isWeakFlipColoring_fig4`,
  - `Papers.arxiv_2312_08777.isWeakFlipGraph_fig4`.
- **Coloured Cartesian product `K_{r+x, r+x} □ K_{b+1-x}` (`upperbound_hrb`, `sec` 3.2)**:
  - `Papers.arxiv_2312_08777.bipartiteFactorGraph`,
  - `Papers.arxiv_2312_08777.bipartiteFactorColoring`,
  - `Papers.arxiv_2312_08777.twoColorProductGraph`,
  - `Papers.arxiv_2312_08777.twoColorProductColoring`,
  - `Papers.arxiv_2312_08777.isSeqFlipColoring_twoColorProduct`,
  - `Papers.arxiv_2312_08777.isSeqFlipGraph_twoColorProduct`,
  - `Papers.arxiv_2312_08777.isWeakFlipGraph_two_three_product`.

## Source correspondence

Corresponds to `arXiv:2312.08777v1`:
- Section 1 & Section 3.1 (`figures/flip_4_3_smallest.tikz`, `sections/section3.tex`, line 77):
  `fig1Graph`, `fig1Coloring`, `isSeqFlipColoring_fig1`, `isSeqFlipGraph_fig1`,
  `minFlipOrder_three_four_le_sixteen`.
- Section 3.1 (`sections/section3.tex`, lines 80–89):
  `bipartiteFactorGraph`, `bipartiteFactorColoring`, `twoColorProductGraph`,
  `twoColorProductColoring`, `isSeqFlipColoring_twoColorProduct`,
  `isSeqFlipGraph_twoColorProduct`.
- Section 3.2 (`figures/weak_flip_3_2_smallest.tikz`, `sections/section3.tex`, lines 136–144):
  `fig4Graph`, `fig4Coloring`, `isWeakFlipColoring_fig4`, `isWeakFlipGraph_fig4`,
  `isWeakFlipGraph_two_three_product`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_08777

open SimpleGraph Finset

private lemma colorOpenNeighEdges_eq_card {V K : Type*} [Fintype V]
    {G : SimpleGraph V} (C : G.EdgeLabeling K) (j : K) (v : V)
    [instF : Fintype ((C.labelGraph j).edgeSet)]
    [instD : DecidablePred fun e : Sym2 V ↦ ∀ w ∈ e, G.Adj v w] :
    colorOpenNeighEdges C j v =
      @Finset.card _ (@Finset.filter _ (fun e ↦ ∀ w ∈ e, G.Adj v w) instD
        (@SimpleGraph.edgeFinset _ (C.labelGraph j) instF)) := by
  exact colorOpenNeighEdges_eq_card_filter C j v

section ComputableGraphHelpers

private def edgeColorFromList (n : ℕ) (edges : List (ℕ × ℕ × Fin 2)) (u v : Fin n) :
    Option (Fin 2) :=
  if u = v then none
  else
    match edges.find? fun e ↦
      (e.1 = u.val ∧ e.2.1 = v.val) ∨ (e.1 = v.val ∧ e.2.1 = u.val) with
    | some e => some e.2.2
    | none => none

private lemma edgeColorFromList_symm (n : ℕ) (edges : List (ℕ × ℕ × Fin 2)) (u v : Fin n) :
    edgeColorFromList n edges u v = edgeColorFromList n edges v u := by
  simp only [edgeColorFromList, eq_comm, or_comm]

private lemma edgeColorFromList_self (n : ℕ) (edges : List (ℕ × ℕ × Fin 2)) (u : Fin n) :
    edgeColorFromList n edges u u = none := by
  simp [edgeColorFromList]

private def graphFromEdges (n : ℕ) (edges : List (ℕ × ℕ × Fin 2)) : SimpleGraph (Fin n) where
  Adj u v := (edgeColorFromList n edges u v).isSome
  symm.symm u v h := by rwa [edgeColorFromList_symm]
  loopless.irrefl u h := by simp [edgeColorFromList_self] at h

private def coloringFromEdges (n : ℕ) (edges : List (ℕ × ℕ × Fin 2)) :
    (graphFromEdges n edges).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk (fun u v h ↦ (edgeColorFromList n edges u v).get h)
    (fun u v _ ↦ by
      congr 1
      exact edgeColorFromList_symm n edges v u)

private lemma labelGraph_coloringFromEdges_adj (n : ℕ) (edges : List (ℕ × ℕ × Fin 2))
    (j : Fin 2) (u v : Fin n) :
    ((coloringFromEdges n edges).labelGraph j).Adj u v ↔
      edgeColorFromList n edges u v = some j := by
  rw [EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨h, hc⟩
    change (edgeColorFromList n edges u v).get h = j at hc
    exact hc ▸ (Option.some_get h).symm
  · intro h
    have his : (graphFromEdges n edges).Adj u v := by simp [graphFromEdges, h]
    refine ⟨his, ?_⟩
    change (edgeColorFromList n edges u v).get his = j
    simp [h]

private def compColorDeg (n : ℕ) (edges : List (ℕ × ℕ × Fin 2)) (j : Fin 2) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun u : Fin n ↦ edgeColorFromList n edges v u = some j).card

private def compOpenPairs (n : ℕ) (edges : List (ℕ × ℕ × Fin 2)) (j : Fin 2) (v : Fin n) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ edgeColorFromList n edges p.1 p.2 = some j ∧
      (edgeColorFromList n edges v p.1).isSome ∧ (edgeColorFromList n edges v p.2).isSome).card

private def compClosedEdges (n : ℕ) (edges : List (ℕ × ℕ × Fin 2)) (j : Fin 2) (v : Fin n) : ℕ :=
  compOpenPairs n edges j v + compColorDeg n edges j v

private lemma colorDeg_coloringFromEdges (n : ℕ) (edges : List (ℕ × ℕ × Fin 2))
    (j : Fin 2) (v : Fin n) :
    colorDeg (coloringFromEdges n edges) j v = compColorDeg n edges j v := by
  classical
  rw [colorDeg_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  simp only [compColorDeg]
  congr 1
  ext u
  simp [labelGraph_coloringFromEdges_adj]

private lemma colorClosedNeighEdges_coloringFromEdges (n : ℕ) (edges : List (ℕ × ℕ × Fin 2))
    (j : Fin 2) (v : Fin n) :
    colorClosedNeighEdges (coloringFromEdges n edges) j v = compClosedEdges n edges j v := by
  rw [colorClosedNeighEdges_eq_open_add_colorDeg, colorDeg_coloringFromEdges, compClosedEdges]
  congr 1
  classical
  have hbij :
      compOpenPairs n edges j v =
        (((coloringFromEdges n edges).labelGraph j).edgeFinset.filter fun e ↦
          ∀ w ∈ e, (graphFromEdges n edges).Adj v w).card := by
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_univ, true_and] at hp
      refine mem_filter.mpr ⟨mem_edgeFinset.mpr ?_, ?_⟩
      · exact (labelGraph_coloringFromEdges_adj n edges j p.1 p.2).mpr hp.2.1
      · intro w hw
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hp.2.2.1
        · exact hp.2.2.2
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [mem_filter, mem_product, mem_univ, true_and] at hp₁ hp₂
      simp only [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · omega
    · intro e he
      induction e using Sym2.inductionOn with
      | hf a b =>
        simp only [mem_filter, mem_edgeFinset] at he
        change ((coloringFromEdges n edges).labelGraph j).Adj a b ∧
          ∀ w ∈ s(a, b), (graphFromEdges n edges).Adj v w at he
        rw [labelGraph_coloringFromEdges_adj] at he
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he
        have hne : a ≠ b := by
          rintro rfl
          simp [edgeColorFromList_self] at he
        rcases lt_or_gt_of_ne hne with hab | hba
        · refine ⟨(a, b), ?_, rfl⟩
          simp only [mem_filter, mem_product, mem_univ, true_and]
          exact ⟨hab, he.1, he.2.1, he.2.2⟩
        · refine ⟨(b, a), ?_, Sym2.eq_swap⟩
          simp only [mem_filter, mem_product, mem_univ, true_and]
          rw [edgeColorFromList_symm] at he
          exact ⟨hba, he.1, he.2.2, he.2.1⟩
  rw [colorOpenNeighEdges_eq_card]
  exact hbij.symm

end ComputableGraphHelpers

section Fig1Witness

private def fig1Edges : List (ℕ × ℕ × Fin 2) :=
  [ (8, 13, 0), (13, 9, 0), (9, 14, 0), (14, 10, 0),
    (10, 15, 0), (15, 11, 0), (11, 12, 0), (12, 8, 0),
    (8, 0, 0), (12, 1, 0), (11, 3, 0), (15, 5, 0),
    (10, 7, 0), (14, 6, 0), (9, 4, 0), (13, 2, 0),
    (1, 0, 0), (0, 2, 0), (2, 4, 0), (4, 6, 0),
    (7, 6, 0), (7, 5, 0), (5, 3, 0), (3, 1, 0),
    (1, 8, 1), (8, 5, 1), (8, 6, 1), (8, 2, 1),
    (12, 3, 1), (12, 0, 1), (12, 7, 1), (12, 4, 1),
    (11, 1, 1), (11, 5, 1), (11, 6, 1), (11, 2, 1),
    (15, 3, 1), (15, 0, 1), (15, 7, 1), (15, 4, 1),
    (10, 5, 1), (10, 6, 1), (10, 1, 1), (10, 2, 1),
    (14, 7, 1), (14, 4, 1), (14, 3, 1), (14, 0, 1),
    (9, 6, 1), (9, 2, 1), (9, 5, 1), (9, 1, 1),
    (13, 4, 1), (0, 13, 1), (13, 3, 1), (13, 7, 1) ]

/-- The `16`-vertex `(3, 4)`-flip graph on `Fin 16` (`24` blue edges and `32` red edges). -/
def fig1Graph : SimpleGraph (Fin 16) :=
  graphFromEdges 16 fig1Edges

/-- The `(3, 4)`-flip `2`-edge-colouring of `fig1Graph` (`0` = blue, `1` = red). -/
def fig1Coloring : fig1Graph.EdgeLabeling (Fin 2) :=
  coloringFromEdges 16 fig1Edges

private lemma fig1_comp_props :
    (∀ v : Fin 16, compColorDeg 16 fig1Edges 0 v = 3) ∧
    (∀ v : Fin 16, compColorDeg 16 fig1Edges 1 v = 4) ∧
    (∀ v : Fin 16, compClosedEdges 16 fig1Edges 0 v = 7) ∧
    (∀ v : Fin 16, compClosedEdges 16 fig1Edges 1 v = 6) := by
  decide

/-- `fig1Coloring` is a `(3, 4)`-flip colouring of `fig1Graph`. -/
theorem isSeqFlipColoring_fig1 : IsSeqFlipColoring ![3, 4] fig1Graph fig1Coloring := by
  obtain ⟨hd0, hd1, hc0, hc1⟩ := fig1_comp_props
  refine ⟨by decide, ⟨0⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro j
    fin_cases j <;> decide
  · intro v j
    fin_cases j
    · simpa [fig1Graph, fig1Coloring, colorDeg_coloringFromEdges] using hd0 v
    · simpa [fig1Graph, fig1Coloring, colorDeg_coloringFromEdges] using hd1 v
  · intro v i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    have h0 : colorClosedNeighEdges fig1Coloring 0 v = 7 := by
      simpa [fig1Graph, fig1Coloring, colorClosedNeighEdges_coloringFromEdges] using hc0 v
    have h1 : colorClosedNeighEdges fig1Coloring 1 v = 6 := by
      simpa [fig1Graph, fig1Coloring, colorClosedNeighEdges_coloringFromEdges] using hc1 v
    omega

/-- The `16`-vertex graph `fig1Graph` is a `(3, 4)`-flip graph. -/
theorem isSeqFlipGraph_fig1 : IsSeqFlipGraph ![3, 4] fig1Graph :=
  ⟨fig1Coloring, isSeqFlipColoring_fig1⟩

/-- The minimum order `h(3, 4)` of a `(3, 4)`-flip graph is at most `16`. -/
theorem minFlipOrder_three_four_le_sixteen : minFlipOrder 3 4 ≤ 16 :=
  Nat.sInf_le ⟨fig1Graph, isSeqFlipGraph_fig1⟩

end Fig1Witness

section Fig4Witness

private def fig4Edges : List (ℕ × ℕ × Fin 2) :=
  [ (0, 1, 1), (1, 8, 1), (8, 6, 1), (6, 7, 1),
    (7, 9, 1), (9, 3, 1), (3, 2, 1), (2, 10, 1),
    (10, 4, 1), (4, 5, 1), (5, 11, 1), (11, 0, 1),
    (0, 3, 1), (11, 9, 1), (5, 7, 1), (4, 6, 1),
    (10, 8, 1), (2, 1, 1),
    (5, 8, 0), (11, 6, 0), (0, 7, 0), (1, 9, 0),
    (8, 3, 0), (6, 2, 0), (7, 10, 0), (9, 4, 0),
    (3, 5, 0), (2, 11, 0), (10, 0, 0), (4, 1, 0) ]

/-- The `12`-vertex `(2, 3)`-weak-flip graph on `Fin 12` (`12` blue edges and `18` red edges). -/
def fig4Graph : SimpleGraph (Fin 12) :=
  graphFromEdges 12 fig4Edges

/-- The `(2, 3)`-weak-flip `2`-edge-colouring of `fig4Graph` (`0` = blue, `1` = red). -/
def fig4Coloring : fig4Graph.EdgeLabeling (Fin 2) :=
  coloringFromEdges 12 fig4Edges

private lemma fig4_comp_props :
    (∀ v : Fin 12, compColorDeg 12 fig4Edges 0 v = 2) ∧
    (∀ v : Fin 12, compColorDeg 12 fig4Edges 1 v = 3) ∧
    (∀ v : Fin 12, compClosedEdges 12 fig4Edges 0 v = 3) ∧
    (∀ v : Fin 12, compClosedEdges 12 fig4Edges 1 v = 3) := by
  decide

/-- `fig4Coloring` is a `(2, 3)`-weak-flip colouring of `fig4Graph`. -/
theorem isWeakFlipColoring_fig4 : IsWeakFlipColoring 2 3 fig4Graph fig4Coloring := by
  obtain ⟨hd0, hd1, hc0, hc1⟩ := fig4_comp_props
  refine ⟨⟨0⟩, by decide, by decide, ?_, ?_, ?_⟩
  · intro v
    simpa [fig4Graph, fig4Coloring, colorDeg_coloringFromEdges] using hd0 v
  · intro v
    simpa [fig4Graph, fig4Coloring, colorDeg_coloringFromEdges] using hd1 v
  · intro v
    have h0 : colorClosedNeighEdges fig4Coloring 0 v = 3 := by
      simpa [fig4Graph, fig4Coloring, colorClosedNeighEdges_coloringFromEdges] using hc0 v
    have h1 : colorClosedNeighEdges fig4Coloring 1 v = 3 := by
      simpa [fig4Graph, fig4Coloring, colorClosedNeighEdges_coloringFromEdges] using hc1 v
    omega

/-- The `12`-vertex graph `fig4Graph` is a `(2, 3)`-weak-flip graph. -/
theorem isWeakFlipGraph_fig4 : IsWeakFlipGraph 2 3 fig4Graph :=
  ⟨fig4Coloring, isWeakFlipColoring_fig4⟩

end Fig4Witness

section CartesianProductConstruction

/-- Complete bipartite graph `K_{m, m}` on vertex type `Bool × Fin m`. -/
def bipartiteFactorGraph (m : ℕ) : SimpleGraph (Bool × Fin m) where
  Adj u v := u.1 ≠ v.1
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h rfl

private def bipColorVal (r x : ℕ) (u v : Bool × Fin (r + x)) : Fin 2 :=
  let i : Fin (r + x) := if u.1 then v.2 else u.2
  let j : Fin (r + x) := if u.1 then u.2 else v.2
  if (j - i).val < x then 0 else 1

private lemma bipColorVal_symm (r x : ℕ) {u v : Bool × Fin (r + x)}
    (h : u.1 ≠ v.1) :
    bipColorVal r x u v = bipColorVal r x v u := by
  rcases u with ⟨s₁, a₁⟩
  rcases v with ⟨s₂, a₂⟩
  cases s₁ <;> cases s₂ <;> simp_all [bipColorVal]

/-- Edge-colouring of `K_{r+x, r+x}` decomposing it into a blue `x`-factor (`0`) and a red
`r`-factor (`1`). -/
def bipartiteFactorColoring (r x : ℕ) :
    (bipartiteFactorGraph (r + x)).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk (fun u v _ ↦ bipColorVal r x u v)
    (fun _ _ h ↦ bipColorVal_symm r x h.symm)

/-- Coloured Cartesian product graph `K_{r+x, r+x} □ K_{b+1-x}`. -/
def twoColorProductGraph (b r x : ℕ) :
    SimpleGraph ((Bool × Fin (r + x)) × Fin (b + 1 - x)) :=
  bipartiteFactorGraph (r + x) □ (⊤ : SimpleGraph (Fin (b + 1 - x)))

/-- Edge-colouring of `K_{r+x, r+x} □ K_{b+1-x}` inheriting the `(x, r)`-factoring on
`K_{r+x, r+x}` and colouring all edges of `K_{b+1-x}` blue (`0`). -/
def twoColorProductColoring (b r x : ℕ) :
    (twoColorProductGraph b r x).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk
    (fun p q _ ↦ if p.2 = q.2 then bipColorVal r x p.1 q.1 else 0)
    (fun p q h ↦ by
      by_cases hpq : p.2 = q.2
      · simp only [hpq, ↓reduceIte]
        exact bipColorVal_symm r x (by
          rcases h with ⟨h1, _⟩ | ⟨hne2, _⟩
          · exact h1.symm
          · exact (hne2 hpq).elim)
      · have hqp : q.2 ≠ p.2 := fun h' ↦ hpq h'.symm
        simp [hpq, hqp])

private lemma bipColorVal_zero_iff (r x : ℕ) (u v : Bool × Fin (r + x)) :
    bipColorVal r x u v = 0 ↔
      (if u.1 then (u.2 - v.2).val < x else (v.2 - u.2).val < x) := by
  cases h : u.1 <;> simp [bipColorVal, h]

private lemma card_fin_lt (m x : ℕ) (hx : x ≤ m) :
    (Finset.univ.filter fun d : Fin m ↦ d.val < x).card = x := by
  have hbij :
      (Finset.univ.filter fun d : Fin m ↦ d.val < x).card = (Finset.range x).card := by
    refine Finset.card_bij (fun d _ ↦ d.val) ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, mem_univ, true_and, mem_range] at hd ⊢
      exact hd
    · intro d₁ _ d₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [mem_range] at hk
      exact ⟨⟨k, lt_of_lt_of_le hk hx⟩, by simp [hk], rfl⟩
  rwa [Finset.card_range] at hbij

private lemma card_bip_blue_neighbors (r x : ℕ) (u : Bool × Fin (r + x)) :
    (Finset.univ.filter fun v : Bool × Fin (r + x) ↦
      u.1 ≠ v.1 ∧ bipColorVal r x u v = 0).card = x := by
  have : NeZero (r + x) := ⟨(Fin.pos u.2).ne'⟩
  classical
  have hcard1 :
      (Finset.univ.filter fun v : Bool × Fin (r + x) ↦
        u.1 ≠ v.1 ∧ bipColorVal r x u v = 0).card =
      (Finset.univ.filter fun j : Fin (r + x) ↦
        (if u.1 then (u.2 - j).val < x else (j - u.2).val < x)).card := by
    refine Finset.card_bij (fun v _ ↦ v.2) ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter, mem_univ, true_and, bipColorVal_zero_iff] at hv ⊢
      exact hv.2
    · intro v₁ hv₁ v₂ hv₂ h
      simp only [mem_filter, mem_univ, true_and] at hv₁ hv₂
      have hs : v₁.1 = v₂.1 := by
        cases h0 : u.1 <;> cases h1 : v₁.1 <;> cases h2 : v₂.1 <;> simp_all
      exact Prod.ext hs h
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      refine ⟨(!u.1, j), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, ne_eq, bipColorVal_zero_iff]
      refine ⟨by cases u.1 <;> decide, ?_⟩
      cases h0 : u.1 <;> simp only [h0, ↓reduceIte] at hj ⊢ <;> exact hj
  rw [hcard1]
  have hcard2 :
      (Finset.univ.filter fun j : Fin (r + x) ↦
        (if u.1 then (u.2 - j).val < x else (j - u.2).val < x)).card =
      (Finset.univ.filter fun d : Fin (r + x) ↦ d.val < x).card := by
    refine Finset.card_bij (fun j _ ↦ if u.1 then u.2 - j else j - u.2) ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      cases h0 : u.1 <;> simp only [h0, ↓reduceIte] at hj ⊢ <;> exact hj
    · intro j₁ _ j₂ _ h
      cases hs : u.1 <;> simp only [hs, ↓reduceIte] at h
      · exact sub_left_inj.mp h
      · exact sub_right_inj.mp h
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      refine ⟨if u.1 then u.2 - d else u.2 + d, ?_, ?_⟩
      · cases u.1 <;> simp [hd]
      · cases u.1 <;> simp
  rw [hcard2, card_fin_lt (r + x) x (Nat.le_add_left x r)]

private lemma card_bip_red_neighbors (r x : ℕ) (u : Bool × Fin (r + x)) :
    (Finset.univ.filter fun v : Bool × Fin (r + x) ↦
      u.1 ≠ v.1 ∧ bipColorVal r x u v = 1).card = r := by
  classical
  let All := Finset.univ.filter fun v : Bool × Fin (r + x) ↦ u.1 ≠ v.1
  let B0 := Finset.univ.filter fun v : Bool × Fin (r + x) ↦ u.1 ≠ v.1 ∧ bipColorVal r x u v = 0
  let B1 := Finset.univ.filter fun v : Bool × Fin (r + x) ↦ u.1 ≠ v.1 ∧ bipColorVal r x u v = 1
  have hpart : All = B0 ∪ B1 := by
    ext v
    simp only [All, B0, B1, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h
      have hc : bipColorVal r x u v = 0 ∨ bipColorVal r x u v = 1 := by
        generalize bipColorVal r x u v = c
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hc with hc | hc
      · exact Or.inl ⟨h, hc⟩
      · exact Or.inr ⟨h, hc⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro v h0 h1
    simp only [B0, B1, mem_filter, mem_univ, true_and] at h0 h1
    rw [h0.2] at h1
    exact absurd h1.2 (by decide)
  have hall : All.card = r + x := by
    have hbij : All.card = (Finset.univ : Finset (Fin (r + x))).card := by
      refine Finset.card_bij (fun v _ ↦ v.2) ?_ (fun v₁ hv₁ v₂ hv₂ h ↦ ?_) (fun j _ ↦ ?_)
      · intro _ _; exact mem_univ _
      · simp only [All, mem_filter, mem_univ, true_and] at hv₁ hv₂
        have hs : v₁.1 = v₂.1 := by
          cases h0 : u.1 <;> cases h1 : v₁.1 <;> cases h2 : v₂.1 <;> simp_all
        exact Prod.ext hs h
      · exact ⟨(!u.1, j), by simp [All], rfl⟩
    simpa using hbij
  have hsum : All.card = B0.card + B1.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hb0 : B0.card = x := card_bip_blue_neighbors r x u
  change B1.card = r
  omega

private lemma twoColorProductGraph_adj {b r x : ℕ}
    (p q : (Bool × Fin (r + x)) × Fin (b + 1 - x)) :
    (twoColorProductGraph b r x).Adj p q ↔
      (p.1.1 ≠ q.1.1 ∧ p.2 = q.2) ∨ (p.2 ≠ q.2 ∧ p.1 = q.1) := by
  simp [twoColorProductGraph, boxProd_adj, bipartiteFactorGraph]

private lemma labelGraph_twoColorProduct_zero_adj {b r x : ℕ}
    (p q : (Bool × Fin (r + x)) × Fin (b + 1 - x)) :
    ((twoColorProductColoring b r x).labelGraph 0).Adj p q ↔
      (p.1.1 ≠ q.1.1 ∧ p.2 = q.2 ∧ bipColorVal r x p.1 q.1 = 0) ∨
      (p.2 ≠ q.2 ∧ p.1 = q.1) := by
  rw [EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨hadj, hc⟩
    change (if p.2 = q.2 then bipColorVal r x p.1 q.1 else 0) = 0 at hc
    rw [twoColorProductGraph_adj] at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · simp only [h2, ↓reduceIte] at hc
      exact Or.inl ⟨h1, h2, hc⟩
    · exact Or.inr ⟨h2, h1⟩
  · rintro (⟨h1, h2, hc⟩ | ⟨h2, h1⟩)
    · refine ⟨(twoColorProductGraph_adj p q).mpr (Or.inl ⟨h1, h2⟩), ?_⟩
      change (if p.2 = q.2 then bipColorVal r x p.1 q.1 else 0) = 0
      simp [h2, hc]
    · refine ⟨(twoColorProductGraph_adj p q).mpr (Or.inr ⟨h2, h1⟩), ?_⟩
      change (if p.2 = q.2 then bipColorVal r x p.1 q.1 else 0) = 0
      simp [h2]

private lemma labelGraph_twoColorProduct_one_adj {b r x : ℕ}
    (p q : (Bool × Fin (r + x)) × Fin (b + 1 - x)) :
    ((twoColorProductColoring b r x).labelGraph 1).Adj p q ↔
      p.1.1 ≠ q.1.1 ∧ p.2 = q.2 ∧ bipColorVal r x p.1 q.1 = 1 := by
  rw [EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨hadj, hc⟩
    change (if p.2 = q.2 then bipColorVal r x p.1 q.1 else 0) = 1 at hc
    rw [twoColorProductGraph_adj] at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h2, _⟩
    · simp only [h2, ↓reduceIte] at hc
      exact ⟨h1, h2, hc⟩
    · simp [h2] at hc
  · rintro ⟨h1, h2, hc⟩
    refine ⟨(twoColorProductGraph_adj p q).mpr (Or.inl ⟨h1, h2⟩), ?_⟩
    change (if p.2 = q.2 then bipColorVal r x p.1 q.1 else 0) = 1
    simp [h2, hc]

private lemma bool_ne_three (a b c : Bool) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma product_colorDeg_zero {b r x : ℕ} (hx : x ≤ b)
    (w : (Bool × Fin (r + x)) × Fin (b + 1 - x)) :
    colorDeg (twoColorProductColoring b r x) 0 w = b := by
  classical
  rw [colorDeg_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let N := ((twoColorProductColoring b r x).labelGraph 0).neighborFinset w
  let N1 := N.filter fun p ↦ p.2 = w.2
  let N2 := N.filter fun p ↦ p.2 ≠ w.2
  have hpart : N = N1 ∪ N2 := (Finset.filter_union_filter_not_eq _ N).symm
  have hdisj : Disjoint N1 N2 := Finset.disjoint_filter_filter_not N N _
  have hN1 : N1.card = x := by
    have hbij : N1.card = (Finset.univ.filter fun u : Bool × Fin (r + x) ↦
        w.1.1 ≠ u.1 ∧ bipColorVal r x w.1 u = 0).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        simp only [N1, N, mem_filter, mem_neighborFinset, labelGraph_twoColorProduct_zero_adj,
          mem_univ, true_and] at hp ⊢
        rcases hp with ⟨⟨h1, _, hc⟩ | ⟨h2, _⟩, heq⟩
        · exact ⟨h1, hc⟩
        · exact absurd heq.symm h2
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [N1, mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        refine ⟨(u, w.2), ?_, rfl⟩
        simp only [N1, N, mem_filter, mem_neighborFinset]
        rw [labelGraph_twoColorProduct_zero_adj]
        exact ⟨Or.inl ⟨hu.1, rfl, hu.2⟩, trivial⟩
    rw [hbij, card_bip_blue_neighbors]
  have hN2 : N2.card = b - x := by
    have hbij : N2.card = (Finset.univ.filter fun a : Fin (b + 1 - x) ↦ a ≠ w.2).card := by
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        simp only [N2, mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.2
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [N2, N, mem_filter, mem_neighborFinset,
          labelGraph_twoColorProduct_zero_adj] at hp₁ hp₂
        rcases hp₁ with ⟨⟨_, h2, _⟩ | ⟨_, h1⟩, hne1⟩
        · exact absurd h2.symm hne1
        · rcases hp₂ with ⟨⟨_, h2', _⟩ | ⟨_, h1'⟩, hne2⟩
          · exact absurd h2'.symm hne2
          · exact Prod.ext (h1.symm.trans h1') h
      · intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha
        refine ⟨(w.1, a), ?_, rfl⟩
        simp only [N2, N, mem_filter, mem_neighborFinset]
        rw [labelGraph_twoColorProduct_zero_adj]
        exact ⟨Or.inr ⟨ha.symm, rfl⟩, ha⟩
    rw [hbij, Finset.filter_ne', Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  change N.card = b
  rw [hpart, Finset.card_union_of_disjoint hdisj, hN1, hN2]
  omega

private lemma product_colorDeg_one {b r x : ℕ}
    (w : (Bool × Fin (r + x)) × Fin (b + 1 - x)) :
    colorDeg (twoColorProductColoring b r x) 1 w = r := by
  classical
  rw [colorDeg_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let N := ((twoColorProductColoring b r x).labelGraph 1).neighborFinset w
  have hbij : N.card = (Finset.univ.filter fun u : Bool × Fin (r + x) ↦
      w.1.1 ≠ u.1 ∧ bipColorVal r x w.1 u = 1).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      simp only [N, mem_neighborFinset, labelGraph_twoColorProduct_one_adj, mem_filter, mem_univ,
        true_and] at hp ⊢
      exact ⟨hp.1, hp.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [N, mem_neighborFinset, labelGraph_twoColorProduct_one_adj] at hp₁ hp₂
      exact Prod.ext h (hp₁.2.1.symm.trans hp₂.2.1)
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      refine ⟨(u, w.2), ?_, rfl⟩
      simp only [N, mem_neighborFinset]
      rw [labelGraph_twoColorProduct_one_adj]
      exact ⟨hu.1, rfl, hu.2⟩
  rw [hbij, card_bip_red_neighbors]

private lemma product_colorClosedNeighEdges_one {b r x : ℕ}
    (w : (Bool × Fin (r + x)) × Fin (b + 1 - x)) :
    colorClosedNeighEdges (twoColorProductColoring b r x) 1 w = r := by
  rw [colorClosedNeighEdges_eq_open_add_colorDeg, product_colorDeg_one]
  suffices hopen : colorOpenNeighEdges (twoColorProductColoring b r x) 1 w = 0 by omega
  classical
  have hempty :
      (((twoColorProductColoring b r x).labelGraph 1).edgeFinset.filter fun e ↦
        ∀ z ∈ e, (twoColorProductGraph b r x).Adj w z).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hN
    rw [mem_edgeFinset] at he
    induction e using Sym2.inductionOn with
    | hf p q =>
      change ((twoColorProductColoring b r x).labelGraph 1).Adj p q at he
      rw [labelGraph_twoColorProduct_one_adj] at he
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, twoColorProductGraph_adj] at hN
      rcases he with ⟨hpq1, hpq2, _⟩
      rcases hN.1 with ⟨hp1, hp2⟩ | ⟨hp2, hp1⟩ <;> rcases hN.2 with ⟨hq1, hq2⟩ | ⟨hq2, hq1⟩
      · exact bool_ne_three w.1.1 p.1.1 q.1.1 hp1 hq1 hpq1
      · exact hq2 (hp2.trans hpq2)
      · exact hp2 (hq2.trans hpq2.symm)
      · exact hpq1 (congrArg Prod.fst (hp1.symm.trans hq1))
  rw [colorOpenNeighEdges_eq_card]
  exact hempty

private lemma product_colorClosedNeighEdges_zero {b r x : ℕ} (hx : x ≤ b)
    (w : (Bool × Fin (r + x)) × Fin (b + 1 - x)) :
    colorClosedNeighEdges (twoColorProductColoring b r x) 0 w = x + Nat.choose (b + 1 - x) 2 := by
  rw [colorClosedNeighEdges_eq_open_add_colorDeg, product_colorDeg_zero hx]
  suffices hopen :
      colorOpenNeighEdges (twoColorProductColoring b r x) 0 w = Nat.choose (b - x) 2 by
    have hsub : b + 1 - x = (b - x) + 1 := by omega
    have hchoose : Nat.choose (b + 1 - x) 2 = Nat.choose (b - x) 2 + (b - x) := by
      rw [hsub, Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    omega
  classical
  let S : Finset (Fin (b + 1 - x)) := Finset.univ.erase w.2
  have hS : S.card = b - x := by
    simp only [S, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hspec : ∀ p q : (Bool × Fin (r + x)) × Fin (b + 1 - x),
      ((twoColorProductColoring b r x).labelGraph 0).Adj p q →
      (∀ z ∈ s(p, q), (twoColorProductGraph b r x).Adj w z) →
      p.2 ≠ q.2 ∧ p.1 = w.1 ∧ q.1 = w.1 ∧ p.2 ≠ w.2 ∧ q.2 ≠ w.2 := by
    intro p q hadj hN
    rw [labelGraph_twoColorProduct_zero_adj] at hadj
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, twoColorProductGraph_adj] at hN
    rcases hN with ⟨hpN, hqN⟩
    rcases hadj with ⟨hpq1, hpq2, _⟩ | ⟨hpq2, hpq1⟩
    · exfalso
      rcases hpN with ⟨hp1, hp2⟩ | ⟨hp2, hp1⟩
      · rcases hqN with ⟨hq1, _⟩ | ⟨hq2, _⟩
        · exact bool_ne_three w.1.1 p.1.1 q.1.1 hp1 hq1 hpq1
        · exact hq2 (hp2.trans hpq2)
      · rcases hqN with ⟨_, hq2⟩ | ⟨_, hq1⟩
        · exact hp2 (hq2.trans hpq2.symm)
        · exact hpq1 (congrArg Prod.fst (hp1.symm.trans hq1))
    · have hp1_eq : p.1 = w.1 := by
        rcases hpN with ⟨hp1, hp2⟩ | ⟨_, hp1⟩
        · rcases hqN with ⟨_, hq2⟩ | ⟨_, hq1⟩
          · exact absurd (hp2.symm.trans hq2) hpq2
          · exact absurd (congrArg Prod.fst (hq1.trans hpq1.symm)) hp1
        · exact hp1.symm
      have hq1_eq : q.1 = w.1 := hpq1.symm.trans hp1_eq
      have hp2_ne : p.2 ≠ w.2 := by
        intro h2
        rcases hpN with ⟨hp1, _⟩ | ⟨hp2, _⟩
        · exact hp1 (congrArg Prod.fst hp1_eq.symm)
        · exact hp2 h2.symm
      have hq2_ne : q.2 ≠ w.2 := by
        intro h2
        rcases hqN with ⟨hq1, _⟩ | ⟨hq2, _⟩
        · exact hq1 (congrArg Prod.fst hq1_eq.symm)
        · exact hq2 h2.symm
      exact ⟨hpq2, hp1_eq, hq1_eq, hp2_ne, hq2_ne⟩
  have hbij :
      (((twoColorProductColoring b r x).labelGraph 0).edgeFinset.filter fun e ↦
        ∀ z ∈ e, (twoColorProductGraph b r x).Adj w z).card =
      (S.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ ↦ (e.map Prod.snd).toFinset) ?_ ?_ ?_
    · intro e he
      rw [mem_filter, mem_edgeFinset] at he
      induction e using Sym2.inductionOn with
      | hf p q =>
        obtain ⟨hpq2, _, _, hp2_ne, hq2_ne⟩ := hspec p q he.1 he.2
        rw [Finset.mem_powersetCard, Sym2.map_mk, Sym2.toFinset_mk_eq]
        refine ⟨?_, Finset.card_pair hpq2⟩
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hp2_ne, mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨hq2_ne, mem_univ _⟩
    · intro e₁ he₁ e₂ he₂ h
      rw [mem_filter, mem_edgeFinset] at he₁ he₂
      induction e₁ using Sym2.inductionOn with
      | hf p₁ q₁ =>
        induction e₂ using Sym2.inductionOn with
        | hf p₂ q₂ =>
          obtain ⟨hne1, hp1_eq, hq1_eq, _, _⟩ := hspec p₁ q₁ he₁.1 he₁.2
          obtain ⟨_, hp2_eq, hq2_eq, _, _⟩ := hspec p₂ q₂ he₂.1 he₂.2
          have hmem1 : p₁.2 ∈ ({p₂.2, q₂.2} : Finset (Fin (b + 1 - x))) := by
            rw [← Sym2.toFinset_mk_eq, ← Sym2.map_mk Prod.snd, ← h, Sym2.map_mk,
              Sym2.toFinset_mk_eq]
            exact Finset.mem_insert_self _ _
          have hmem2 : q₁.2 ∈ ({p₂.2, q₂.2} : Finset (Fin (b + 1 - x))) := by
            rw [← Sym2.toFinset_mk_eq, ← Sym2.map_mk Prod.snd, ← h, Sym2.map_mk,
              Sym2.toFinset_mk_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
          rcases hmem1 with hp | hp <;> rcases hmem2 with hq | hq
          · exact absurd (hp.trans hq.symm) hne1
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext (hp1_eq.trans hp2_eq.symm) hp,
              Prod.ext (hq1_eq.trans hq2_eq.symm) hq⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Prod.ext (hp1_eq.trans hq2_eq.symm) hp,
              Prod.ext (hq1_eq.trans hp2_eq.symm) hq⟩)
          · exact absurd (hp.trans hq.symm) hne1
    · intro s hs
      rw [Finset.mem_powersetCard, Finset.card_eq_two] at hs
      obtain ⟨hsub, a₁, a₂, ha, rfl⟩ := hs
      have ha1 : a₁ ≠ w.2 := (Finset.mem_erase.mp (hsub (Finset.mem_insert_self _ _))).1
      have ha2 : a₂ ≠ w.2 :=
        (Finset.mem_erase.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
      refine ⟨s((w.1, a₁), (w.1, a₂)), ?_, ?_⟩
      · rw [mem_filter, mem_edgeFinset]
        refine ⟨(labelGraph_twoColorProduct_zero_adj _ _).mpr (Or.inr ⟨ha, rfl⟩), ?_⟩
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, twoColorProductGraph_adj]
        exact ⟨Or.inr ⟨ha1.symm, trivial⟩, Or.inr ⟨ha2.symm, trivial⟩⟩
      · simp only [Sym2.map_mk, Sym2.toFinset_mk_eq]
  rw [colorOpenNeighEdges_eq_card, hbij, Finset.card_powersetCard, hS]

/-- For `3 ≤ b < r`, `x ≤ b`, and `r < x + choose (b + 1 - x) 2`, `twoColorProductColoring b r x`
is a `(b, r)`-flip colouring of `K_{r+x, r+x} □ K_{b+1-x}`. -/
theorem isSeqFlipColoring_twoColorProduct {b r x : ℕ} (hb : 3 ≤ b) (hbr : b < r) (hx : x ≤ b)
    (hgt : r < x + Nat.choose (b + 1 - x) 2) :
    IsSeqFlipColoring ![b, r] (twoColorProductGraph b r x) (twoColorProductColoring b r x) := by
  have hne : Nonempty ((Bool × Fin (r + x)) × Fin (b + 1 - x)) :=
    ⟨((false, ⟨0, by omega⟩), ⟨0, by omega⟩)⟩
  refine ⟨by decide, hne, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro j
    fin_cases j <;> simp <;> omega
  · intro w j
    fin_cases j
    · simpa using product_colorDeg_zero hx w
    · simpa using product_colorDeg_one w
  · intro w i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · change colorClosedNeighEdges (twoColorProductColoring b r x) 1 w <
        colorClosedNeighEdges (twoColorProductColoring b r x) 0 w
      rw [product_colorClosedNeighEdges_one, product_colorClosedNeighEdges_zero hx]
      exact hgt
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

/-- Under the hypotheses of `isSeqFlipColoring_twoColorProduct`, `K_{r+x, r+x} □ K_{b+1-x}` is a
`(b, r)`-flip graph. -/
theorem isSeqFlipGraph_twoColorProduct {b r x : ℕ} (hb : 3 ≤ b) (hbr : b < r) (hx : x ≤ b)
    (hgt : r < x + Nat.choose (b + 1 - x) 2) :
    IsSeqFlipGraph ![b, r] (twoColorProductGraph b r x) :=
  ⟨twoColorProductColoring b r x, isSeqFlipColoring_twoColorProduct hb hbr hx hgt⟩

/-- The `18`-vertex Cartesian product `K_{3, 3} □ K_3` is a `(2, 3)`-weak-flip graph. -/
theorem isWeakFlipGraph_two_three_product :
    IsWeakFlipGraph 2 3 (twoColorProductGraph 2 3 0) := by
  have : NeZero (3 + 0) := ⟨by decide⟩
  refine ⟨twoColorProductColoring 2 3 0, ⟨((false, 0), 0)⟩, by decide, by decide, ?_, ?_, ?_⟩
  · intro w
    exact product_colorDeg_zero (by decide) w
  · intro w
    exact product_colorDeg_one w
  · intro w
    rw [product_colorClosedNeighEdges_one, product_colorClosedNeighEdges_zero (by decide)]
    decide

end CartesianProductConstruction

end Papers.arxiv_2312_08777
