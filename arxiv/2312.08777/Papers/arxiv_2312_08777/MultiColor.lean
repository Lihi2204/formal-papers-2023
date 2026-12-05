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
public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flip Colourings with Three or More Colours

Formalization of Section 4 (`sections/section4.tex`) of Caro, Lauri, Mifsud, Yuster, and Zarb,
*Flip colouring of graphs* (`arXiv:2312.08777v1`).

## Main declarations

- **Three-colour quadratic upper bound (`sec:4`, Theorem 4.1)**:
  - `Papers.arxiv_2312_08777.threeColour_bound`: if `(a 0, a 1, a 2)` is a `3`-flip sequence,
    then `a 2 < 2 * (a 0) ^ 2`.
- **Three-colour constructions and quadratic-gap family (`sec:4`, Proposition 4.2)**:
  - `Papers.arxiv_2312_08777.threeColour_construction_i`: construction via `H □ K_{a_0 + 1}`
    from an `(a 1, a 2)`-flip colouring with `e_1[v] < Nat.choose (a 0 + 1) 2`.
  - `Papers.arxiv_2312_08777.threeColour_construction_ii`: construction via `(H₀ □ H₁) □ H₂`
    from `a i`-regular graphs with strictly decreasing closed-neighbourhood edge counts.
  - `Papers.arxiv_2312_08777.exists_threeColour_quadraticGap` and
    `Papers.arxiv_2312_08777.exists_threeColour_quadraticGap_ceil_sqrt`: quadratic-gap
    `3`-flip sequences `(a₁, r - 1, r)` via `(K_{2r - 4, 2r - 4} □ K_4) □ K_{a₁ + 1}`.
- **Inherited edge-colourings on strong products (`sec:4.1`, Definition 4.3)**:
  - `Papers.arxiv_2312_08777.strongProdEdgeLabeling`,
  - `Papers.arxiv_2312_08777.colorDeg_strongProdEdgeLabeling`,
  - `Papers.arxiv_2312_08777.colorDeg_strongProdEdgeLabeling_top`,
  - `Papers.arxiv_2312_08777.colorClosedNeighEdges_strongProdEdgeLabeling_of_isBipartite_top`.
- **Unbounded-gap `k`-flip sequences for `k > 3` (`sec:4.1`, Theorem 4.4)**:
  - `Papers.arxiv_2312_08777.arbitraryGapsThm`: for every `k > 3`, there exists `m = m(k)`
    such that for every `N : ℕ`, there is a `k`-flip sequence `a` with `a 0 = m` and `N < a_{k-1}`.

## Source correspondence

Corresponds to `arXiv:2312.08777v1`, Section 4 (`sections/section4.tex`):
- Lines 6–21: `threeColour_bound`.
- Lines 26–38: `threeColour_construction_i`,
  `threeColour_construction_ii`.
- Lines 40–42: `exists_threeColour_quadraticGap`, `exists_threeColour_quadraticGap_ceil_sqrt`.
- Lines 50–62, 85–107: `strongProdEdgeLabeling`, `colorDeg_strongProdEdgeLabeling`,
  `colorClosedNeighEdges_strongProdEdgeLabeling_of_isBipartite_top`.
- Lines 66–123: `arbitraryGapsThm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08777

open SimpleGraph Finset

private lemma colorEdgeCount_def {V K : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (j : K) :
    colorEdgeCount C j = by classical exact #((C.labelGraph j).edgeFinset) := by
  classical
  convert colorEdgeCount_eq_card C j

private lemma colorOpenNeighEdges_def {V K : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (j : K) (v : V) :
    colorOpenNeighEdges C j v =
      by classical exact #((C.labelGraph j).edgeFinset.filter fun e ↦ ∀ w ∈ e, G.Adj v w) := by
  classical
  convert colorOpenNeighEdges_eq_card_filter C j v

private lemma colorClosedNeighEdges_def {V K : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (j : K) (v : V) :
    colorClosedNeighEdges C j v = by
      classical
      exact #((C.labelGraph j).edgeFinset.filter fun e ↦ ∀ w ∈ e, w = v ∨ G.Adj v w) := by
  classical
  convert colorClosedNeighEdges_eq_card_filter C j v

private lemma closedNeighEdgeCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    closedNeighEdgeCount G v =
      by classical exact #(G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w = v ∨ G.Adj v w) := by
  classical
  convert closedNeighEdgeCount_eq_card_filter G v

private lemma openNeighEdgeCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    openNeighEdgeCount G v =
      by classical exact #(G.edgeFinset.filter fun e ↦ ∀ w ∈ e, G.Adj v w) := by
  classical
  convert openNeighEdgeCount_eq_card_filter G v

private lemma card_edgeFinset_filter_congr {V : Type*} {H₁ H₂ : SimpleGraph V}
    (h : H₁ = H₂) (p : Sym2 V → Prop) (instE1 : Fintype ↑H₁.edgeSet)
    (instE2 : Fintype ↑H₂.edgeSet) (inst1 inst2 : DecidablePred p) :
    #(@Finset.filter _ p inst1 (@SimpleGraph.edgeFinset V H₁ instE1)) =
      #(@Finset.filter _ p inst2 (@SimpleGraph.edgeFinset V H₂ instE2)) := by
  subst h; rw [Subsingleton.elim instE1 instE2, Subsingleton.elim inst1 inst2]

private lemma degree_congr {V : Type*} {H₁ H₂ : SimpleGraph V}
    (h : H₁ = H₂) (v : V) [instF1 : Fintype ↑(H₁.neighborSet v)]
    [instF2 : Fintype ↑(H₂.neighborSet v)] :
    @SimpleGraph.degree V H₁ v instF1 = @SimpleGraph.degree V H₂ v instF2 := by
  subst h; rw [Subsingleton.elim instF1 instF2]

section ThreeColourBound

private lemma card_closedZeroBad_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : G.EdgeLabeling (Fin 3)) {a₀ : ℕ} (ha₀ : 0 < a₀)
    (hdeg₀ : ∀ u : Fin n, colorDeg C 0 u = a₀) (v : Fin n) :
    by classical exact #(((C.labelGraph 0).edgeFinset.filter fun e ↦
        ∀ w ∈ e, w = v ∨ G.Adj v w).filter
      fun e ↦ ∃ w ∈ e, w = v ∨ (C.labelGraph 0).Adj v w) ≤ a₀ ^ 2 := by
  classical
  let H₀ := C.labelGraph 0
  let bad := (H₀.edgeFinset.filter fun e ↦ ∀ w ∈ e, w = v ∨ G.Adj v w).filter
    fun e ↦ ∃ w ∈ e, w = v ∨ H₀.Adj v w
  let cover := H₀.incidenceFinset v ∪
    (H₀.neighborFinset v).biUnion fun u ↦ H₀.incidenceFinset u \ {s(v, u)}
  have hsub : bad ⊆ cover := by
    intro e he; simp only [bad, mem_filter, mem_edgeFinset] at he
    obtain ⟨⟨hadj, _⟩, w, hwe, hw⟩ := he; rw [mem_union, mem_biUnion]
    by_cases hvw : v ∈ e
    · exact Or.inl (mem_incidenceFinset.mpr ⟨hadj, hvw⟩)
    · refine Or.inr ⟨w, by simp [mem_neighborFinset, hw.resolve_left fun h ↦ hvw (h ▸ hwe)],
        mem_sdiff.mpr ⟨mem_incidenceFinset.mpr ⟨hadj, hwe⟩, ?_⟩⟩
      rw [mem_singleton]; rintro rfl; exact hvw (Sym2.mem_mk_left v w)
  have hinc : ∀ u : Fin n, #(H₀.incidenceFinset u) = a₀ := fun u ↦ by
    rw [card_incidenceFinset_eq_degree, ← colorDeg_eq_degree]; exact hdeg₀ u
  have hbi : #((H₀.neighborFinset v).biUnion fun u ↦ H₀.incidenceFinset u \ {s(v, u)}) ≤
      a₀ * (a₀ - 1) := by
    calc _ ≤ ∑ u ∈ H₀.neighborFinset v, #(H₀.incidenceFinset u \ {s(v, u)}) := card_biUnion_le
      _ ≤ ∑ _u ∈ H₀.neighborFinset v, (a₀ - 1) := Finset.sum_le_sum fun u hu ↦ by
          have hmem : s(v, u) ∈ H₀.incidenceFinset u :=
            mem_incidenceFinset.mpr ⟨by simpa [mem_neighborFinset] using hu, Sym2.mem_mk_right v u⟩
          rw [card_sdiff_of_subset (singleton_subset_iff.mpr hmem), card_singleton, hinc u]
      _ = a₀ * (a₀ - 1) := by
          rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree, ← colorDeg_eq_degree,
            hdeg₀ v]
  have hsq : a₀ + a₀ * (a₀ - 1) = a₀ ^ 2 := by
    rcases a₀ with _ | m; · omega
    · simp only [Nat.add_sub_cancel]; ring
  calc #bad ≤ #cover := card_le_card hsub
    _ ≤ #(H₀.incidenceFinset v) +
          #((H₀.neighborFinset v).biUnion fun u ↦ H₀.incidenceFinset u \ {s(v, u)}) :=
        card_union_le _ _
    _ ≤ a₀ + a₀ * (a₀ - 1) := Nat.add_le_add (hinc v).le hbi
    _ = a₀ ^ 2 := hsq

private lemma doubleCount_threeColour {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : G.EdgeLabeling (Fin 3)) (a : Fin 3 → ℕ) (hpos : ∀ j, 0 < a j)
    (hdeg : ∀ (v : Fin n) (j : Fin 3), colorDeg C j v = a j) :
    ∑ v : Fin n, 2 * (colorClosedNeighEdges C 0 v - (a 0) ^ 2) ≤
      ∑ w : Fin n, (colorOpenNeighEdges C 1 w + colorOpenNeighEdges C 2 w) := by
  classical
  let H₀ := C.labelGraph 0
  let closed0 (v : Fin n) := H₀.edgeFinset.filter fun e ↦ ∀ w ∈ e, w = v ∨ G.Adj v w
  let good (v : Fin n) := (closed0 v).filter fun e ↦ ¬ ∃ w ∈ e, w = v ∨ H₀.Adj v w
  let open12 (w : Fin n) := G.edgeFinset.filter fun f ↦ (∀ z ∈ f, G.Adj w z) ∧ f ∉ H₀.edgeFinset
  have hgood_lb : ∀ v : Fin n, colorClosedNeighEdges C 0 v - (a 0) ^ 2 ≤ #(good v) := fun v ↦ by
    have hsplit : #((closed0 v).filter fun e ↦ ∃ w ∈ e, w = v ∨ H₀.Adj v w) + #(good v) =
        #(closed0 v) := by
      dsimp only [good]
      rw [Finset.filter_not, add_comm, card_sdiff_add_card_eq_card (filter_subset _ _)]
    have hbad := card_closedZeroBad_le C (hpos 0) (fun u ↦ hdeg u 0) v
    change #((closed0 v).filter fun e ↦ ∃ w ∈ e, w = v ∨ H₀.Adj v w) ≤ (a 0) ^ 2 at hbad
    have hclosed : #(closed0 v) = colorClosedNeighEdges C 0 v := by
      rw [colorClosedNeighEdges_def]; exact card_edgeFinset_filter_congr rfl _ _ _ _ _
    omega
  have hopen12_card : ∀ w : Fin n,
      #(open12 w) = colorOpenNeighEdges C 1 w + colorOpenNeighEdges C 2 w := fun w ↦ by
    have h12 : open12 w = ((C.labelGraph 1).edgeFinset.filter fun f ↦ ∀ z ∈ f, G.Adj w z) ∪
        ((C.labelGraph 2).edgeFinset.filter fun f ↦ ∀ z ∈ f, G.Adj w z) := by
      ext f; induction f using Sym2.inductionOn with
      | hf x y =>
        simp only [open12, H₀, mem_filter, mem_edgeFinset, mem_union, SimpleGraph.mem_edgeSet,
          EdgeLabeling.labelGraph_adj]
        refine ⟨fun ⟨hxy, hw, hne0⟩ ↦ ?_, ?_⟩
        · generalize hc : C ⟨s(x, y), hxy⟩ = c; fin_cases c
          · exact absurd ⟨hxy, hc⟩ hne0
          · exact Or.inl ⟨⟨hxy, hc⟩, hw⟩
          · exact Or.inr ⟨⟨hxy, hc⟩, hw⟩
        · rintro (⟨⟨hxy, h1⟩, hw⟩ | ⟨⟨hxy, h2⟩, hw⟩) <;> exact ⟨hxy, hw, fun ⟨_, h0⟩ ↦ by simp_all⟩
    have hdisj : Disjoint ((C.labelGraph 1).edgeFinset.filter fun f ↦ ∀ z ∈ f, G.Adj w z)
        ((C.labelGraph 2).edgeFinset.filter fun f ↦ ∀ z ∈ f, G.Adj w z) := by
      rw [Finset.disjoint_left]; intro f hf1 hf2
      simp only [mem_filter, mem_edgeFinset] at hf1 hf2
      have h1 := hf1.1; have h2 := hf2.1; revert h1 h2
      induction f using Sym2.inductionOn with
      | hf x y =>
        simp only [SimpleGraph.mem_edgeSet, EdgeLabeling.labelGraph_adj]
        rintro ⟨_, c1⟩ ⟨_, c2⟩; exact absurd (c1.symm.trans c2) (by decide)
    have hc1 : colorOpenNeighEdges C 1 w =
        #((C.labelGraph 1).edgeFinset.filter fun f ↦ ∀ z ∈ f, G.Adj w z) := by
      rw [colorOpenNeighEdges_def]; exact card_edgeFinset_filter_congr rfl _ _ _ _ _
    have hc2 : colorOpenNeighEdges C 2 w =
        #((C.labelGraph 2).edgeFinset.filter fun f ↦ ∀ z ∈ f, G.Adj w z) := by
      rw [colorOpenNeighEdges_def]; exact card_edgeFinset_filter_congr rfl _ _ _ _ _
    rw [hc1, hc2, ← card_union_of_disjoint hdisj, ← h12]
  let triples : Finset (Fin n × Fin n × Sym2 (Fin n)) := univ.filter fun t ↦
    t.2.2 ∈ open12 t.2.1 ∧ ∃ u : Fin n, t.2.2 = s(t.1, u) ∧ s(t.2.1, u) ∈ good t.1
  have hgood_end : ∀ {v x y : Fin n}, s(x, y) ∈ good v →
      G.Adj v x ∧ G.Adj v y ∧ ¬ H₀.Adj v x ∧ ¬ H₀.Adj v y ∧ H₀.Adj x y := by
    intro v x y he
    simp only [good, closed0, mem_filter, mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp,
      forall_eq, not_exists] at he
    obtain ⟨⟨hxy, hvx, hvy⟩, hnot⟩ := he
    exact ⟨hvx.resolve_left fun h ↦ hnot x ⟨.inl rfl, .inl h⟩,
      hvy.resolve_left fun h ↦ hnot y ⟨.inr rfl, .inl h⟩,
      fun h ↦ hnot x ⟨.inl rfl, .inr h⟩, fun h ↦ hnot y ⟨.inr rfl, .inr h⟩, hxy⟩
  have hfiber_v : ∀ v : Fin n, #(triples.filter fun t ↦ t.1 = v) = 2 * #(good v) := fun v ↦ by
    symm
    rw [← show #((good v) ×ˢ (univ : Finset (Fin 2))) = 2 * #(good v) by
      rw [card_product, card_univ, Fintype.card_fin, mul_comm]]
    refine Finset.card_bij
      (fun (p : Sym2 (Fin n) × Fin 2) _ ↦
        if p.2 = 0 then (v, p.1.out.1, s(v, p.1.out.2)) else (v, p.1.out.2, s(v, p.1.out.1)))
      ?_ ?_ ?_
    · intro ⟨e, b⟩ hp
      have he := (mem_product.mp hp).1; set x := e.out.1; set y := e.out.2
      have hout : s(x, y) = e := Quot.out_eq e
      obtain ⟨hvx, hvy, h0x, h0y, hxy⟩ := hgood_end (hout ▸ he)
      fin_cases b
      · change (if (0 : Fin 2) = 0 then (v, x, s(v, y)) else (v, y, s(v, x))) ∈
          triples.filter fun t ↦ t.1 = v
        simp only [↓reduceIte, mem_filter, mem_univ, true_and, and_true, triples, open12,
          mem_edgeFinset, SimpleGraph.mem_edgeSet]
        refine ⟨⟨hvy, fun z hz ↦ ?_, h0y⟩, y, rfl, hout ▸ he⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact G.adj_symm hvx
        · exact C.labelGraph_le hxy
      · change (if (1 : Fin 2) = 0 then (v, x, s(v, y)) else (v, y, s(v, x))) ∈
          triples.filter fun t ↦ t.1 = v
        simp only [one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and, and_true, triples,
          open12, mem_edgeFinset, SimpleGraph.mem_edgeSet]
        refine ⟨⟨hvx, fun z hz ↦ ?_, h0x⟩, x, rfl, by rwa [Sym2.eq_swap, hout]⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact G.adj_symm hvy
        · exact C.labelGraph_le hxy.symm
    · intro ⟨e₁, b₁⟩ hp₁ ⟨e₂, b₂⟩ hp₂ heq
      have hend := hgood_end ((Quot.out_eq e₁) ▸ (mem_product.mp hp₁).1)
      fin_cases b₁ <;> fin_cases b₂
      · simp only [Fin.zero_eta, ↓reduceIte, Prod.mk.injEq] at heq
        rcases Sym2.eq_iff.mp heq.2.2 with h1 | h2
        · exact Prod.ext ((Quot.out_eq e₁).symm.trans ((congrArg
            (fun p : Fin n × Fin n ↦ s(p.1, p.2)) (Prod.ext heq.2.1 h1.2)).trans
            (Quot.out_eq e₂))) rfl
        · exact absurd h2.2.symm hend.2.1.ne
      · simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte, Prod.mk.injEq] at heq
        rcases Sym2.eq_iff.mp heq.2.2 with h1 | h2
        · have he₁₂ : e₁ = e₂ := (Quot.out_eq e₁).symm.trans ((congrArg
            (Quot.mk (Sym2.Rel (Fin n))) (Prod.ext heq.2.1 h1.2)).trans
            (Sym2.eq_swap.trans (Quot.out_eq e₂)))
          subst he₁₂; exact absurd heq.2.1 hend.2.2.2.2.ne
        · exact absurd h2.2.symm hend.2.1.ne
      · simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte, Prod.mk.injEq] at heq
        rcases Sym2.eq_iff.mp heq.2.2 with h1 | h2
        · have he₁₂ : e₁ = e₂ := (Quot.out_eq e₁).symm.trans ((congrArg
            (Quot.mk (Sym2.Rel (Fin n))) (Prod.ext h1.2 heq.2.1)).trans
            (Sym2.eq_swap.trans (Quot.out_eq e₂)))
          subst he₁₂; exact absurd heq.2.1 hend.2.2.2.2.ne.symm
        · exact absurd h2.2.symm hend.1.ne
      · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Prod.mk.injEq] at heq
        rcases Sym2.eq_iff.mp heq.2.2 with h1 | h2
        · exact Prod.ext ((Quot.out_eq e₁).symm.trans ((congrArg
            (fun p : Fin n × Fin n ↦ s(p.1, p.2)) (Prod.ext h1.2 heq.2.1)).trans
            (Quot.out_eq e₂))) rfl
        · exact absurd h2.2.symm hend.1.ne
    · intro ⟨v', w, f⟩ ht
      rw [mem_filter] at ht; dsimp only [triples] at ht; rw [mem_filter] at ht
      obtain ⟨⟨_, _, u, hf, he⟩, hv'⟩ := ht; dsimp only at hf he; subst hv'; subst hf
      have hout_wu : (Quot.out s(w, u)).1 = w ∧ (Quot.out s(w, u)).2 = u ∨
          (Quot.out s(w, u)).1 = u ∧ (Quot.out s(w, u)).2 = w :=
        Sym2.eq_iff.mp (Quot.out_eq s(w, u))
      rcases hout_wu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(s(w, u), 0), mem_product.mpr ⟨he, mem_univ _⟩, ?_⟩
        dsimp only; rw [ite_eq_left rfl, h1, h2]
      · refine ⟨(s(w, u), 1), mem_product.mpr ⟨he, mem_univ _⟩, ?_⟩
        dsimp only; rw [ite_eq_right (by decide), h1, h2]
  have htriples_rhs : #triples ≤ ∑ w : Fin n, #(open12 w) := by
    rw [← card_sigma]; refine Finset.card_le_card_of_injOn (fun t ↦ ⟨t.2.1, t.2.2⟩) ?_ ?_
    · intro t ht; rw [Finset.mem_coe] at ht; dsimp only [triples] at ht; rw [mem_filter] at ht
      exact mem_sigma.mpr ⟨mem_univ _, ht.2.1⟩
    · intro ⟨v₁, w₁, f₁⟩ ht₁ ⟨v₂, w₂, f₂⟩ ht₂ heq
      simp only [Sigma.mk.injEq] at heq; obtain ⟨rfl, hf_eq⟩ := heq
      have hf : f₁ = f₂ := eq_of_heq hf_eq; subst hf
      by_cases hv : v₁ = v₂; · subst hv; rfl
      · rw [Finset.mem_coe] at ht₁ ht₂; dsimp only [triples] at ht₁ ht₂; rw [mem_filter] at ht₁ ht₂
        obtain ⟨_, _, u₁, hf₁, he₁⟩ := ht₁; obtain ⟨_, _, u₂, hf₂, he₂⟩ := ht₂
        cases Sym2.eq_iff.mp (hf₁.symm.trans hf₂) with
        | inl h1 => exact absurd h1.1 hv
        | inr h2 =>
          have hu := h2.2; subst hu
          exact absurd (hgood_end he₁).2.2.2.2.symm (hgood_end he₂).2.2.1
  calc ∑ v : Fin n, 2 * (colorClosedNeighEdges C 0 v - (a 0) ^ 2)
      ≤ ∑ v : Fin n, 2 * #(good v) := Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_left 2 (hgood_lb v)
    _ = #triples := by
        rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ ↦ mem_univ _)]
        exact Finset.sum_congr rfl fun v _ ↦ (hfiber_v v).symm
    _ ≤ ∑ w : Fin n, #(open12 w) := htriples_rhs
    _ = ∑ w : Fin n, (colorOpenNeighEdges C 1 w + colorOpenNeighEdges C 2 w) :=
        Finset.sum_congr rfl fun w _ ↦ hopen12_card w

/-- **Theorem 4.1**: if `(a 0, a 1, a 2)` is a `3`-flip sequence, then
`a 2 < 2 * (a 0) ^ 2`. -/
theorem threeColour_bound {a : Fin 3 → ℕ} (ha : IsFlipSequence a) :
    a 2 < 2 * (a 0) ^ 2 := by
  by_contra hlt; push Not at hlt
  obtain ⟨n, G, C, _, _, _, hpos, hdeg, hclosed⟩ := ha
  have hdc := doubleCount_threeColour C a hpos hdeg
  have hex : ∃ v : Fin n, 2 * (colorClosedNeighEdges C 0 v - (a 0) ^ 2) ≤
      colorOpenNeighEdges C 1 v + colorOpenNeighEdges C 2 v := by
    by_contra hall; push Not at hall
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ hall v; omega
  obtain ⟨v, hv⟩ := hex
  have hc1 := colorClosedNeighEdges_eq_open_add_colorDeg C 1 v
  have hc2 := colorClosedNeighEdges_eq_open_add_colorDeg C 2 v
  rw [hdeg v 1] at hc1; rw [hdeg v 2] at hc2
  have hlt1 := hclosed v (by decide : (0 : Fin 3) < 1)
  have hlt2 := hclosed v (by decide : (0 : Fin 3) < 2)
  omega

end ThreeColourBound

section FactorAndBoxHelpers

private noncomputable def boxProdEdgeLabeling {V W K : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K) :
    (G □ H).EdgeLabeling K := by
  classical
  exact EdgeLabeling.mk
    (fun p q h ↦ if h1 : G.Adj p.1 q.1 then CG.get p.1 q.1 h1
      else CH.get p.2 q.2 ((boxProd_adj.mp h).resolve_left fun h' ↦ h1 h'.1).1)
    (fun p q h ↦ by
      by_cases h1 : G.Adj p.1 q.1
      · have h1' := h1.symm; simp only [dite_eq_left, h1, h1']
        exact EdgeLabeling.get_comm p.1 q.1 _
      · have h1' : ¬ G.Adj q.1 p.1 := fun h' ↦ h1 h'.symm
        rw [dite_eq_right h1, dite_eq_right h1']; exact EdgeLabeling.get_comm p.2 q.2 _)

private lemma labelGraph_boxProdEdgeLabeling {V W K : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K) (j : K) :
    (boxProdEdgeLabeling CG CH).labelGraph j = (CG.labelGraph j) □ (CH.labelGraph j) := by
  classical
  ext p q
  simp only [EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq, boxProdEdgeLabeling,
    EdgeLabeling.get_mk, boxProd_adj]
  refine ⟨fun ⟨h, hc⟩ ↦ ?_, ?_⟩
  · by_cases h1 : G.Adj p.1 q.1
    · rw [dite_eq_left h1] at hc
      exact Or.inl ⟨⟨h1, hc⟩, (boxProd_adj.mp h).elim (fun h' ↦ h'.2)
        fun h2 ↦ False.elim (G.loopless.irrefl p.1 (h2.2 ▸ h1))⟩
    · rw [dite_eq_right h1] at hc
      obtain ⟨h2, hp1⟩ := (boxProd_adj.mp h).resolve_left fun h' ↦ h1 h'.1
      exact Or.inr ⟨⟨h2, hc⟩, hp1⟩
  · rintro (⟨⟨h1, hc⟩, hp2⟩ | ⟨⟨h2, hc⟩, hp1⟩)
    · refine ⟨Or.inl ⟨h1, hp2⟩, ?_⟩; rw [dite_eq_left h1]; exact hc
    · have h1 : ¬ G.Adj p.1 q.1 := fun h' ↦ G.loopless.irrefl p.1 (hp1 ▸ h')
      refine ⟨Or.inr ⟨h2, hp1⟩, ?_⟩; rw [dite_eq_right h1]; exact hc

private lemma colorDeg_boxProdEdgeLabeling {V W K : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K)
    (j : K) (u : V) (v : W) :
    colorDeg (boxProdEdgeLabeling CG CH) j (u, v) = colorDeg CG j u + colorDeg CH j v := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype W
  rw [colorDeg_eq_degree, colorDeg_eq_degree, colorDeg_eq_degree,
    degree_congr (labelGraph_boxProdEdgeLabeling CG CH j) (u, v)]
  exact SimpleGraph.degree_boxProd (u, v)

private lemma colorClosedNeighEdges_boxProdEdgeLabeling {V W K : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K)
    (j : K) (u : V) (v : W) :
    colorClosedNeighEdges (boxProdEdgeLabeling CG CH) j (u, v) =
      colorClosedNeighEdges CG j u + colorClosedNeighEdges CH j v := by
  classical
  let L := ((CG.labelGraph j).edgeFinset.filter fun e ↦ ∀ x ∈ e, x = u ∨ G.Adj u x).image
    fun e ↦ e.map (fun x ↦ (x, v))
  let R := ((CH.labelGraph j).edgeFinset.filter fun e ↦ ∀ y ∈ e, y = v ∨ H.Adj v y).image
    fun e ↦ e.map (fun y ↦ (u, y))
  have hpart : (((CG.labelGraph j □ CH.labelGraph j).edgeFinset.filter
      fun e ↦ ∀ p ∈ e, p = (u, v) ∨ (G □ H).Adj (u, v) p)) = L ∪ R := by
    ext e; induction e using Sym2.inductionOn with
    | hf p q =>
      simp only [L, R, mem_filter, mem_edgeFinset, mem_union, mem_image,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq, boxProd_adj]
      constructor
      · rintro ⟨⟨⟨hG, hcG⟩, hp2⟩ | ⟨⟨hH, hcH⟩, hp1⟩, hp, hq⟩
        · have hpv : p.2 = v := by
            rcases hp with rfl | ⟨_, h⟩ | ⟨_, hpu⟩
            · rfl
            · exact h.symm
            · rcases hq with rfl | ⟨_, h⟩ | ⟨_, hqu⟩
              · exact hp2
              · exact hp2.trans h.symm
              · exact False.elim (hcG (hpu.symm.trans hqu))
          have hp1 : p.1 = u ∨ G.Adj u p.1 := by
            rcases hp with rfl | ⟨h, _⟩ | ⟨_, h⟩
            · exact Or.inl rfl
            · exact Or.inr h
            · exact Or.inl h.symm
          have hq1 : q.1 = u ∨ G.Adj u q.1 := by
            rcases hq with rfl | ⟨h, _⟩ | ⟨_, h⟩
            · exact Or.inl rfl
            · exact Or.inr h
            · exact Or.inl h.symm
          refine Or.inl ⟨s(p.1, q.1),
            ⟨⟨hG, hcG⟩, fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ hp1) (· ▸ hq1)⟩, ?_⟩
          simp only [Sym2.map_mk]; congr 1
          · exact Prod.ext rfl hpv.symm
          · exact Prod.ext rfl (hpv.symm.trans hp2)
        · have hpu : p.1 = u := by
            rcases hp with rfl | ⟨_, hpv⟩ | ⟨_, hup⟩
            · rfl
            · rcases hq with rfl | ⟨_, hqv⟩ | ⟨_, hqu⟩
              · exact hp1
              · exact False.elim (hcH (hpv.symm.trans hqv))
              · exact hp1.trans hqu.symm
            · exact hup.symm
          have hp2' : p.2 = v ∨ H.Adj v p.2 := by
            rcases hp with rfl | ⟨_, h⟩ | ⟨h, _⟩
            · exact Or.inl rfl
            · exact Or.inl h.symm
            · exact Or.inr h
          have hq2' : q.2 = v ∨ H.Adj v q.2 := by
            rcases hq with rfl | ⟨_, h⟩ | ⟨h, _⟩
            · exact Or.inl rfl
            · exact Or.inl h.symm
            · exact Or.inr h
          refine Or.inr ⟨s(p.2, q.2),
            ⟨⟨hH, hcH⟩, fun y hy ↦ (Sym2.mem_iff.mp hy).elim (· ▸ hp2') (· ▸ hq2')⟩, ?_⟩
          simp only [Sym2.map_mk]; congr 1
          · exact Prod.ext hpu.symm rfl
          · exact Prod.ext (hpu.symm.trans hp1) rfl
      · rintro (⟨e', he', heq⟩ | ⟨e', he', heq⟩)
        · induction e' using Sym2.inductionOn with
          | hf x y =>
            simp only [Sym2.map_mk, Sym2.eq_iff, Sym2.mem_iff, forall_eq_or_imp,
              forall_eq] at he' heq ⊢
            rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
            · exact ⟨Or.inl ⟨he'.1, rfl⟩,
                he'.2.1.imp (Prod.ext · rfl) (Or.inl ⟨·, rfl⟩),
                he'.2.2.imp (Prod.ext · rfl) (Or.inl ⟨·, rfl⟩)⟩
            · exact ⟨Or.inl ⟨he'.1.symm, rfl⟩,
                he'.2.2.imp (Prod.ext · rfl) (Or.inl ⟨·, rfl⟩),
                he'.2.1.imp (Prod.ext · rfl) (Or.inl ⟨·, rfl⟩)⟩
        · induction e' using Sym2.inductionOn with
          | hf x y =>
            simp only [Sym2.map_mk, Sym2.eq_iff, Sym2.mem_iff, forall_eq_or_imp,
              forall_eq] at he' heq ⊢
            rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
            · exact ⟨Or.inr ⟨he'.1, rfl⟩,
                he'.2.1.imp (Prod.ext rfl ·) (Or.inr ⟨·, rfl⟩),
                he'.2.2.imp (Prod.ext rfl ·) (Or.inr ⟨·, rfl⟩)⟩
            · exact ⟨Or.inr ⟨he'.1.symm, rfl⟩,
                he'.2.2.imp (Prod.ext rfl ·) (Or.inr ⟨·, rfl⟩),
                he'.2.1.imp (Prod.ext rfl ·) (Or.inr ⟨·, rfl⟩)⟩
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro e heL heR
    simp only [L, R, mem_image, mem_filter, mem_edgeFinset] at heL heR
    obtain ⟨e₁, ⟨he₁G, _⟩, rfl⟩ := heL; obtain ⟨e₂, _, heq⟩ := heR
    induction e₁ using Sym2.inductionOn with
    | hf x₁ y₁ =>
      induction e₂ using Sym2.inductionOn with
      | hf x₂ y₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ <;>
          exact G.loopless.irrefl u (CG.labelGraph_le he₁G)
  rw [colorClosedNeighEdges_def, colorClosedNeighEdges_def, colorClosedNeighEdges_def,
    card_edgeFinset_filter_congr (labelGraph_boxProdEdgeLabeling CG CH j) _ _ _ _ _]
  convert (congr_arg Finset.card hpart).trans
    ((card_union_of_disjoint hdisj).trans (congr_arg₂ (· + ·)
      (card_image_of_injective _ (Sym2.map.injective fun _ _ h ↦ (Prod.mk.inj h).1))
      (card_image_of_injective _ (Sym2.map.injective fun _ _ h ↦ (Prod.mk.inj h).2))))

private def constEdgeLabeling {V K : Type*} (G : SimpleGraph V) (c : K) : G.EdgeLabeling K :=
  EdgeLabeling.mk (fun _ _ _ ↦ c) (fun _ _ _ ↦ rfl)

private lemma labelGraph_constEdgeLabeling {V K : Type*} [DecidableEq K]
    (G : SimpleGraph V) (c j : K) :
    (constEdgeLabeling G c).labelGraph j = if c = j then G else ⊥ := by
  ext x y; simp only [constEdgeLabeling, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq,
    EdgeLabeling.get_mk]; split_ifs with h <;> simp [h]

private lemma colorDeg_constEdgeLabeling {V K : Type*} [Fintype V] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c j : K) (v : V) :
    colorDeg (constEdgeLabeling G c) j v = if c = j then G.degree v else 0 := by
  classical
  split_ifs with h
  · rw [colorDeg_eq_degree]
    exact degree_congr (H₂ := G) ((labelGraph_constEdgeLabeling G c j).trans (by simp [h])) v
  · rw [colorDeg_eq_degree]
    exact (degree_congr (H₂ := ⊥)
      ((labelGraph_constEdgeLabeling G c j).trans (by simp [h])) v).trans
      (SimpleGraph.bot_degree v)

private lemma colorClosedNeighEdges_constEdgeLabeling {V K : Type*} [Fintype V] [DecidableEq K]
    (G : SimpleGraph V) (c j : K) (v : V) :
    colorClosedNeighEdges (constEdgeLabeling G c) j v =
      if c = j then closedNeighEdgeCount G v else 0 := by
  classical
  split_ifs with hcj
  · subst hcj; simpa [constEdgeLabeling] using colorClosedNeighEdges_const G c v
  · rw [colorClosedNeighEdges_def]; simp only [card_eq_zero, filter_eq_empty_iff]
    intro e he; induction e using Sym2.inductionOn with
    | hf x y =>
      have he' : ((constEdgeLabeling G c).labelGraph j).Adj x y := by
        simpa [mem_edgeFinset] using he
      rw [EdgeLabeling.labelGraph_adj] at he'; exact absurd he'.2 hcj

private lemma closedNeighEdgeCount_top {m : ℕ} (v : Fin m) :
    closedNeighEdgeCount (⊤ : SimpleGraph (Fin m)) v = Nat.choose m 2 := by
  classical
  have hfilter : ((⊤ : SimpleGraph (Fin m)).edgeFinset.filter
      fun e ↦ ∀ w ∈ e, w = v ∨ (⊤ : SimpleGraph (Fin m)).Adj v w) =
      (⊤ : SimpleGraph (Fin m)).edgeFinset := by
    ext e; induction e using Sym2.inductionOn with
    | hf x y =>
      simp only [mem_filter, mem_edgeFinset, top_adj, Sym2.mem_iff, forall_eq_or_imp,
        forall_eq, and_iff_left_iff_imp]
      intro _; by_cases hxv : x = v <;> by_cases hyv : y = v <;> simp [hxv, hyv, Ne.symm]
  have h1 : closedNeighEdgeCount (⊤ : SimpleGraph (Fin m)) v =
      #((⊤ : SimpleGraph (Fin m)).edgeFinset.filter
        fun e ↦ ∀ w ∈ e, w = v ∨ (⊤ : SimpleGraph (Fin m)).Adj v w) := by
    rw [closedNeighEdgeCount_def]; exact card_edgeFinset_filter_congr rfl _ _ _ _ _
  rw [h1, hfilter, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma card_fin_list_eq_count {α : Type*} [DecidableEq α] (l : List α) (c : α) :
    #(Finset.univ.filter fun i : Fin l.length ↦ l[i.val] = c) = l.count c := by
  induction l with
  | nil => simp
  | cons head tail ih =>
    rw [Fin.univ_succ, Finset.filter_cons, List.count_cons]
    have hmap : ∀ c', #((Finset.univ.map ⟨Fin.succ, Fin.succ_injective tail.length⟩).filter
        fun i : Fin (tail.length + 1) ↦ (head :: tail)[i.val] = c') =
        #(Finset.univ.filter fun i : Fin tail.length ↦ tail[i.val] = c') := fun c' ↦ by
      symm
      refine Finset.card_bij (fun (j : Fin tail.length) _ ↦ j.succ)
        (fun j hj ↦ mem_filter.mpr
          ⟨mem_map.mpr ⟨j, mem_univ _, rfl⟩, by simpa using (mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (fun i hi ↦ ?_)
      obtain ⟨j, _, rfl⟩ := mem_map.mp (mem_filter.mp hi).1
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hi).2⟩, rfl⟩
    by_cases hhc : head = c
    · subst hhc
      simp only [Fin.val_zero, List.getElem_cons_zero, ↓reduceIte, beq_self_eq_true, card_cons]
      convert congrArg (· + 1) ((hmap head).trans ih) using 1
    · simp only [Fin.val_zero, List.getElem_cons_zero, hhc, ↓reduceIte, beq_iff_eq, add_zero]
      convert (hmap c).trans ih

private noncomputable def factorListEdgeLabeling {V K : Type*}
    {G : SimpleGraph V} {M : ℕ} {F : Fin M → SimpleGraph V}
    (hF : G.IsKFactorization 1 F) (l : List K) (hl : l.length = M) :
    G.EdgeLabeling K := by
  classical
  exact EdgeLabeling.mk
    (fun x y h ↦ l[(hF.exists_mem_edgeSet ⟨s(x, y), h⟩).choose.val]'(hl ▸
      (hF.exists_mem_edgeSet ⟨s(x, y), h⟩).choose.isLt))
    (fun x y h ↦ by
      congr 2
      have he : (⟨s(x, y), h⟩ : G.edgeSet) = ⟨s(y, x), h.symm⟩ := Subtype.ext Sym2.eq_swap
      exact congrArg (fun e : G.edgeSet ↦ (hF.exists_mem_edgeSet e).choose) he.symm)

private lemma colorDeg_factorListEdgeLabeling {V K : Type*} [Finite V] [DecidableEq K]
    {G : SimpleGraph V} {M : ℕ} {F : Fin M → SimpleGraph V}
    (hF : G.IsKFactorization 1 F) (l : List K) (hl : l.length = M) (v : V) (c : K) :
    colorDeg (factorListEdgeLabeling hF l hl) c v = l.count c := by
  classical
  cases nonempty_fintype V
  let col : Fin M → K := fun r ↦ l[r.val]'(hl ▸ r.isLt)
  rw [colorDeg_eq_degree, ← card_neighborFinset_eq_degree]
  have hfin : ((factorListEdgeLabeling hF l hl).labelGraph c).neighborFinset v =
      (Finset.univ.filter fun r : Fin M ↦ col r = c).biUnion fun r ↦ (F r).neighborFinset v := by
    ext w; rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj]
    simp only [factorListEdgeLabeling, mem_biUnion, mem_filter, mem_univ, true_and,
      mem_neighborFinset, col]
    refine ⟨fun ⟨hvw, hcol⟩ ↦ ⟨_, hcol, (hF.exists_mem_edgeSet ⟨s(v, w), hvw⟩).choose_spec⟩, ?_⟩
    rintro ⟨r, hrc, hr⟩
    have hvw : G.Adj v w := (hF.isKFactor r).le hr
    have hr₀ : (F (hF.exists_mem_edgeSet ⟨s(v, w), hvw⟩).choose).Adj v w :=
      (hF.exists_mem_edgeSet ⟨s(v, w), hvw⟩).choose_spec
    have hreq : (hF.exists_mem_edgeSet ⟨s(v, w), hvw⟩).choose = r := by
      by_contra hne
      exact SimpleGraph.disjoint_left.mp (hF.pairwise_disjoint hne) v w hr₀ hr
    refine ⟨hvw, ?_⟩; change l[(hF.exists_mem_edgeSet ⟨s(v, w), hvw⟩).choose.val]'_ = c
    rw [← hrc]; congr 1; exact congrArg Fin.val hreq
  have hdisj : ((Finset.univ.filter fun r : Fin M ↦ col r = c) : Set (Fin M)).Pairwise
      fun r₁ r₂ ↦ Disjoint ((F r₁).neighborFinset v) ((F r₂).neighborFinset v) :=
    fun r₁ _ r₂ _ hne ↦
      disjoint_neighborFinset_of_disjoint (F r₁) (F r₂) v (hF.pairwise_disjoint hne)
  rw [hfin, card_biUnion hdisj,
    Finset.sum_congr rfl fun r _ ↦ (card_neighborFinset_eq_degree _ _).trans
      ((hF.isKFactor r).degree_eq v),
    Finset.sum_const, smul_eq_mul, mul_one, ← card_fin_list_eq_count l c]
  let e : Fin M ≃ Fin l.length := finCongr hl.symm
  exact Finset.card_bij (fun r _ ↦ e r) (fun r hr ↦ by simpa [e, col] using hr)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun i hi ↦ ⟨e.symm i, by simpa [e, col] using hi, e.apply_symm_apply i⟩)

private lemma isKFactorization_completeBipartite {m : ℕ} (hm : 0 < m) :
    (completeBipartiteGraph (Fin m) (Fin m)).IsKFactorization 1
      (fun s : Fin m ↦
        { Adj := fun u v ↦ match u, v with
            | Sum.inl x, Sum.inr y => y - x = s
            | Sum.inr y, Sum.inl x => y - x = s
            | _, _ => False
          symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
          loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ }) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨fun s ↦ ⟨fun u v h ↦ by cases u <;> cases v <;> simp at h ⊢, fun u ↦ ?_⟩,
    fun s₁ s₂ hne ↦ ?_, ?_⟩
  · rw [SimpleGraph.encard_neighborSet, Nat.cast_inj,
      ← card_neighborFinset_eq_degree, Finset.card_eq_one]
    cases u with
    | inl x =>
      refine ⟨Sum.inr (x + s), ?_⟩; ext v; cases v with
      | inl y => simp
      | inr y =>
        simp only [mem_neighborFinset, mem_singleton, Sum.inr.injEq]
        exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
    | inr y =>
      refine ⟨Sum.inl (y - s), ?_⟩; ext v; cases v with
      | inl x =>
        simp only [mem_neighborFinset, mem_singleton, Sum.inl.injEq]
        exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
      | inr x => simp
  · dsimp only; rw [SimpleGraph.disjoint_left]; intro u v h1 h2
    cases u <;> cases v <;> simp only at h1 h2
    all_goals exact absurd (h1.symm.trans h2) hne
  · ext u v; rw [iSup_adj]; cases u <;> cases v <;> simp

end FactorAndBoxHelpers

section ThreeColourConstruction

private lemma colorClosedNeighEdges_eq_zero_of_labelGraph_eq_bot {V K : Type*} [Fintype V]
    {G : SimpleGraph V} (C : G.EdgeLabeling K) (k : K)
    (h : C.labelGraph k = ⊥) (v : V) : colorClosedNeighEdges C k v = 0 := by
  classical
  rw [colorClosedNeighEdges_def]; simp only [card_eq_zero, filter_eq_empty_iff]
  intro e he _
  have hmem : e ∈ (C.labelGraph k).edgeSet := Set.mem_toFinset.mp he
  rw [h, SimpleGraph.edgeSet_bot] at hmem; exact hmem

/-- **Proposition 4.2(i)**: if `a 0 < a 1 < a 2` and `H`
admits an `(a 1, a 2)`-flip colouring `CH` with `e_1[v] < Nat.choose (a 0 + 1) 2` for every
vertex `v`, then `(a 0, a 1, a 2)` is a `3`-flip sequence (realized by `H □ K_{a_0 + 1}`). -/
theorem threeColour_construction_i {W : Type*} [Fintype W] {H : SimpleGraph W}
    {a : Fin 3 → ℕ} (ha01 : a 0 < a 1) (ha12 : a 1 < a 2)
    {CH : H.EdgeLabeling (Fin 2)} (hCH : IsSeqFlipColoring ![a 1, a 2] H CH)
    (hbound : ∀ v : W, colorClosedNeighEdges CH 0 v < Nat.choose (a 0 + 1) 2) :
    IsFlipSequence a := by
  let CH' : H.EdgeLabeling (Fin 3) := CH.compRight Fin.succ
  have hlg_0 : CH'.labelGraph 0 = ⊥ := by ext x y; simp [CH', EdgeLabeling.labelGraph_adj]
  have hc0 : ∀ w, colorClosedNeighEdges CH' 0 w = 0 :=
    colorClosedNeighEdges_eq_zero_of_labelGraph_eq_bot CH' 0 hlg_0
  classical
  obtain ⟨_, ⟨w₀⟩, _, _, hdegH, hclosedH⟩ := hCH
  have ha0_pos : 0 < a 0 := by
    by_contra h0; have hb := hbound w₀; rw [show a 0 = 0 by omega] at hb; simp at hb
  let C := boxProdEdgeLabeling CH' (constEdgeLabeling (⊤ : SimpleGraph (Fin (a 0 + 1))) 0)
  have hlg_succ : ∀ j : Fin 2, CH'.labelGraph j.succ = CH.labelGraph j := fun j ↦ by
    ext x y; simp [CH', EdgeLabeling.labelGraph_adj]
  refine IsSeqFlipGraph.isFlipSequence ⟨C, by decide, ⟨(w₀, 0)⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  · intro j; fin_cases j <;> simp <;> omega
  · intro ⟨w, x⟩ j
    rw [colorDeg_boxProdEdgeLabeling, colorDeg_constEdgeLabeling]
    fin_cases j
    · have h0 : colorDeg CH' 0 w = 0 := by
        rw [colorDeg_eq_degree, ← card_neighborFinset_eq_degree, card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro z hz; rw [mem_neighborFinset, hlg_0] at hz; exact hz
      simp [h0]
    · have h1 : colorDeg CH' 1 w = a 1 := by
        rw [colorDeg_eq_degree,
          degree_congr (show CH'.labelGraph 1 = CH.labelGraph 0 from hlg_succ 0) w,
          ← colorDeg_eq_degree, hdegH w 0]; rfl
      simp [h1]
    · have h2 : colorDeg CH' 2 w = a 2 := by
        rw [colorDeg_eq_degree,
          degree_congr (show CH'.labelGraph 2 = CH.labelGraph 1 from hlg_succ 1) w,
          ← colorDeg_eq_degree, hdegH w 1]; rfl
      simp [h2]
  · intro ⟨w, x⟩ i j hij
    rw [colorClosedNeighEdges_boxProdEdgeLabeling, colorClosedNeighEdges_boxProdEdgeLabeling,
      colorClosedNeighEdges_constEdgeLabeling, colorClosedNeighEdges_constEdgeLabeling,
      closedNeighEdgeCount_top]
    have hc1 : colorClosedNeighEdges CH' 1 w = colorClosedNeighEdges CH 0 w := by
      rw [colorClosedNeighEdges_def, colorClosedNeighEdges_def]
      exact card_edgeFinset_filter_congr (show CH'.labelGraph 1 = CH.labelGraph 0 from hlg_succ 0)
        _ _ _ _ _
    have hc2 : colorClosedNeighEdges CH' 2 w = colorClosedNeighEdges CH 1 w := by
      rw [colorClosedNeighEdges_def, colorClosedNeighEdges_def]
      exact card_edgeFinset_filter_congr (show CH'.labelGraph 2 = CH.labelGraph 1 from hlg_succ 1)
        _ _ _ _ _
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.mk_one, Fin.isValue, zero_ne_one, ↓reduceIte, add_zero, Fin.zero_eta,
        gt_iff_lt, Fin.reduceFinMk, Fin.reduceEq] at hij ⊢ <;>
      try omega
    · rw [hc0, hc1]; simp only [zero_add]; exact hbound w
    · rw [hc0, hc2]; simp only [zero_add]
      exact (hclosedH w (by decide : (0 : Fin 2) < 1)).trans (hbound w)
    · rw [hc1, hc2]; exact hclosedH w (by decide : (0 : Fin 2) < 1)

/-- **Proposition 4.2(ii)**: if `H₀, H₁, H₂` are
`a 0, a 1, a 2`-regular graphs on nonempty finite vertex sets with `a 0 < a 1 < a 2` and
`max_u e_{H_{i+1}}[u] < min_v e_{H_i}[v]` for `i ∈ {0, 1}`, then `(a 0, a 1, a 2)` is a
`3`-flip sequence (realized by `(H₀ □ H₁) □ H₂`). -/
theorem threeColour_construction_ii {V₀ V₁ V₂ : Type*} [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [Nonempty V₀] [Nonempty V₁] [Nonempty V₂]
    {H₀ : SimpleGraph V₀} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {a : Fin 3 → ℕ} (ha01 : a 0 < a 1) (ha12 : a 1 < a 2)
    (hreg₀ : ∀ v : V₀, (H₀.neighborSet v).ncard = a 0)
    (hreg₁ : ∀ v : V₁, (H₁.neighborSet v).ncard = a 1)
    (hreg₂ : ∀ v : V₂, (H₂.neighborSet v).ncard = a 2)
    (hgap₀₁ : ∀ (u : V₁) (v : V₀), closedNeighEdgeCount H₁ u < closedNeighEdgeCount H₀ v)
    (hgap₁₂ : ∀ (u : V₂) (v : V₁), closedNeighEdgeCount H₂ u < closedNeighEdgeCount H₁ v) :
    IsFlipSequence a := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V₀›; obtain ⟨v₁⟩ := ‹Nonempty V₁›; obtain ⟨v₂⟩ := ‹Nonempty V₂›
  have ha0_pos : 0 < a 0 := by
    by_contra h0
    have hdeg0 : H₀.degree v₀ = 0 := by rw [← H₀.ncard_neighborSet v₀, hreg₀ v₀]; omega
    have hc0 : closedNeighEdgeCount H₀ v₀ = 0 := by
      rw [closedNeighEdgeCount_eq_open_add_degree, hdeg0, add_zero, openNeighEdgeCount_def,
        card_eq_zero, filter_eq_empty_iff]
      intro e he; induction e using Sym2.inductionOn with
      | hf x y =>
        intro h
        have hmem : x ∈ H₀.neighborFinset v₀ := by
          simpa [mem_neighborFinset] using h x (Sym2.mem_mk_left x y)
        have hemp : H₀.neighborFinset v₀ = ∅ :=
          card_eq_zero.mp (by rw [card_neighborFinset_eq_degree, hdeg0])
        rw [hemp] at hmem; exact notMem_empty x hmem
    have := hgap₀₁ v₁ v₀; omega
  let C := boxProdEdgeLabeling
    (boxProdEdgeLabeling (constEdgeLabeling H₀ (0 : Fin 3)) (constEdgeLabeling H₁ (1 : Fin 3)))
    (constEdgeLabeling H₂ (2 : Fin 3))
  refine IsSeqFlipGraph.isFlipSequence ⟨C, by decide, ⟨((v₀, v₁), v₂)⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  · intro j; fin_cases j <;> simp <;> omega
  · intro ⟨⟨u₀, u₁⟩, u₂⟩ j
    rw [colorDeg_boxProdEdgeLabeling, colorDeg_boxProdEdgeLabeling, colorDeg_constEdgeLabeling,
      colorDeg_constEdgeLabeling, colorDeg_constEdgeLabeling, ← H₀.ncard_neighborSet u₀,
      hreg₀ u₀, ← H₁.ncard_neighborSet u₁, hreg₁ u₁, ← H₂.ncard_neighborSet u₂, hreg₂ u₂]
    fin_cases j <;> simp
  · intro ⟨⟨u₀, u₁⟩, u₂⟩ i j hij
    simp only [C, colorClosedNeighEdges_boxProdEdgeLabeling,
      colorClosedNeighEdges_constEdgeLabeling]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | refine ?_
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero,
        zero_add]; exact hgap₀₁ u₁ u₀
    · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero,
        zero_add]; exact (hgap₁₂ u₂ u₁).trans (hgap₀₁ u₁ u₀)
    · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero,
        zero_add]; exact hgap₁₂ u₂ u₁

private lemma colorOpenNeighEdges_bipartite {V W K : Type*} [Fintype V] [Fintype W]
    (C : (completeBipartiteGraph V W).EdgeLabeling K) (j : K) (u : V ⊕ W) :
    colorOpenNeighEdges C j u = 0 := by
  classical
  rw [colorOpenNeighEdges_def]; simp only [card_eq_zero, filter_eq_empty_iff]
  intro e; induction e using Sym2.inductionOn with
  | hf x y =>
    simp only [mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp, forall_eq, not_and]
    intro hxy hux huy; have hadj := C.labelGraph_le hxy
    cases u <;> cases x <;> cases y <;> simp at hadj hux huy

private lemma exists_rSubOne_r_flipGraph {r : ℕ} (hr : 4 ≤ r) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (CH : H.EdgeLabeling (Fin 2)),
      IsSeqFlipColoring ![r - 1, r] H CH ∧
        ∀ v : W, colorClosedNeighEdges CH 0 v = r + 2 := by
  classical
  let m := 2 * r - 4; have hm : 0 < m := by omega
  let l : List (Fin 2) := List.replicate (r - 4) 0 ++ List.replicate r 1
  have hl : l.length = m := by simp [l, m]; omega
  let CB := factorListEdgeLabeling (isKFactorization_completeBipartite hm) l hl
  have hdegCB0 : ∀ u, colorDeg CB 0 u = r - 4 := fun u ↦ by
    rw [colorDeg_factorListEdgeLabeling]; simp [l, List.count_replicate]
  have hdegCB1 : ∀ u, colorDeg CB 1 u = r := fun u ↦ by
    rw [colorDeg_factorListEdgeLabeling]; simp [l, List.count_replicate]
  let C := boxProdEdgeLabeling CB (constEdgeLabeling (⊤ : SimpleGraph (Fin 4)) 0)
  refine ⟨(Fin m ⊕ Fin m) × Fin 4, inferInstance,
    completeBipartiteGraph (Fin m) (Fin m) □ (⊤ : SimpleGraph (Fin 4)), C,
    ⟨by decide, ⟨(Sum.inl ⟨0, hm⟩, 0)⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; omega
  · intro j; fin_cases j <;> simp <;> omega
  · intro ⟨u, x⟩ j
    rw [colorDeg_boxProdEdgeLabeling, colorDeg_constEdgeLabeling (c := (0 : Fin 2))]
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, hdegCB0 u, Matrix.cons_val_zero]
      have htop4 : (⊤ : SimpleGraph (Fin 4)).degree x = 3 := by
        rw [← card_neighborFinset_eq_degree]
        have heq : (⊤ : SimpleGraph (Fin 4)).neighborFinset x = Finset.univ.erase x := by
          ext y; simp [ne_comm]
        rw [heq, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
      have htop4' : r - 4 + (⊤ : SimpleGraph (Fin 4)).degree x = r - 1 := by
        convert congrArg (fun d ↦ r - 4 + d) htop4 using 2; omega
      convert htop4' using 3
    · simp [hdegCB1 u]
  · intro ⟨u, x⟩ i j hij
    rw [colorClosedNeighEdges_boxProdEdgeLabeling, colorClosedNeighEdges_boxProdEdgeLabeling,
      colorClosedNeighEdges_constEdgeLabeling, colorClosedNeighEdges_constEdgeLabeling,
      closedNeighEdgeCount_top, colorClosedNeighEdges_eq_open_add_colorDeg,
      colorClosedNeighEdges_eq_open_add_colorDeg, colorOpenNeighEdges_bipartite,
      colorOpenNeighEdges_bipartite]
    fin_cases i <;> fin_cases j <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue, zero_add,
        zero_ne_one, ↓reduceIte, add_zero, Fin.zero_eta] at hij ⊢ <;>
      try omega
    rw [hdegCB0 u, hdegCB1 u]; norm_num [Nat.choose]; omega
  · intro ⟨u, x⟩
    rw [colorClosedNeighEdges_boxProdEdgeLabeling, colorClosedNeighEdges_constEdgeLabeling,
      closedNeighEdgeCount_top, colorClosedNeighEdges_eq_open_add_colorDeg,
      colorOpenNeighEdges_bipartite, hdegCB0 u]
    norm_num [Nat.choose]; omega

/-- Quadratic-gap `3`-flip sequence family (`section4.tex`, lines 40–42): using the
`(r - 1, r)`-flip graph `K_{2r - 4, 2r - 4} □ K_4` (which has `e_0[v] = r + 2` and
`e_1[v] = r`), whenever `4 ≤ r`, `a₁ < r - 1`, and `r + 2 < Nat.choose (a₁ + 1) 2`,
`![a₁, r - 1, r]` is a `3`-flip sequence. -/
theorem exists_threeColour_quadraticGap {r a₁ : ℕ} (hr : 4 ≤ r) (ha₁ : a₁ < r - 1)
    (hbound : r + 2 < Nat.choose (a₁ + 1) 2) :
    IsFlipSequence ![a₁, r - 1, r] := by
  obtain ⟨W, _, H, CH, hCH, he₀⟩ := exists_rSubOne_r_flipGraph hr
  exact threeColour_construction_i ha₁ (by simp; omega) hCH fun v ↦ (he₀ v).symm ▸ hbound

/-- Explicit `a₁ = ⌈√(2r)⌉` instantiation (`section4.tex`, line 41): for every `r ≥ 9`,
`(⌈√(2r)⌉, r - 1, r)` is a `3`-flip sequence, showing Theorem 4.1 is tight up to a constant
factor. -/
theorem exists_threeColour_quadraticGap_ceil_sqrt {r : ℕ} (hr : 9 ≤ r) :
    IsFlipSequence ![Nat.ceil (Real.sqrt (2 * (r : ℝ))), r - 1, r] := by
  let a₁ := Nat.ceil (Real.sqrt (2 * (r : ℝ)))
  have h2r_nonneg : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
  have hsq_ge : 2 * (r : ℝ) ≤ (a₁ : ℝ) ^ 2 := by
    calc 2 * (r : ℝ) = Real.sqrt (2 * (r : ℝ)) ^ 2 := (Real.sq_sqrt h2r_nonneg).symm
      _ ≤ (a₁ : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2
  have h2r_le : 2 * r ≤ a₁ ^ 2 := by exact_mod_cast hsq_ge
  have ha₁_ge5 : 5 ≤ a₁ := by by_contra hlt5; nlinarith
  have hbound : r + 2 < Nat.choose (a₁ + 1) 2 := by
    have h2c : Nat.choose (a₁ + 1) 2 * 2 = (a₁ + 1) * a₁ := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (a₁ + 1)).two_dvd
    have hmul : 2 * r + 5 ≤ (a₁ + 1) * a₁ := by
      zify; linarith [show (a₁ : ℤ) ^ 2 + a₁ = (a₁ + 1) * a₁ by ring]
    omega
  have ha₁_lt : a₁ < r - 1 := by
    have hpos : (0 : ℝ) < Real.sqrt (2 * (r : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hlt_sub : (a₁ : ℝ) - 1 < Real.sqrt (2 * (r : ℝ)) := by
      linarith [Nat.ceil_lt_add_one hpos.le]
    have hsub_nonneg : (0 : ℝ) ≤ (a₁ : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁_ge5
      linarith
    have hsq_lt : ((a₁ : ℝ) - 1) ^ 2 < 2 * (r : ℝ) := by
      calc ((a₁ : ℝ) - 1) ^ 2 < Real.sqrt (2 * (r : ℝ)) ^ 2 :=
            pow_lt_pow_left₀ hlt_sub hsub_nonneg (by decide)
        _ = 2 * (r : ℝ) := Real.sq_sqrt h2r_nonneg
    have hsq_lt_nat : (a₁ - 1) ^ 2 < 2 * r := by
      have : (((a₁ - 1 : ℕ) : ℝ)) ^ 2 < 2 * (r : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hsq_lt
      exact_mod_cast this
    have hr_quad : 2 * r ≤ (r - 2) ^ 2 := by zify [show 2 ≤ r by omega]; nlinarith
    have hsub_lt : a₁ - 1 < r - 2 := by nlinarith
    omega
  exact exists_threeColour_quadraticGap (by omega) ha₁_lt hbound

end ThreeColourConstruction

section StrongProductColoring

/-- **Definition 4.3 (`section4.tex`, lines 54–55)**: inherited edge-colouring
`strongProdEdgeLabeling CG CH : (G ⊠ H).EdgeLabeling K` on the strong product `G ⊠ H`.
An edge `{(u, v), (u', v')}` inherits `CH` on `{v, v'}` when `u = u'`, and `CG` on
`{u, u'}` when `u ≠ u'`. -/
noncomputable def strongProdEdgeLabeling {V W K : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K) :
    (G ⊠ H).EdgeLabeling K := by
  classical
  let f : ∀ p q : V × W, (G ⊠ H).Adj p q → K := fun p q h ↦
    if h1 : p.1 = q.1 then
      CH.get p.2 q.2 ((strongProd_adj_iff_three_cases.mp h).elim (fun h' ↦ h'.2)
        fun h' ↦ h'.elim (fun h2 ↦ False.elim (G.loopless.irrefl p.1 (h1 ▸ h2.2))) (fun h3 ↦ h3.2))
    else
      CG.get p.1 q.1 ((strongProd_adj.mp h).2.1.resolve_left h1)
  exact EdgeLabeling.mk f (fun p q h ↦ by
    dsimp only [f]; split_ifs with h1 h2 h2
    · have hH : H.Adj q.2 p.2 := (strongProd_adj_iff_three_cases.mp h.symm).elim (fun h' ↦ h'.2)
        fun h' ↦ h'.elim (fun h3 ↦ False.elim (G.loopless.irrefl q.1 (h1 ▸ h3.2))) (fun h3 ↦ h3.2)
      exact CH.get_comm p.2 q.2 hH
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · have hG : G.Adj q.1 p.1 := (strongProd_adj.mp h.symm).2.1.resolve_left (Ne.symm h2)
      exact CG.get_comm p.1 q.1 hG)

@[simp]
theorem strongProdEdgeLabeling_get_of_fst_eq {V W K : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K)
    {p q : V × W} (h : (G ⊠ H).Adj p q) (h1 : p.1 = q.1) (hH : H.Adj p.2 q.2) :
    (strongProdEdgeLabeling CG CH).get p q h = CH.get p.2 q.2 hH := by
  classical
  simp only [strongProdEdgeLabeling, EdgeLabeling.get_mk, dite_eq_left h1]

@[simp]
theorem strongProdEdgeLabeling_get_of_fst_ne {V W K : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K)
    {p q : V × W} (h : (G ⊠ H).Adj p q) (h1 : p.1 ≠ q.1) (hG : G.Adj p.1 q.1) :
    (strongProdEdgeLabeling CG CH).get p q h = CG.get p.1 q.1 hG := by
  classical
  simp only [strongProdEdgeLabeling, EdgeLabeling.get_mk, dite_eq_right h1]

/-- **Degree formula on strong products (`section4.tex`, line 87)**: for any finite graphs
`G, H`, the colour-`j` degree of `(u, v)` under `strongProdEdgeLabeling CG CH` is
`deg_j^H(v) + |N_H[v]| * deg_j^G(u)`. -/
theorem colorDeg_strongProdEdgeLabeling {V W K : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (CG : G.EdgeLabeling K) (CH : H.EdgeLabeling K)
    (j : K) (u : V) (v : W) :
    colorDeg (strongProdEdgeLabeling CG CH) j (u, v) =
      colorDeg CH j v + (H.closedNeighborSet v).ncard * colorDeg CG j u := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype W
  let C := strongProdEdgeLabeling CG CH
  let nhH : Finset W := Finset.univ.filter fun w ↦ w = v ∨ H.Adj v w
  have hnhH_card : #nhH = (H.closedNeighborSet v).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [nhH, mem_closedNeighborSet, eq_comm]
  let S_same : Finset (V × W) := ({u} : Finset V) ×ˢ ((CH.labelGraph j).neighborFinset v)
  let S_diff : Finset (V × W) := ((CG.labelGraph j).neighborFinset u) ×ˢ nhH
  have hpart : (C.labelGraph j).neighborFinset (u, v) = S_same ∪ S_diff := by
    ext ⟨u', v'⟩
    simp only [mem_neighborFinset, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq, C, S_same,
      S_diff, nhH, mem_union, mem_product, mem_singleton, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hcol⟩
      by_cases hu : u = u'
      · subst u'; have hH : H.Adj v v' := PaperLib.SimpleGraph.strongProd_adj_right.mp hadj
        rw [strongProdEdgeLabeling_get_of_fst_eq CG CH hadj rfl hH] at hcol
        exact Or.inl ⟨rfl, hH, hcol⟩
      · have hG : G.Adj u u' := (strongProd_adj.mp hadj).2.1.resolve_left hu
        rw [strongProdEdgeLabeling_get_of_fst_ne CG CH hadj hu hG] at hcol
        exact Or.inr ⟨⟨hG, hcol⟩, ((strongProd_adj.mp hadj).2.2).imp Eq.symm id⟩
    · rintro (⟨hu', hH, hcol⟩ | ⟨⟨hG, hcol⟩, hv'⟩)
      · subst u'
        have hadj : (G ⊠ H).Adj (u, v) (u, v') :=
          PaperLib.SimpleGraph.strongProd_adj_right.mpr hH
        exact ⟨hadj, (strongProdEdgeLabeling_get_of_fst_eq CG CH hadj rfl hH).trans hcol⟩
      · have hu : u ≠ u' := hG.ne
        have hadj : (G ⊠ H).Adj (u, v) (u', v') :=
          ⟨fun h ↦ hu (congrArg Prod.fst h), Or.inr hG, hv'.imp Eq.symm id⟩
        exact ⟨hadj, (strongProdEdgeLabeling_get_of_fst_ne CG CH hadj hu hG).trans hcol⟩
  have hdisj : Disjoint S_same S_diff := by
    rw [Finset.disjoint_left]; intro ⟨u', v'⟩ hp1 hp2
    simp only [S_same, S_diff, mem_product, mem_singleton, mem_neighborFinset,
      EdgeLabeling.labelGraph_adj] at hp1 hp2
    exact G.loopless.irrefl u (hp1.1 ▸ hp2.1.1)
  rw [colorDeg_eq_degree, ← card_neighborFinset_eq_degree, hpart,
    card_union_of_disjoint hdisj, card_product, card_product, card_singleton, one_mul,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, ← colorDeg_eq_degree,
    ← colorDeg_eq_degree, hnhH_card, mul_comm]

/-- Specialisation of `colorDeg_strongProdEdgeLabeling` when `H = ⊤` (`K_{|W|}`):
`deg_j((u, v)) = deg_j^H(v) + |W| * deg_j^G(u)`. -/
theorem colorDeg_strongProdEdgeLabeling_top {V W K : Type*} [Finite V] [Fintype W]
    {G : SimpleGraph V} (CG : G.EdgeLabeling K) (CH : TopEdgeLabeling W K)
    (j : K) (u : V) (v : W) :
    colorDeg (strongProdEdgeLabeling CG CH) j (u, v) =
      colorDeg CH j v + Fintype.card W * colorDeg CG j u := by
  rw [colorDeg_strongProdEdgeLabeling]
  have huniv : (⊤ : SimpleGraph W).closedNeighborSet v = Set.univ := by ext w; simp
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **Closed-neighbourhood formula on `G ⊠ K_{|W|}` for bipartite `G` (`section4.tex`,
lines 96–107)**: when `G` is bipartite and `H = ⊤`, every vertex `(u, v)` satisfies
`e_j[(u, v)] = (deg_G(u) + 1) * e_j^H[v] + deg_j^G(u) * |W|^2`. -/
theorem colorClosedNeighEdges_strongProdEdgeLabeling_of_isBipartite_top
    {V W K : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) (CG : G.EdgeLabeling K) (CH : TopEdgeLabeling W K)
    (j : K) (u : V) (v : W) :
    colorClosedNeighEdges (strongProdEdgeLabeling CG CH) j (u, v) =
      (G.degree u + 1) * colorClosedNeighEdges CH j v +
        colorDeg CG j u * (Fintype.card W) ^ 2 := by
  classical
  have hCH_closed : colorClosedNeighEdges CH j v = #(CH.labelGraph j).edgeFinset := by
    have h1 : #(CH.labelGraph j).edgeFinset =
        #((CH.labelGraph j).edgeFinset.filter fun _ ↦ True) := by rw [Finset.filter_true]
    rw [h1, colorClosedNeighEdges_def, card_edgeFinset_filter_congr rfl _ _ _ _ _]
    refine Finset.card_bij (fun f _ ↦ f) (fun f hf ↦ mem_filter.mpr ⟨(mem_filter.mp hf).1, trivial⟩)
      (fun _ _ _ _ h ↦ h) (fun f hf ↦ ⟨f, mem_filter.mpr ⟨(mem_filter.mp hf).1, ?_⟩, rfl⟩)
    induction f using Sym2.inductionOn with
    | hf x y =>
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, top_adj]
      exact ⟨by by_cases h : x = v <;> simp [h, Ne.symm],
        by by_cases h : y = v <;> simp [h, Ne.symm]⟩
  obtain ⟨col2⟩ := hG
  have hno_tri : ∀ {x y : V}, G.Adj u x → G.Adj u y → ¬ G.Adj x y := by
    intro x y hux huy hxy
    have c1 := col2.valid hux; have c2 := col2.valid huy; have c3 := col2.valid hxy
    generalize hc0 : col2 u = a0, hc1 : col2 x = a1, hc2 : col2 y = a2 at c1 c2 c3
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp_all
  let C := strongProdEdgeLabeling CG CH
  let closedG : Finset V := insert u (G.neighborFinset u)
  let sameEdges : Finset (Sym2 (V × W)) :=
    (closedG ×ˢ (CH.labelGraph j).edgeFinset).image fun p ↦ p.2.map fun w ↦ (p.1, w)
  let diffEdges : Finset (Sym2 (V × W)) :=
    (((CG.labelGraph j).neighborFinset u) ×ˢ (Finset.univ ×ˢ Finset.univ)).image
      fun p ↦ s((u, p.2.1), (p.1, p.2.2))
  have hpart :
      ((C.labelGraph j).edgeFinset.filter
        fun e ↦ ∀ p ∈ e, p = (u, v) ∨ (G ⊠ (⊤ : SimpleGraph W)).Adj (u, v) p) =
        sameEdges ∪ diffEdges := by
    ext e; constructor
    · intro he; rw [mem_filter, mem_edgeFinset] at he; obtain ⟨heC, hpq⟩ := he
      induction e using Sym2.inductionOn with
      | hf p q =>
        simp only [SimpleGraph.mem_edgeSet, EdgeLabeling.labelGraph_adj,
          ← EdgeLabeling.get_eq] at heC
        obtain ⟨hadj, hcol⟩ := heC
        have hp := hpq p (Sym2.mem_mk_left p q); have hq := hpq q (Sym2.mem_mk_right p q)
        have hp1 : p.1 = u ∨ G.Adj u p.1 := by
          rcases hp with rfl | h
          · exact Or.inl rfl
          · exact (strongProd_adj.mp h).2.1.imp Eq.symm id
        have hq1 : q.1 = u ∨ G.Adj u q.1 := by
          rcases hq with rfl | h
          · exact Or.inl rfl
          · exact (strongProd_adj.mp h).2.1.imp Eq.symm id
        rw [mem_union]
        by_cases hpq1 : p.1 = q.1
        · have h' : (G ⊠ (⊤ : SimpleGraph W)).Adj (q.1, p.2) (q.1, q.2) := by
            have hp_eq : (q.1, p.2) = p := Prod.ext hpq1.symm rfl
            have hq_eq : (q.1, q.2) = q := Prod.mk.eta; rwa [hp_eq, hq_eq]
          have hH : p.2 ≠ q.2 := PaperLib.SimpleGraph.strongProd_adj_right.mp h'
          rw [strongProdEdgeLabeling_get_of_fst_eq CG CH hadj hpq1 hH] at hcol
          refine Or.inl (mem_image.mpr ⟨(p.1, s(p.2, q.2)), mem_product.mpr ⟨?_, ?_⟩, ?_⟩)
          · simpa [closedG, mem_insert, mem_neighborFinset] using hp1
          · simp only [mem_edgeFinset, SimpleGraph.mem_edgeSet, EdgeLabeling.labelGraph_adj,
              ← EdgeLabeling.get_eq]; exact ⟨hH, hcol⟩
          · simp only [Sym2.map_mk]; congr 1; exact Prod.ext hpq1 rfl
        · have hGpq : G.Adj p.1 q.1 := (strongProd_adj.mp hadj).2.1.resolve_left hpq1
          rw [strongProdEdgeLabeling_get_of_fst_ne CG CH hadj hpq1 hGpq] at hcol
          rcases hp1 with rfl | hup <;> rcases hq1 with hqu | huq
          · exact absurd hqu.symm hpq1
          · refine Or.inr (mem_image.mpr ⟨⟨q.1, p.2, q.2⟩, mem_product.mpr ⟨?_, mem_univ _⟩, rfl⟩)
            simp only [mem_neighborFinset, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq]
            exact ⟨huq, hcol⟩
          · subst hqu
            refine Or.inr (mem_image.mpr ⟨⟨p.1, q.2, p.2⟩, mem_product.mpr ⟨?_, mem_univ _⟩, ?_⟩)
            · simp only [mem_neighborFinset, EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq]
              refine ⟨hup, ?_⟩; rwa [EdgeLabeling.get_comm] at hcol
            · exact Sym2.eq_swap
          · exact absurd hGpq (hno_tri hup huq)
    · intro he; rw [mem_union] at he; rcases he with heL | heR
      · rw [mem_image] at heL; obtain ⟨⟨u', f⟩, hmem, rfl⟩ := heL
        rw [mem_product, mem_insert, mem_neighborFinset, mem_edgeFinset] at hmem
        obtain ⟨hu', hf⟩ := hmem
        induction f using Sym2.inductionOn with
        | hf w₁ w₂ =>
          simp only [SimpleGraph.mem_edgeSet, EdgeLabeling.labelGraph_adj,
            ← EdgeLabeling.get_eq, Sym2.map_mk, mem_filter, mem_edgeFinset] at hf ⊢
          have hadj : (G ⊠ (⊤ : SimpleGraph W)).Adj (u', w₁) (u', w₂) :=
            PaperLib.SimpleGraph.strongProd_adj_right.mpr hf.1
          refine ⟨⟨hadj, (strongProdEdgeLabeling_get_of_fst_eq CG CH hadj rfl hf.1).trans hf.2⟩, ?_⟩
          intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl
          · rcases hu' with rfl | hu'
            · by_cases hw₁ : w₁ = v; · exact Or.inl (Prod.ext rfl hw₁)
              · exact Or.inr ⟨by simp [Ne.symm hw₁], Or.inl rfl, Or.inr (Ne.symm hw₁)⟩
            · exact Or.inr ⟨fun h ↦ hu'.ne (congrArg Prod.fst h : u = u'), Or.inr hu', em _⟩
          · rcases hu' with rfl | hu'
            · by_cases hw₂ : w₂ = v; · exact Or.inl (Prod.ext rfl hw₂)
              · exact Or.inr ⟨by simp [Ne.symm hw₂], Or.inl rfl, Or.inr (Ne.symm hw₂)⟩
            · exact Or.inr ⟨fun h ↦ hu'.ne (congrArg Prod.fst h : u = u'), Or.inr hu', em _⟩
      · rw [mem_image] at heR; obtain ⟨⟨u', w₁, w₂⟩, hmem, rfl⟩ := heR
        rw [mem_product, mem_neighborFinset, EdgeLabeling.labelGraph_adj] at hmem
        obtain ⟨⟨hu', hcol⟩, _⟩ := hmem
        simp only [mem_filter, mem_edgeFinset, SimpleGraph.mem_edgeSet,
          EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq]
        have hadj : (G ⊠ (⊤ : SimpleGraph W)).Adj (u, w₁) (u', w₂) :=
          ⟨fun h ↦ hu'.ne (congrArg Prod.fst h), Or.inr hu', em _⟩
        refine ⟨⟨hadj, (strongProdEdgeLabeling_get_of_fst_ne CG CH hadj hu'.ne hu').trans hcol⟩, ?_⟩
        intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl
        · by_cases hw₁ : w₁ = v; · exact Or.inl (Prod.ext rfl hw₁)
          · exact Or.inr ⟨by simp [Ne.symm hw₁], Or.inl rfl, Or.inr (Ne.symm hw₁)⟩
        · exact Or.inr ⟨fun h ↦ hu'.ne (congrArg Prod.fst h : u = u'), Or.inr hu', em _⟩
  have hdisj : Disjoint sameEdges diffEdges := by
    rw [Finset.disjoint_left]; intro e he1 he2
    simp only [sameEdges, diffEdges, mem_image, mem_product, mem_neighborFinset] at he1 he2
    obtain ⟨⟨_, f⟩, _, rfl⟩ := he1; obtain ⟨⟨u'', _, _⟩, ⟨hu'', _⟩, heq⟩ := he2
    induction f using Sym2.inductionOn with
    | hf x y =>
      simp only [Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨hu', _⟩, ⟨rfl, _⟩⟩ | ⟨⟨hu', _⟩, ⟨rfl, _⟩⟩ <;>
        · have hadj : G.Adj u u'' := CG.labelGraph_le hu''
          rw [← hu'] at hadj; exact G.loopless.irrefl u hadj
  have hsame_card : #sameEdges = (G.degree u + 1) * colorClosedNeighEdges CH j v := by
    rw [card_image_of_injective, card_product, card_insert_of_notMem (by simp),
      card_neighborFinset_eq_degree, hCH_closed]
    intro ⟨u₁, f₁⟩ ⟨u₂, f₂⟩ h
    induction f₁ using Sym2.inductionOn with
    | hf x₁ y₁ =>
      induction f₂ using Sym2.inductionOn with
      | hf x₂ y₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩; · rfl
        · exact Prod.ext rfl Sym2.eq_swap
  have hdiff_card : #diffEdges = colorDeg CG j u * (Fintype.card W) ^ 2 := by
    rw [sq, ← card_univ (α := W), colorDeg_eq_degree, ← card_neighborFinset_eq_degree,
      ← card_product, ← card_product]
    symm
    refine Finset.card_bij (fun (p : V × W × W) _ ↦ s((u, p.2.1), (p.1, p.2.2)))
      (fun p hp ↦ mem_image_of_mem _ hp) ?_ (fun e he ↦ ?_)
    · intro ⟨u₁, x₁, y₁⟩ hp₁ ⟨u₂, x₂, y₂⟩ hp₂ h
      simp only [Sym2.eq_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨_, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨_, _⟩, ⟨hu₂, _⟩⟩; · rfl
      · have hadj : G.Adj u u₁ :=
          CG.labelGraph_le (by simpa [mem_neighborFinset] using (mem_product.mp hp₁).1)
        exact absurd hu₂ hadj.ne'
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp he; exact ⟨p, hp, rfl⟩
  rw [colorClosedNeighEdges_def]
  convert (congr_arg Finset.card hpart).trans
    ((card_union_of_disjoint hdisj).trans (congr_arg₂ (· + ·) hsame_card hdiff_card))

end StrongProductColoring

section ArbitraryGaps

private lemma sum_range_sub_eq_choose (k : ℕ) :
    ((List.range (k - 2)).map fun j ↦ k - 2 - j).sum = Nat.choose (k - 1) 2 := by
  rcases k with _ | _ | m
  · simp
  · simp
  · induction m with
    | zero => simp
    | succ m ih =>
      have h1 : m + 1 + 1 + 1 - 2 = m + 1 := by omega
      have h2 : m + 1 + 1 - 2 = m := by omega
      rw [h1, List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.sub_zero]
      have hmap : ((List.range m).map (fun x ↦ x + 1)).map (fun j ↦ m + 1 - j) =
          (List.range m).map (fun j ↦ m - j) := by
        rw [List.map_map]; exact List.map_congr_left fun j _ ↦ by dsimp; omega
      rw [hmap, ← h2, ih, show m + 1 + 1 - 2 + 1 = m + 1 by omega,
        show m + 1 + 1 + 1 - 1 = (m + 1) + 1 by omega, show m + 1 + 1 - 1 = m + 1 by omega]
      simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]; ring

private lemma sum_range_add_eq (k t : ℕ) :
    ((List.range (k - 1)).map fun j ↦ t + j).sum = (k - 1) * t + Nat.choose (k - 1) 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m; · simp
    · rw [Nat.add_sub_cancel, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      have hsub : m + 1 - 1 = m := by omega
      rw [← hsub, ih, hsub, Nat.choose_succ_succ, Nat.choose_one_right]; ring

private lemma length_flatMap_replicate {α β : Type*} (l : List α) (f : α → ℕ) (g : α → β) :
    (l.flatMap fun x ↦ List.replicate (f x) (g x)).length = (l.map f).sum := by
  induction l with | nil => simp | cons a t ih => simp [ih]

private lemma count_flatMap_replicate {α β : Type*} [DecidableEq β] (l : List α)
    (f : α → ℕ) (g : α → β) (b : β) :
    (l.flatMap fun x ↦ List.replicate (f x) (g x)).count b =
      ((l.filter fun x ↦ g x = b).map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.count_append, List.count_replicate, List.filter_cons]
    by_cases hga : g a = b <;> simp [hga, ih]

private lemma filter_range_ofNat_eq_nil {k : ℕ} [NeZero k] (m : ℕ) (i : Fin k) (hmk : m < k)
    (hmiss : ∀ j < m, j + 1 ≠ i.val) :
    (List.range m).filter (fun j ↦ Fin.ofNat k (j + 1) = i) = [] := by
  simp only [List.filter_eq_nil_iff, List.mem_range, decide_eq_true_iff]
  intro j hj h
  have hv : (j + 1) % k = i.val := by simpa [Fin.val_ofNat] using congrArg Fin.val h
  rw [Nat.mod_eq_of_lt (by omega)] at hv; exact hmiss j hj hv

private lemma sum_filter_range_succ {k : ℕ} [NeZero k] (m : ℕ) (f : ℕ → ℕ) (i : Fin k)
    (hi0 : 0 < i.val) (him : i.val - 1 < m) (hmk : m < k) :
    (((List.range m).filter fun j ↦ Fin.ofNat k (j + 1) = i).map f).sum = f (i.val - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
      List.filter_singleton]
    rcases eq_or_ne m (i.val - 1) with rfl | hmi
    · have heq : decide (Fin.ofNat k ((i.val - 1) + 1) = i) = true := by
        rw [decide_eq_true_iff]; apply Fin.ext; simp only [Fin.val_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [filter_range_ofNat_eq_nil _ _ (by omega) (fun j hj ↦ by omega), heq]; simp
    · have hne : decide (Fin.ofNat k (m + 1) = i) = false := by
        rw [decide_eq_false_iff_not]; intro h
        have hv : (m + 1) % k = i.val := by simpa [Fin.val_ofNat] using congrArg Fin.val h
        rw [Nat.mod_eq_of_lt hmk] at hv; omega
      rw [ih (by omega) (by omega), hne]; simp

/-- **Theorem 4.4**: for every `k > 3`, there exists a constant
`m = m(k)` (`m = 2 * n - 1 - Nat.choose (k - 1) 2` for `n > k * (k - 1)^2 / (4 * (k - 3))`)
such that for every `N : ℕ`, there exists a `k`-flip sequence `a : Fin k → ℕ` with `a 0 = m`
and `N < a ⟨k - 1, ...⟩`. -/
theorem arbitraryGapsThm {k : ℕ} (hk : 3 < k) :
    ∃ m : ℕ, ∀ N : ℕ, ∃ a : Fin k → ℕ,
      IsFlipSequence a ∧ a ⟨0, by omega⟩ = m ∧ N < a ⟨k - 1, by omega⟩ := by
  classical
  have : NeZero k := ⟨by omega⟩
  let n := k * (k - 1) ^ 2 / (4 * (k - 3)) + 1
  have hn1 : 1 ≤ n := Nat.le_add_left 1 _
  have hn_bound : k * (k - 1) ^ 2 < 4 * (k - 3) * n := by
    have hlt := Nat.lt_div_mul_add (by omega : 0 < 4 * (k - 3)) (a := k * (k - 1) ^ 2)
    dsimp [n]; linarith
  have hchoose_le : 2 * Nat.choose (k - 1) 2 = (k - 1) * (k - 2) := by
    rw [Nat.choose_two_right, show k - 1 - 1 = k - 2 by omega]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k - 1)).two_dvd
  have hn_large : Nat.choose (k - 1) 2 + k ≤ 2 * n - 1 := by
    have hpoly : (k - 3) * ((k - 1) * (k - 2) + 2 * k + 2) ≤ k * (k - 1) ^ 2 := by
      have hk4 : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega]; nlinarith
    have hlt4n : (k - 3) * ((k - 1) * (k - 2) + 2 * k + 2) < (k - 3) * (4 * n) := by
      calc _ ≤ k * (k - 1) ^ 2 := hpoly
        _ < 4 * (k - 3) * n := hn_bound
        _ = (k - 3) * (4 * n) := by ring
    have h4n := Nat.lt_of_mul_lt_mul_left hlt4n; omega
  let m := 2 * n - 1 - Nat.choose (k - 1) 2
  refine ⟨m, fun N ↦ ?_⟩
  let t := 4 * n + N + 2; let ρ := (k - 1) * (2 * t + k - 2) / 2
  have h2ρ : 2 * ρ = (k - 1) * (2 * t + k - 2) := by
    have heven : Even ((k - 1) * (2 * t + k - 2)) := by
      rcases Nat.even_or_odd (k - 1) with hk1 | ⟨q, hq⟩
      · exact hk1.mul_right _
      · exact Even.mul_left ⟨t + q, by omega⟩ _
    exact Nat.mul_div_cancel' heven.two_dvd
  have hρ_eq : ρ = (k - 1) * t + Nat.choose (k - 1) 2 := by
    have : 2 * ρ = 2 * ((k - 1) * t + Nat.choose (k - 1) 2) := by
      rw [Nat.mul_add, hchoose_le, h2ρ]
      zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 2 ≤ 2 * t + k by omega]; ring
    omega
  have hρ_pos : 0 < ρ := by
    rw [hρ_eq]; have := Nat.mul_pos (by omega : 0 < k - 1) (by omega : 0 < t); omega
  obtain ⟨FK, hFK⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card
    (⟨n, by simp [two_mul]⟩ : Even (Fintype.card (Fin (2 * n))))
  let eK : Fin (2 * n - 1) ≃ Fin (Fintype.card (Fin (2 * n)) - 1) := finCongr (by simp)
  have hFK' : (⊤ : SimpleGraph (Fin (2 * n))).IsKFactorization 1 (FK ∘ eK) := hFK.comp_equiv eK
  let LK : List (Fin k) := List.replicate m 0 ++
    (List.range (k - 2)).flatMap fun j ↦ List.replicate (k - 2 - j) (Fin.ofNat k (j + 1))
  have hLK_len : LK.length = 2 * n - 1 := by
    simp only [LK, List.length_append, List.length_replicate, length_flatMap_replicate,
      sum_range_sub_eq_choose]; omega
  let CK := factorListEdgeLabeling hFK' LK hLK_len
  let LH : List (Fin k) :=
    (List.range (k - 1)).flatMap fun j ↦ List.replicate (t + j) (Fin.ofNat k (j + 1))
  have hLH_len : LH.length = ρ := by
    simp only [LH, length_flatMap_replicate, sum_range_add_eq, hρ_eq]
  let H := completeBipartiteGraph (Fin ρ) (Fin ρ)
  let CH := factorListEdgeLabeling (isKFactorization_completeBipartite hρ_pos) LH hLH_len
  have hLK_count : ∀ i : Fin k, LK.count i = if i.val = 0 then m else k - 1 - i.val := by
    intro i
    simp only [LK, List.count_append, List.count_replicate, count_flatMap_replicate, beq_iff_eq]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have h0eq : (0 : Fin k) = i := Fin.ext hi0.symm
      rw [filter_range_ofNat_eq_nil _ _ (by omega) (fun j _ ↦ by omega)]; simp [hi0, h0eq]
    · have h0ne : ¬ (0 : Fin k) = i := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [h0ne, Nat.ne_of_gt hipos, ↓reduceIte, zero_add]
      by_cases hilast : i.val = k - 1
      · rw [filter_range_ofNat_eq_nil _ _ (by omega) (fun j hj ↦ by omega)]; simp [hilast]
      · rw [sum_filter_range_succ (k - 2) (fun j ↦ k - 2 - j) i hipos (by omega) (by omega)]; omega
  have hLH_count : ∀ i : Fin k, LH.count i = if i.val = 0 then 0 else t + i.val - 1 := by
    intro i; simp only [LH, count_flatMap_replicate]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · rw [filter_range_ofNat_eq_nil _ _ (by omega) (fun j _ ↦ by omega)]; simp [hi0]
    · simp only [Nat.ne_of_gt hipos, ↓reduceIte]
      rw [sum_filter_range_succ (k - 1) (fun j ↦ t + j) i hipos (by omega) (by omega)]; omega
  have hCK_closed : ∀ (v : Fin (2 * n)) (c : Fin k),
      colorClosedNeighEdges CK c v = n * LK.count c := by
    intro v c
    have hclosed_eq : colorClosedNeighEdges CK c v = colorEdgeCount CK c := by
      rw [colorClosedNeighEdges_def, colorEdgeCount_def]; congr 1; ext e
      induction e using Sym2.inductionOn with
      | hf x y =>
        simp only [mem_filter, mem_edgeFinset, top_adj, Sym2.mem_iff, forall_eq_or_imp,
          forall_eq, and_iff_left_iff_imp]
        intro _; by_cases hxv : x = v <;> by_cases hyv : y = v <;> simp [hxv, hyv, Ne.symm]
    have hhand := sum_colorDeg_eq_two_mul_colorEdgeCount CK c
    have hdeg_all : ∀ u : Fin (2 * n), colorDeg CK c u = LK.count c :=
      fun u ↦ colorDeg_factorListEdgeLabeling hFK' LK hLK_len u c
    simp_rw [hdeg_all] at hhand
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
    have hmul : (2 * n) * LK.count c = 2 * (n * LK.count c) := by ring
    omega
  let a : Fin k → ℕ :=
    fun i ↦ if i.val = 0 then m else (k - 1 - i.val) + 2 * n * (t + i.val - 1)
  have hH_bip : H.IsBipartite := ⟨Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) fun {u v} hadj ↦ by
    cases u <;> cases v <;> simp [H] at hadj ⊢⟩
  have hH_deg : ∀ u : Fin ρ ⊕ Fin ρ, H.degree u = ρ := fun u ↦ by
    cases u with
    | inl x =>
      have hnb : H.neighborFinset (Sum.inl x) =
          (Finset.univ : Finset (Fin ρ)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext v; cases v <;> simp [H]
      rw [← card_neighborFinset_eq_degree, hnb, card_map, card_univ, Fintype.card_fin]
    | inr y =>
      have hnb : H.neighborFinset (Sum.inr y) =
          (Finset.univ : Finset (Fin ρ)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext v; cases v <;> simp [H]
      rw [← card_neighborFinset_eq_degree, hnb, card_map, card_univ, Fintype.card_fin]
  let CG := strongProdEdgeLabeling CH CK; have hm_ge : k - 2 ≤ m := by omega
  have ha_mono : StrictMono a := by
    intro i j hij; have hij' : i.val < j.val := hij; dsimp only [a]; split_ifs with hi0 hj0 hj0
    · omega
    · have : 2 * n ≤ 2 * n * (t + j.val - 1) := Nat.le_mul_of_pos_right _ (by omega); omega
    · omega
    · have hmul : 2 * n * (t + i.val - 1) + 2 * n ≤ 2 * n * (t + j.val - 1) := by
        calc _ = 2 * n * (t + i.val - 1 + 1) := by ring
          _ ≤ 2 * n * (t + j.val - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  have ha_pos : ∀ i : Fin k, 0 < a i := fun i ↦ by
    have ha0 : 0 < a ⟨0, by omega⟩ := by simp [a]; omega
    exact lt_of_lt_of_le ha0 (ha_mono.monotone (Fin.zero_le i))
  have hρ_gt : (k - 1) * t < ρ + 1 := by
    have h2 : 2 * ((k - 1) * t) + (k - 1) * (k - 2) = 2 * ρ := by
      rw [h2ρ]; zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 2 ≤ 2 * t + k by omega]; ring
    have hpos2 : 2 ≤ (k - 1) * (k - 2) :=
      Nat.mul_le_mul (by omega : 2 ≤ k - 1) (by omega : 1 ≤ k - 2)
    omega
  have hstep0 : (k - 1) * (m - (k - 2)) > 4 * n := by
    have h4n : 4 * n ≤ 4 * (k - 3) * n := Nat.mul_le_mul_right n (by omega)
    have hk3 : k * (k - 1) ≤ k * (k - 1) ^ 2 :=
      Nat.mul_le_mul_left k (Nat.le_self_pow (by decide) _)
    have h2m : 2 * (m - (k - 2)) + k * (k - 1) = 4 * n := by
      have h2m0 : 2 * m + 2 + (k - 1) * (k - 2) = 4 * n := by dsimp [m]; omega
      have hsub : 2 * (m - (k - 2)) + 2 * (k - 2) = 2 * m := by omega
      have hid : (k - 1) * (k - 2) + 2 * (k - 2) + 2 = k * (k - 1) := by
        zify [show 1 ≤ k by omega, show 2 ≤ k by omega]; ring
      omega
    have h2 : 2 * ((k - 1) * (m - (k - 2))) + k * (k - 1) ^ 2 = 4 * (k - 1) * n := by
      calc _ = (k - 1) * (2 * (m - (k - 2)) + k * (k - 1)) := by ring
        _ = (k - 1) * (4 * n) := by rw [h2m]
        _ = 4 * (k - 1) * n := by ring
    have h4diff : 4 * (k - 3) * n + 8 * n = 4 * (k - 1) * n := by
      rw [← Nat.add_mul]; exact congrArg (· * n) (by omega)
    omega
  have hclosed_succ : ∀ (u : Fin ρ ⊕ Fin ρ) (v : Fin (2 * n)) (i : ℕ) (hi : i + 1 < k),
      colorClosedNeighEdges CG ⟨i + 1, hi⟩ (u, v) <
        colorClosedNeighEdges CG ⟨i, by omega⟩ (u, v) := by
    intro u v i hi
    rw [colorClosedNeighEdges_strongProdEdgeLabeling_of_isBipartite_top hH_bip CH CK,
      colorClosedNeighEdges_strongProdEdgeLabeling_of_isBipartite_top hH_bip CH CK,
      hH_deg u, Fintype.card_fin, hCK_closed v, hCK_closed v,
      colorDeg_factorListEdgeLabeling _ LH hLH_len,
      colorDeg_factorListEdgeLabeling _ LH hLH_len,
      hLK_count, hLK_count, hLH_count, hLH_count]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_tsub_cancel_right]
      rw [show k - 1 - (0 + 1) = k - 2 by omega]
      have hsplit : (ρ + 1) * (n * m) =
          (ρ + 1) * (n * (k - 2)) + (ρ + 1) * (n * (m - (k - 2))) := by
        rw [← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_of_le hm_ge]
      have hgt : t * (2 * n) ^ 2 < (ρ + 1) * (n * (m - (k - 2))) := by
        calc t * (2 * n) ^ 2 = (4 * n) * (n * t) := by ring
          _ < ((k - 1) * (m - (k - 2))) * (n * t) :=
              Nat.mul_lt_mul_of_pos_right hstep0 (by positivity)
          _ = ((k - 1) * t) * (n * (m - (k - 2))) := by ring
          _ < (ρ + 1) * (n * (m - (k - 2))) :=
              Nat.mul_lt_mul_of_pos_right hρ_gt (Nat.mul_pos (by omega) (by omega))
      omega
    · simp only [Nat.ne_of_gt hipos, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hsplit : (ρ + 1) * (n * (k - 1 - i)) =
          (ρ + 1) * (n * (k - 1 - (i + 1))) + (ρ + 1) * n := by
        calc _ = (ρ + 1) * (n * ((k - 1 - (i + 1)) + 1)) := by
              rw [show (k - 1 - (i + 1)) + 1 = k - 1 - i by omega]
          _ = (ρ + 1) * (n * (k - 1 - (i + 1))) + (ρ + 1) * n := by ring
      have ht4 : 4 * n < (k - 1) * t := by
        have h3t : 3 * t ≤ (k - 1) * t := Nat.mul_le_mul_right t (by omega)
        dsimp [t] at h3t ⊢; omega
      have hgt : (2 * n) ^ 2 < (ρ + 1) * n := by
        calc (2 * n) ^ 2 = 4 * n * n := by ring
          _ < ((k - 1) * t) * n := Nat.mul_lt_mul_of_pos_right ht4 (by omega)
          _ < (ρ + 1) * n := Nat.mul_lt_mul_of_pos_right hρ_gt (by omega)
      have hdiff_t : (t + (i + 1) - 1) * (2 * n) ^ 2 =
          (t + i - 1) * (2 * n) ^ 2 + (2 * n) ^ 2 := by
        rw [show t + (i + 1) - 1 = (t + i - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
  refine ⟨a, IsSeqFlipGraph.isFlipSequence ⟨CG, by omega, ⟨(Sum.inl ⟨0, hρ_pos⟩, ⟨0, by omega⟩)⟩,
    ha_mono, ha_pos, ?_, ?_⟩, ?_, ?_⟩
  · intro ⟨u, v⟩ i
    rw [colorDeg_strongProdEdgeLabeling_top, Fintype.card_fin,
      colorDeg_factorListEdgeLabeling hFK' LK hLK_len,
      colorDeg_factorListEdgeLabeling _ LH hLH_len, hLK_count i, hLH_count i]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · simp only [a, hi0, ↓reduceIte, mul_zero, add_zero]
    · simp only [a, Nat.ne_of_gt hipos, ↓reduceIte]
  · intro ⟨u, v⟩ i j hij
    have hstep : ∀ q (hq : q < k), i.val + 1 ≤ q →
        colorClosedNeighEdges CG ⟨q, hq⟩ (u, v) < colorClosedNeighEdges CG i (u, v) := by
      intro q hq hle
      induction q, hle using Nat.le_induction with
      | base => exact hclosed_succ u v i.val hq
      | succ q' _ ih => exact (hclosed_succ u v q' hq).trans (ih (by omega))
    exact hstep j.val j.isLt hij
  · simp [a]
  · dsimp only [a]; split_ifs with h0; · omega
    · have htN : N < t := by dsimp [t]; omega
      have hle_t : t ≤ t + (k - 1) - 1 := by omega
      have hNt : N < (2 * n) * (t + (k - 1) - 1) := by nlinarith
      omega

end ArbitraryGaps

end Papers.arxiv_2312_08777
