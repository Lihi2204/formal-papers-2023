module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiao Ju, Shenwei Huang, "Near Optimal
   Colourability on Hereditary Graph Families", arXiv:2303.18003,
   https://arxiv.org/abs/2303.18003, DOI: https://doi.org/10.1016/j.tcs.2024.114465. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.NearOptimal
public import Papers.arxiv_2303_18003.Antihole

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Small Named Graphs, Forest-Complement Lemmas, and the Graph Families $X_n$ and $Y_n$

This module formalizes under standard Lean axioms the small named graphs, forest-complement
structure lemmas, extremal graph families $X_n$ and $Y_n$, and the structural classification of
$C_4$-free complements of linear forests from Yiao Ju and Shenwei Huang, *Near Optimal
Colourability on Hereditary Graph Families* (`arXiv:2303.18003`):

1. **Small named graphs (`\label{sec:intro}`)**:
   - `completeGraphMinusEdge n` ($K_n - e$ on `Fin n`, obtained from $K_n$ by deleting the edge
     $\{0, 1\}$ when $2 \le n$), with `@[simp]` adjacency characterization, complement
     isomorphism `(completeGraphMinusEdge (n + 2))ᶜ ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g ⊥`, and
     `completeGraphMinusEdgeFourIsoDiamond : completeGraphMinusEdge 4 ≃g diamondGraph`.
   - `hvnGraph` on `Fin 5`, together with its canonical join isomorphism
     `hvnGraphIsoJoin : hvnGraph ≃g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
     (⊤ : SimpleGraph (Fin 2))`.
2. **Forests without $3K_1$ and self-complementary forests (`\label{lem:2k23k1}`,
   `\label{lem:both_forest_complement}`)**:
   - `isTwoK2_or_isIndContained_pathGraph_four_of_isAcyclic_of_threeK1Free`: every finite
     $3K_1$-free forest is either isomorphic to $2K_2$ or an induced subgraph of $P_4$.
   - `isIndContained_pathGraph_four_of_isAcyclic_of_compl_isAcyclic`: every finite graph that is
     both a forest and the complement of a forest is an induced subgraph of $P_4$.
3. **The extremal graph family $X_n = C_5 \vee K_n$ (`\label{fig:xnyn}`, `\label{sec:pre}`)**:
   - `c5JoinClique n := (cycleGraph 5).join (⊤ : SimpleGraph (Fin n))`, with exact clique number
     `n + 2`, chromatic number `n + 3`, and induced-`(twoK2Graph, ⊥ : SimpleGraph (Fin 3),
     cycleGraph 4)`-freeness.
4. **The extremal graph family $Y_n$ (`\label{fig:xnyn}`, `\label{sec:pre}`)**:
   - `blowupC5TwoNonadj n` obtained from $C_5$ by blowing up two nonadjacent vertices to $K_n$,
     with exact clique number `n + 1` and chromatic number `n + 2` for $1 \le n$, and
     induced-`(p4JoinClique 1, hvnGraph, ⊥ : SimpleGraph (Fin 3), cycleGraph 4)`-freeness.
5. **Classification of $C_4$-free complements of linear forests (`\label{sec:pre}`)**:
   - `compl_linearForest_fourCycleFree_cases` and `compl_linearForest_fourCycleFree_not_p4_cases`:
     if $H$ is finite, $\overline{H}$ is a linear forest, and $H$ is $C_4$-free, then
     $\overline{H}$ is $2K_2$-free and $H$ is isomorphic to $P_4 \vee K_n$, $(K_2 + K_1) \vee K_n$,
     $K_{n+2} - e$, or $K_n$; excluding induced subgraphs of $P_4$ isolates the exact four
     unbounded families and the paw graph.

## Main declarations

- `completeGraphMinusEdge`, `completeGraphMinusEdgeComplIso`,
  `completeGraphMinusEdgeFourIsoDiamond`, `hvnGraph`, `hvnGraphIsoJoin`
- `isTwoK2_or_isIndContained_pathGraph_four_of_isAcyclic_of_threeK1Free`,
  `isIndContained_pathGraph_four_of_isAcyclic_of_compl_isAcyclic`
- `c5JoinClique`, `cliqueNum_c5JoinClique`, `chromaticNumber_c5JoinClique`,
  `colorable_c5JoinClique`, `not_colorable_c5JoinClique`, `c5JoinClique_forbidden_free`
- `blowupC5Proj`, `blowupC5TwoNonadj`, `cliqueNum_blowupC5TwoNonadj`,
  `chromaticNumber_blowupC5TwoNonadj`, `colorable_blowupC5TwoNonadj`,
  `not_colorable_blowupC5TwoNonadj`, `blowupC5TwoNonadj_forbidden_free`
- `compl_linearForest_fourCycleFree_cases`, `compl_linearForest_fourCycleFree_not_p4_cases`

## Source correspondence

All references are to `main.tex` (`arXiv:2303.18003v2`):
- `\label{sec:intro}` (lines 86–90): `completeGraphMinusEdge`,
  `completeGraphMinusEdgeFourIsoDiamond`, `hvnGraph`, `hvnGraphIsoJoin`.
- Lemma 1 (`\label{lem:2k23k1}`, lines 247–254):
  `isTwoK2_or_isIndContained_pathGraph_four_of_isAcyclic_of_threeK1Free`,
  `isIndContained_pathGraph_four_of_isAcyclic_of_compl_isAcyclic`.
- `\label{fig:xnyn}` and proof of Theorem 2 (`\label{thm:dividing}`, `\label{sec:main}`,
  lines 271–326): `c5JoinClique`, `blowupC5TwoNonadj`,
  `compl_linearForest_fourCycleFree_cases`, and
  `compl_linearForest_fourCycleFree_not_p4_cases`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_18003

open SimpleGraph

/-! ### 1. Small Named Graphs (`K_n - e` and the HVN Graph) -/

section SmallNamedGraphs

/-- The graph `K_n - e` on `Fin n`, obtained from the complete graph `⊤ : SimpleGraph (Fin n)` by
deleting the edge `{0, 1}` when `2 ≤ n` (and equal to `⊤` when `n < 2`). -/
def completeGraphMinusEdge (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h01 ↦ h.2 (h01.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩)
    (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `completeGraphMinusEdge`. -/
scoped instance instDecidableRelCompleteGraphMinusEdgeAdj (n : ℕ) :
    DecidableRel (completeGraphMinusEdge n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

lemma completeGraphMinusEdge_def (n : ℕ) :
    completeGraphMinusEdge n =
      { Adj := fun i j ↦ i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h01 ↦ h.2 (h01.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩)
          (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem completeGraphMinusEdge_adj {n : ℕ} {i j : Fin n} :
    (completeGraphMinusEdge n).Adj i j ↔
      i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) := Iff.rfl

/-- For `n < 2`, `completeGraphMinusEdge n` coincides with `⊤ : SimpleGraph (Fin n)`. -/
theorem completeGraphMinusEdge_eq_top_of_lt {n : ℕ} (hn : n < 2) :
    completeGraphMinusEdge n = (⊤ : SimpleGraph (Fin n)) := by
  ext i j
  simp only [completeGraphMinusEdge_adj, top_adj, and_iff_left_iff_imp]
  intro _; omega

/-- Canonical complement isomorphism `(K_{n + 2} - e)ᶜ ≃g K₂ + nK₁`. -/
def completeGraphMinusEdgeComplIso (n : ℕ) :
    (completeGraphMinusEdge (n + 2))ᶜ ≃g
      (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin n)) where
  toFun i := if h : i.val < 2 then .inl ⟨i.val, h⟩ else .inr ⟨i.val - 2, by omega⟩
  invFun
    | .inl a => ⟨a.val, by omega⟩
    | .inr b => ⟨b.val + 2, by omega⟩
  left_inv i := by
    dsimp only
    split_ifs with h
    · rfl
    · ext; dsimp; omega
  right_inv x := by
    rcases x with a | b <;> dsimp only
    · simp [a.2]
    · split_ifs with h
      · omega
      · congr 1
  map_rel_iff' {i j} := by
    change ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin n))).Adj
      (if h : i.val < 2 then .inl ⟨i.val, h⟩ else .inr ⟨i.val - 2, by omega⟩)
      (if h : j.val < 2 then .inl ⟨j.val, h⟩ else .inr ⟨j.val - 2, by omega⟩) ↔
      (completeGraphMinusEdge (n + 2))ᶜ.Adj i j
    simp only [compl_adj, completeGraphMinusEdge_adj, not_and, not_not]
    split_ifs with hi hj hj
    · simp only [sum_adj_inl, top_adj, ne_eq, Fin.ext_iff]
      omega
    · simp only [not_adj_sum_inl_inr, false_iff, not_and]
      intro _; omega
    · refine ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h.symm), fun h ↦ ?_⟩
      omega
    · simp only [sum_adj_inr, bot_adj, false_iff, not_and]
      intro _; omega

/-- Canonical isomorphism identifying `completeGraphMinusEdge 4` (`K₄ - e`) with `diamondGraph`. -/
def completeGraphMinusEdgeFourIsoDiamond : completeGraphMinusEdge 4 ≃g diamondGraph where
  toFun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1
  invFun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;> simp [diamondGraph_adj]

/-- The `5`-vertex HVN graph `(K₂ + K₁) ∨ K₂` realized on `Fin 5` as `K₅` minus the two edges
`{0, 2}` and `{1, 2}`. -/
def hvnGraph : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ¬ ((i.val ≤ 1 ∧ j.val = 2) ∨ (j.val ≤ 1 ∧ i.val = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h01 ↦ h.2 h01.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `hvnGraph`. -/
scoped instance instDecidableRelHvnGraphAdj : DecidableRel hvnGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

lemma hvnGraph_def :
    hvnGraph =
      { Adj := fun i j ↦ i ≠ j ∧ ¬ ((i.val ≤ 1 ∧ j.val = 2) ∨ (j.val ≤ 1 ∧ i.val = 2))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h01 ↦ h.2 h01.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem hvnGraph_adj {i j : Fin 5} :
    hvnGraph.Adj i j ↔ i ≠ j ∧ ¬ ((i.val ≤ 1 ∧ j.val = 2) ∨ (j.val ≤ 1 ∧ i.val = 2)) :=
  Iff.rfl

/-- Canonical isomorphism identifying `hvnGraph` with
`((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join (⊤ : SimpleGraph (Fin 2))`. -/
def hvnGraphIsoJoin :
    hvnGraph ≃g
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join (⊤ : SimpleGraph (Fin 2)) where
  toFun
    | 0 => .inl (.inl 0)
    | 1 => .inl (.inl 1)
    | 2 => .inl (.inr 0)
    | 3 => .inr 0
    | 4 => .inr 1
  invFun
    | .inl (.inl 0) => 0
    | .inl (.inl 1) => 1
    | .inl (.inr 0) => 2
    | .inr 0 => 3
    | .inr 1 => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with (a | b) | c
    · fin_cases a <;> rfl
    · fin_cases b; rfl
    · fin_cases c <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> simp [hvnGraph_adj]

end SmallNamedGraphs

/-! ### 2. Forests Without `3K₁` and Self-Complementary Forests -/

section ForestComplementLemmas

private def botFinThreeEmbeddingOptionStarGraphThree :
    (⊥ : SimpleGraph (Fin 3)) ↪g optionStarGraph 3 where
  toFun := some
  inj' := Option.some_injective _
  map_rel_iff' := by simp

private def pathGraphEmbeddingOfLE {m n : ℕ} (h : m ≤ n) : pathGraph m ↪g pathGraph n :=
  let fn : Fin m → Fin n := fun i ↦ ⟨i.val, by omega⟩
  { toEmbedding := ⟨fn, fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)⟩
    map_rel_iff' {i j} := by
      change (pathGraph n).Adj (fn i) (fn j) ↔ (pathGraph m).Adj i j
      simp [fn, pathGraph_adj] }

private def botFinThreeEmbeddingPathGraphFive {m : ℕ} (hm : 5 ≤ m) :
    (⊥ : SimpleGraph (Fin 3)) ↪g pathGraph m :=
  let fn : Fin 3 → Fin m := fun i ↦ ⟨2 * i.val, by omega⟩
  { toEmbedding := ⟨fn, fun i j hij ↦ by
      have hval := Fin.mk.inj hij
      exact Fin.ext (by omega)⟩
    map_rel_iff' {i j} := by
      change (pathGraph m).Adj (fn i) (fn j) ↔ (⊥ : SimpleGraph (Fin 3)).Adj i j
      fin_cases i <;> fin_cases j <;> simp [fn, pathGraph_adj] }

private def botFinThreeEmbeddingPathGraphSum {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    (⊥ : SimpleGraph (Fin 3)) ↪g pathGraph m₁ ⊕g pathGraph m₂ :=
  let fn : Fin 3 → Fin m₁ ⊕ Fin m₂ := fun
    | 0 => .inl ⟨0, by omega⟩
    | 1 => .inl ⟨2, by omega⟩
    | 2 => .inr ⟨0, by omega⟩
  { toEmbedding := ⟨fn, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [fn] at hij ⊢⟩
    map_rel_iff' {i j} := by
      change (pathGraph m₁ ⊕g pathGraph m₂).Adj (fn i) (fn j) ↔
        (⊥ : SimpleGraph (Fin 3)).Adj i j
      fin_cases i <;> fin_cases j <;> simp [fn, pathGraph_adj] }

private def pathGraphOneSumOneEmbeddingFour :
    pathGraph 1 ⊕g pathGraph 1 ↪g pathGraph 4 :=
  let fn : Fin 1 ⊕ Fin 1 → Fin 4 := fun | .inl _ => 0 | .inr _ => 2
  { toEmbedding := ⟨fn, fun x y h ↦ by
      rcases x with a | b <;> rcases y with c | d
      · exact congrArg Sum.inl (Subsingleton.elim a c)
      · simp [fn] at h
      · simp [fn] at h
      · exact congrArg Sum.inr (Subsingleton.elim b d)⟩
    map_rel_iff' {x y} := by
      change (pathGraph 4).Adj (fn x) (fn y) ↔ (pathGraph 1 ⊕g pathGraph 1).Adj x y
      rcases x with a | b <;> rcases y with c | d
      · fin_cases a; fin_cases c; simp [fn]
      · fin_cases a; fin_cases d; simp [fn, pathGraph_adj]
      · fin_cases b; fin_cases c; simp [fn, pathGraph_adj]
      · fin_cases b; fin_cases d; simp [fn] }

private def pathGraphTwoSumOneEmbeddingFour :
    pathGraph 2 ⊕g pathGraph 1 ↪g pathGraph 4 :=
  let fn : Fin 2 ⊕ Fin 1 → Fin 4 := fun | .inl 0 => 0 | .inl 1 => 1 | .inr _ => 3
  { toEmbedding := ⟨fn, fun x y h ↦ by
      rcases x with a | b <;> rcases y with c | d
      · fin_cases a <;> fin_cases c <;> simp [fn] at h ⊢
      · fin_cases a <;> simp [fn] at h
      · fin_cases c <;> simp [fn] at h
      · exact congrArg Sum.inr (Subsingleton.elim b d)⟩
    map_rel_iff' {x y} := by
      change (pathGraph 4).Adj (fn x) (fn y) ↔ (pathGraph 2 ⊕g pathGraph 1).Adj x y
      rcases x with a | b <;> rcases y with c | d
      · fin_cases a <;> fin_cases c <;> simp [fn, pathGraph_adj]
      · fin_cases a <;> fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;>
          simp [fn, pathGraph_adj]
      · fin_cases b; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;>
          simp [fn, pathGraph_adj]
      · fin_cases b; fin_cases d; simp [fn] }

private def pathGraphOneSumTwoEmbeddingFour :
    pathGraph 1 ⊕g pathGraph 2 ↪g pathGraph 4 :=
  let fn : Fin 1 ⊕ Fin 2 → Fin 4 := fun | .inl _ => 0 | .inr 0 => 2 | .inr 1 => 3
  { toEmbedding := ⟨fn, fun x y h ↦ by
      rcases x with a | b <;> rcases y with c | d
      · exact congrArg Sum.inl (Subsingleton.elim a c)
      · fin_cases d <;> simp [fn] at h
      · fin_cases b <;> simp [fn] at h
      · fin_cases b <;> fin_cases d <;> simp [fn] at h ⊢⟩
    map_rel_iff' {x y} := by
      change (pathGraph 4).Adj (fn x) (fn y) ↔ (pathGraph 1 ⊕g pathGraph 2).Adj x y
      rcases x with a | b <;> rcases y with c | d
      · fin_cases a; fin_cases c; simp [fn]
      · fin_cases a; fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;>
          simp [fn, pathGraph_adj]
      · fin_cases b <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;>
          simp [fn, pathGraph_adj]
      · fin_cases b <;> fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;>
          simp [fn, pathGraph_adj] }

private def pathGraphTwoSumTwoIsoTwoK2 :
    pathGraph 2 ⊕g pathGraph 2 ≃g twoK2Graph where
  toEquiv := Equiv.refl (Fin 2 ⊕ Fin 2)
  map_rel_iff' {x y} := by
    rcases x with a | b <;> rcases y with c | d
    · fin_cases a <;> fin_cases c <;> simp [pathGraph_adj]
    · fin_cases a <;> fin_cases d <;> simp
    · fin_cases b <;> fin_cases c <;> simp
    · fin_cases b <;> fin_cases d <;> simp [pathGraph_adj]

private def isoInduceOfUniqueComponent {W : Type*} {H : SimpleGraph W}
    (c : H.ConnectedComponent) (huniq : ∀ w : W, H.connectedComponentMk w = c) :
    H ≃g H.induce c.supp where
  toFun w := ⟨w, huniq w⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def isoSumTwoComponents {W : Type*} {H : SimpleGraph W}
    {c₁ c₂ : H.ConnectedComponent} (hne : c₁ ≠ c₂)
    (htwo : ∀ w : W, H.connectedComponentMk w = c₁ ∨ H.connectedComponentMk w = c₂) :
    H ≃g (H.induce c₁.supp) ⊕g (H.induce c₂.supp) := by
  classical
  let toF : W → c₁.supp ⊕ c₂.supp :=
    fun w ↦ if h : w ∈ c₁.supp then .inl ⟨w, h⟩ else .inr ⟨w, (htwo w).resolve_left h⟩
  let invF : c₁.supp ⊕ c₂.supp → W := Sum.elim Subtype.val Subtype.val
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun w ↦ by
        dsimp only [toF, invF]
        split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨w, hw⟩ | ⟨w, hw⟩
        · dsimp only [toF, invF]
          split_ifs with h
          · rfl
          · exact absurd hw h
        · dsimp only [toF, invF]
          split_ifs with h
          · exact absurd (h.symm.trans hw) hne
          · rfl
      map_rel_iff' := fun {u v} ↦ by
        change ((H.induce c₁.supp) ⊕g (H.induce c₂.supp)).Adj (toF u) (toF v) ↔ H.Adj u v
        dsimp only [toF]
        split_ifs with hu hv hv
        · exact Iff.rfl
        · refine ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h), fun hadj ↦ ?_⟩
          exact False.elim (hv (hu.symm.trans (ConnectedComponent.sound hadj.reachable)).symm)
        · refine ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h.symm), fun hadj ↦ ?_⟩
          exact False.elim (hu (hv.symm.trans (ConnectedComponent.sound hadj.symm.reachable)).symm)
        · exact Iff.rfl }

/-- **Lemma 1 (`\label{lem:2k23k1}`)**: every finite `3K₁`-free forest `H` is either isomorphic to
`2K₂` (`twoK2Graph`) or an induced subgraph of `P₄` (`pathGraph 4`). -/
theorem isTwoK2_or_isIndContained_pathGraph_four_of_isAcyclic_of_threeK1Free
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hacyc : H.IsAcyclic) (h3k1 : H.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3))) :
    Nonempty (H ≃g twoK2Graph) ∨ H ⊴ pathGraph 4 := by
  classical
  have hclaw : H.IsInducedSubgraphFree (optionStarGraph 3) :=
    h3k1.mono_right ⟨botFinThreeEmbeddingOptionStarGraphThree⟩
  have hLF : H.IsLinearForest :=
    (isLinearForest_iff_isAcyclic_and_optionStarGraph_three_free H).mpr ⟨hacyc, hclaw⟩
  have hcomp := (isLinearForest_iff_forall_connectedComponent_iso_pathGraph H).mp hLF
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hcard_le2 : Fintype.card H.ConnectedComponent ≤ 2 := by
    by_contra! hgt
    obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq hgt
    let e : Fin 3 ≃ s := (finCongr hs.2.symm).trans s.equivFin.symm
    let v : Fin 3 → W := fun i ↦ (e i).1.nonempty_supp.some
    have hv_mem : ∀ i : Fin 3, H.connectedComponentMk (v i) = (e i).1 :=
      fun i ↦ (e i).1.nonempty_supp.some_mem
    have hv_inj : Function.Injective v := fun i j hij ↦ by
      have hcc : (e i).1 = (e j).1 := by rw [← hv_mem i, ← hv_mem j, hij]
      exact e.injective (Subtype.ext hcc)
    let emb3 : (⊥ : SimpleGraph (Fin 3)) ↪g H :=
      { toEmbedding := ⟨v, hv_inj⟩
        map_rel_iff' {i j} := by
          change H.Adj (v i) (v j) ↔ (⊥ : SimpleGraph (Fin 3)).Adj i j
          simp only [bot_adj, iff_false]
          intro hadj
          have hcc : (e i).1 = (e j).1 := by
            rw [← hv_mem i, ← hv_mem j]
            exact ConnectedComponent.sound hadj.reachable
          have hij : i = j := e.injective (Subtype.ext hcc)
          subst hij
          exact H.loopless.irrefl _ hadj }
    exact h3k1 ⟨emb3⟩
  rcases Nat.eq_zero_or_pos (Fintype.card H.ConnectedComponent) with h0 | hpos
  · have hcc_empty : IsEmpty H.ConnectedComponent := Fintype.card_eq_zero_iff.mp h0
    have hw_empty : IsEmpty W := ⟨fun w ↦ isEmptyElim (H.connectedComponentMk w)⟩
    exact Or.inr ⟨⟨⟨isEmptyElim, fun w ↦ isEmptyElim w⟩, fun {w} ↦ isEmptyElim w⟩⟩
  · by_cases h1 : Fintype.card H.ConnectedComponent = 1
    · obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.mp h1
      obtain ⟨m, _, ⟨em⟩⟩ := hcomp c
      have hiso : H ≃g pathGraph m :=
        (isoInduceOfUniqueComponent c fun w ↦ hc (H.connectedComponentMk w)).trans em
      have hm_le4 : m ≤ 4 := by
        by_contra! hm5
        exact h3k1 ⟨hiso.symm.toEmbedding.comp (botFinThreeEmbeddingPathGraphFive hm5)⟩
      exact Or.inr ⟨(pathGraphEmbeddingOfLE hm_le4).comp hiso.toEmbedding⟩
    · have h2 : Fintype.card H.ConnectedComponent = 2 := by omega
      obtain ⟨c₁, c₂, hne⟩ :=
        Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card H.ConnectedComponent)
      have huniv : ∀ c : H.ConnectedComponent, c = c₁ ∨ c = c₂ := by
        intro c
        by_contra hnot
        push Not at hnot
        have hsub : ({c, c₁, c₂} : Finset H.ConnectedComponent).card ≤
            Fintype.card H.ConnectedComponent := Finset.card_le_univ _
        have hc_not : c ∉ ({c₁, c₂} : Finset H.ConnectedComponent) := by simp [hnot]
        rw [Finset.card_insert_of_notMem hc_not, Finset.card_pair hne] at hsub
        omega
      obtain ⟨m₁, hm₁, ⟨em₁⟩⟩ := hcomp c₁
      obtain ⟨m₂, hm₂, ⟨em₂⟩⟩ := hcomp c₂
      have hiso : H ≃g pathGraph m₁ ⊕g pathGraph m₂ :=
        (isoSumTwoComponents hne fun w ↦ huniv (H.connectedComponentMk w)).trans
          (em₁.sumCongr em₂)
      have hm₁_le2 : m₁ ≤ 2 := by
        by_contra! hm₁3
        exact h3k1 ⟨hiso.symm.toEmbedding.comp (botFinThreeEmbeddingPathGraphSum hm₁3 hm₂)⟩
      have hm₂_le2 : m₂ ≤ 2 := by
        by_contra! hm₂3
        let swap : pathGraph m₂ ⊕g pathGraph m₁ ↪g pathGraph m₁ ⊕g pathGraph m₂ :=
          { toEmbedding := (Equiv.sumComm (Fin m₂) (Fin m₁)).toEmbedding
            map_rel_iff' := by
              rintro (a | b) (c | d) <;> simp }
        exact h3k1 ⟨hiso.symm.toEmbedding.comp
          (swap.comp (botFinThreeEmbeddingPathGraphSum hm₂3 hm₁))⟩
      rcases (by omega : m₁ = 1 ∨ m₁ = 2) with rfl | rfl <;>
        rcases (by omega : m₂ = 1 ∨ m₂ = 2) with rfl | rfl
      · exact Or.inr ⟨pathGraphOneSumOneEmbeddingFour.comp hiso.toEmbedding⟩
      · exact Or.inr ⟨pathGraphOneSumTwoEmbeddingFour.comp hiso.toEmbedding⟩
      · exact Or.inr ⟨pathGraphTwoSumOneEmbeddingFour.comp hiso.toEmbedding⟩
      · exact Or.inl ⟨hiso.trans pathGraphTwoSumTwoIsoTwoK2⟩

private def cycleGraphThreeIsoTop : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- **Lemma 2 (`\label{lem:both_forest_complement}`)**: if a finite graph `H` is both a forest
(`H.IsAcyclic`) and the complement of a forest (`Hᶜ.IsAcyclic`), then `H` is an induced subgraph
of `P₄` (`pathGraph 4`). -/
theorem isIndContained_pathGraph_four_of_isAcyclic_of_compl_isAcyclic
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hacyc : H.IsAcyclic) (hcompl : Hᶜ.IsAcyclic) :
    H ⊴ pathGraph 4 := by
  have h3k1 : H.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3)) := by
    rintro ⟨f⟩
    let fK3 : (⊤ : SimpleGraph (Fin 3)) ↪g Hᶜ :=
      { toEmbedding := f.toEmbedding
        map_rel_iff' := fun {i j} ↦ by
          change Hᶜ.Adj (f i) (f j) ↔ (⊤ : SimpleGraph (Fin 3)).Adj i j
          rw [compl_adj, top_adj, f.injective.ne_iff, f.map_adj_iff]
          simp }
    let fC3 : cycleGraph 3 ↪g Hᶜ := fK3.comp cycleGraphThreeIsoTop.toEmbedding
    exact not_isLinearForest_cycleGraph_three
      ((isLinearForest_iff_isAcyclic_and_isClawFree _).mpr
        ⟨hcompl.comap fC3.toHom fC3.injective,
         fun x t hx hnt ↦
           (cycleGraph 3).loopless.irrefl x
             (hx ((Finset.eq_univ_of_card t (by simpa using hnt.card_eq)).symm ▸
               Finset.mem_univ x))⟩)
  rcases isTwoK2_or_isIndContained_pathGraph_four_of_isAcyclic_of_threeK1Free hacyc h3k1 with
    h2k2 | hp4
  · exfalso
    obtain ⟨e⟩ := h2k2
    have hcc : cycleGraph 4 ≃g (cycleGraph 4)ᶜᶜ :=
      { toEquiv := Equiv.refl _, map_rel_iff' := by simp }
    have hiso : cycleGraph 4 ≃g Hᶜ :=
      hcc.trans (SimpleGraph.Iso.compl (twoK2GraphIsoComplCycleFour.symm.trans e.symm))
    have hacyc_c4 : (cycleGraph 4).IsAcyclic := hcompl.comap hiso.toHom hiso.injective
    exact hacyc_c4 (cycleGraph.cycle (n := 1)) cycleGraph.isCycle_cycle
  · exact hp4

end ForestComplementLemmas

/-! ### 3. The Graph Family $X_n = C_5 \vee K_n$ -/

section C5JoinClique

/-- The graph `X_n = C_5 ∨ K_n`, defined as `(cycleGraph 5).join (⊤ : SimpleGraph (Fin n))` on
`Fin 5 ⊕ Fin n` (`\label{fig:xnyn}`). -/
def c5JoinClique (n : ℕ) : SimpleGraph (Fin 5 ⊕ Fin n) :=
  (cycleGraph 5).join (⊤ : SimpleGraph (Fin n))

lemma c5JoinClique_def (n : ℕ) :
    c5JoinClique n = (cycleGraph 5).join (⊤ : SimpleGraph (Fin n)) := rfl

private lemma cliqueNum_cycleGraph_five : (cycleGraph 5).cliqueNum = 2 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (cycleGraph 5).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    by_contra! hgt
    obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have hadj_ab := hs.isClique (hts (by simp)) (hts (by simp)) hab
    have hadj_ac := hs.isClique (hts (by simp)) (hts (by simp)) hac
    have hadj_bc := hs.isClique (hts (by simp)) (hts (by simp)) hbc
    have hno3 : ∀ x y z : Fin 5,
        (cycleGraph 5).Adj x y → (cycleGraph 5).Adj x z → (cycleGraph 5).Adj y z → False := by
      decide
    exact hno3 a b c hadj_ab hadj_ac hadj_bc
  · have hcl : (cycleGraph 5).IsClique (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by
      decide
    simpa using hcl.card_le_cliqueNum

/-- For every `n : ℕ`, the clique number of `X_n = C_5 ∨ K_n` is `n + 2`. -/
@[simp] theorem cliqueNum_c5JoinClique (n : ℕ) : (c5JoinClique n).cliqueNum = n + 2 := by
  rw [c5JoinClique_def, cliqueNum_join, cliqueNum_cycleGraph_five, cliqueNum_top, Nat.card_fin,
    add_comm]

private lemma colorable_cycleGraph_five_three : (cycleGraph 5).Colorable 3 := by
  refine ⟨Coloring.mk (fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2) ?_⟩
  intro i j hadj
  fin_cases i <;> fin_cases j <;>
    simp_all only [Fin.isValue, ne_eq, not_true_eq_false] <;> revert hadj <;> decide

private lemma not_colorable_cycleGraph_five_two : ¬ (cycleGraph 5).Colorable 2 := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h23 : c 2 ≠ c 3 := c.valid (by decide)
  have h34 : c 3 ≠ c 4 := c.valid (by decide)
  have h40 : c 4 ≠ c 0 := c.valid (by decide)
  generalize hx0 : c 0 = x0, hx1 : c 1 = x1, hx2 : c 2 = x2, hx3 : c 3 = x3, hx4 : c 4 = x4
    at h01 h12 h23 h34 h40
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> fin_cases x4 <;> simp_all

private lemma chromaticNumber_cycleGraph_five : (cycleGraph 5).chromaticNumber = 3 := by
  apply le_antisymm
  · exact chromaticNumber_le_iff_colorable.mpr colorable_cycleGraph_five_three
  · rcases hchi : (cycleGraph 5).chromaticNumber with _ | k
    · exact le_top
    · have hnot2 : ¬ (cycleGraph 5).chromaticNumber ≤ (2 : ℕ) :=
        mt chromaticNumber_le_iff_colorable.mp not_colorable_cycleGraph_five_two
      rw [hchi] at hnot2
      exact WithTop.coe_le_coe.mpr
        (by have := mt WithTop.coe_le_coe.mpr hnot2; dsimp only; omega)

/-- For every `n : ℕ`, `X_n = C_5 ∨ K_n` is `(n + 3)`-colorable. -/
theorem colorable_c5JoinClique (n : ℕ) : (c5JoinClique n).Colorable (n + 3) := by
  rw [add_comm]
  exact colorable_cycleGraph_five_three.join ⟨Coloring.mk id fun h ↦ h⟩

/-- For every `n : ℕ`, the chromatic number of `X_n = C_5 ∨ K_n` is `(n + 3 : ℕ∞)`. -/
@[simp] theorem chromaticNumber_c5JoinClique (n : ℕ) :
    (c5JoinClique n).chromaticNumber = (n + 3 : ℕ∞) := by
  rw [c5JoinClique_def, chromaticNumber_join, chromaticNumber_cycleGraph_five]
  have htop : (⊤ : SimpleGraph (Fin n)).chromaticNumber = (n : ℕ∞) := by
    apply le_antisymm
    · exact chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk id fun h ↦ h⟩
    · simp
  rw [htop, add_comm]

/-- For every `n : ℕ`, `X_n = C_5 ∨ K_n` is not `(n + 2)`-colorable. -/
theorem not_colorable_c5JoinClique (n : ℕ) : ¬ (c5JoinClique n).Colorable (n + 2) := by
  intro hcol
  have hle := chromaticNumber_le_iff_colorable.mpr hcol
  rw [chromaticNumber_c5JoinClique] at hle
  have hnat : n + 3 ≤ n + 2 := by exact_mod_cast hle
  omega

private lemma embedding_left_of_join_top_of_forall_nonadj {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {n : ℕ} (hnoadj : ∀ u : W, ∃ v : W, u ≠ v ∧ ¬ H.Adj u v)
    (f : H ↪g G.join (⊤ : SimpleGraph (Fin n))) : Nonempty (H ↪g G) := by
  have hleft : ∀ u : W, ∃ x : V, f u = .inl x := by
    intro u
    rcases hu : f u with x | j
    · exact ⟨x, rfl⟩
    · obtain ⟨v, huv, hnadj⟩ := hnoadj u
      have hne : f u ≠ f v := f.injective.ne huv
      have hadj : (G.join (⊤ : SimpleGraph (Fin n))).Adj (f u) (f v) := by
        rcases hv : f v with y | k
        · rw [hu]
          exact join_adj_inr_inl j y
        · rw [hu]
          exact join_adj_inr.mpr (fun hjk ↦ hne (hu.trans ((congrArg Sum.inr hjk).trans hv.symm)))
      exact absurd (f.map_adj_iff.mp hadj) hnadj
  choose g hg using hleft
  let embG : H ↪g G :=
    { toEmbedding := ⟨g, fun u v huv ↦ f.injective (by rw [hg u, hg v, huv])⟩
      map_rel_iff' {u v} := by
        change G.Adj (g u) (g v) ↔ H.Adj u v
        rw [← join_adj_inl (G := G) (H := (⊤ : SimpleGraph (Fin n))), ← hg u, ← hg v]
        exact f.map_adj_iff }
  exact ⟨embG⟩

/-- For every `n : ℕ`, `X_n = C_5 ∨ K_n` is induced-`2K₂`-free. -/
theorem isInducedSubgraphFree_c5JoinClique_twoK2Graph (n : ℕ) :
    (c5JoinClique n).IsInducedSubgraphFree twoK2Graph := by
  rintro ⟨f⟩
  obtain ⟨g⟩ := embedding_left_of_join_top_of_forall_nonadj
    (fun u ↦ by rcases u with a | b <;> [exact ⟨.inr 0, by simp⟩; exact ⟨.inl 0, by simp⟩]) f
  exact isEmpty_twoK2Graph_embedding_cycleGraph_five.false g

/-- For every `n : ℕ`, `X_n = C_5 ∨ K_n` is induced-`3K₁`-free. -/
theorem isInducedSubgraphFree_c5JoinClique_threeK1 (n : ℕ) :
    (c5JoinClique n).IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3)) := by
  rintro ⟨f⟩
  have h1 : ∀ i : Fin 3, i ≠ i + 1 := by decide
  obtain ⟨g⟩ := embedding_left_of_join_top_of_forall_nonadj
    (fun i ↦ ⟨i + 1, h1 i, by simp⟩) f
  have h01 : ¬ (cycleGraph 5).Adj (g 0) (g 1) := mt g.map_adj_iff.mp (by simp)
  have h02 : ¬ (cycleGraph 5).Adj (g 0) (g 2) := mt g.map_adj_iff.mp (by simp)
  have h12 : ¬ (cycleGraph 5).Adj (g 1) (g 2) := mt g.map_adj_iff.mp (by simp)
  have hne01 : g 0 ≠ g 1 := g.injective.ne (by decide)
  have hne02 : g 0 ≠ g 2 := g.injective.ne (by decide)
  have hne12 : g 1 ≠ g 2 := g.injective.ne (by decide)
  have hno3 : ∀ a b c : Fin 5,
      a ≠ b → a ≠ c → b ≠ c →
      ¬ (cycleGraph 5).Adj a b → ¬ (cycleGraph 5).Adj a c → ¬ (cycleGraph 5).Adj b c → False := by
    decide
  exact hno3 (g 0) (g 1) (g 2) hne01 hne02 hne12 h01 h02 h12

/-- For every `n : ℕ`, `X_n = C_5 ∨ K_n` is induced-`C₄`-free. -/
theorem isInducedSubgraphFree_c5JoinClique_cycleGraph_four (n : ℕ) :
    (c5JoinClique n).IsInducedSubgraphFree (cycleGraph 4) := by
  rintro ⟨f⟩
  have h2 : ∀ i : Fin 4, i ≠ i + 2 ∧ ¬ (cycleGraph 4).Adj i (i + 2) := by decide
  obtain ⟨g⟩ := embedding_left_of_join_top_of_forall_nonadj
    (fun i ↦ ⟨i + 2, (h2 i).1, (h2 i).2⟩) f
  exact isEmpty_cycleGraph_four_embedding_cycleGraph_five.false g

/-- Summary of forbidden induced subgraphs for `X_n = C_5 ∨ K_n`: for every `n : ℕ`,
`c5JoinClique n` is simultaneously `2K₂`-free, `3K₁`-free, and `C₄`-free. -/
theorem c5JoinClique_forbidden_free (n : ℕ) :
    (c5JoinClique n).IsInducedSubgraphFree twoK2Graph ∧
      (c5JoinClique n).IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3)) ∧
      (c5JoinClique n).IsInducedSubgraphFree (cycleGraph 4) :=
  ⟨isInducedSubgraphFree_c5JoinClique_twoK2Graph n,
   isInducedSubgraphFree_c5JoinClique_threeK1 n,
   isInducedSubgraphFree_c5JoinClique_cycleGraph_four n⟩

end C5JoinClique

/-! ### 4. The Graph Family $Y_n$ -/

section BlowupC5TwoNonadj

/-- Canonical projection from `Y_n` (`Fin 3 ⊕ (Fin n ⊕ Fin n)`) onto the base `5`-cycle `Fin 5`,
sending `.inl 0 ↦ 0`, `.inl 1 ↦ 2`, `.inl 2 ↦ 3`, `.inr (.inl _) ↦ 1`, and `.inr (.inr _) ↦ 4`. -/
def blowupC5Proj {n : ℕ} : Fin 3 ⊕ (Fin n ⊕ Fin n) → Fin 5
  | .inl 0 => 0
  | .inl 1 => 2
  | .inl 2 => 3
  | .inr (.inl _) => 1
  | .inr (.inr _) => 4

/-- The graph `Y_n` (`\label{fig:xnyn}`), obtained from `cycleGraph 5` by blowing up the two
nonadjacent vertices `1` and `4` into `n`-cliques `K_n` (while vertices `0, 2, 3` remain singletons
`.inl 0, .inl 1, .inl 2`). -/
def blowupC5TwoNonadj (n : ℕ) : SimpleGraph (Fin 3 ⊕ (Fin n ⊕ Fin n)) where
  Adj x y := x ≠ y ∧ (blowupC5Proj x = blowupC5Proj y ∨
    (cycleGraph 5).Adj (blowupC5Proj x) (blowupC5Proj y))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun heq ↦ Or.inl heq.symm)
    (fun hadj ↦ Or.inr hadj.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `blowupC5TwoNonadj`. -/
scoped instance instDecidableRelBlowupC5TwoNonadjAdj (n : ℕ) :
    DecidableRel (blowupC5TwoNonadj n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

lemma blowupC5TwoNonadj_def (n : ℕ) :
    blowupC5TwoNonadj n =
      { Adj := fun x y ↦ x ≠ y ∧ (blowupC5Proj x = blowupC5Proj y ∨
          (cycleGraph 5).Adj (blowupC5Proj x) (blowupC5Proj y))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun heq ↦ Or.inl heq.symm)
          (fun hadj ↦ Or.inr hadj.symm)⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem blowupC5TwoNonadj_adj {n : ℕ} {x y : Fin 3 ⊕ (Fin n ⊕ Fin n)} :
    (blowupC5TwoNonadj n).Adj x y ↔
      x ≠ y ∧ (blowupC5Proj x = blowupC5Proj y ∨
        (cycleGraph 5).Adj (blowupC5Proj x) (blowupC5Proj y)) := Iff.rfl

private lemma blowupC5Proj_eq_iff {n : ℕ} {x y : Fin 3 ⊕ (Fin n ⊕ Fin n)}
    (h : blowupC5Proj x = blowupC5Proj y) :
    x = y ∨
      (∃ i i' : Fin n, x = .inr (.inl i) ∧ y = .inr (.inl i')) ∨
      (∃ j j' : Fin n, x = .inr (.inr j) ∧ y = .inr (.inr j')) := by
  rcases x with a | (i | j) <;> rcases y with b | (i' | j')
  · fin_cases a <;> fin_cases b <;> simp [blowupC5Proj] at h ⊢
  · fin_cases a <;> simp [blowupC5Proj] at h
  · fin_cases a <;> simp [blowupC5Proj] at h
  · fin_cases b <;> simp [blowupC5Proj] at h
  · exact Or.inr (Or.inl ⟨i, i', rfl, rfl⟩)
  · simp [blowupC5Proj] at h
  · fin_cases b <;> simp [blowupC5Proj] at h
  · simp [blowupC5Proj] at h
  · exact Or.inr (Or.inr ⟨j, j', rfl, rfl⟩)

private lemma blowupC5_fiber_card_le {n : ℕ} (p : Fin 5) :
    (Finset.univ.filter fun x : Fin 3 ⊕ (Fin n ⊕ Fin n) ↦ blowupC5Proj x = p).card ≤
      if p = 1 ∨ p = 4 then n else 1 := by
  fin_cases p
  · have hsub : (Finset.univ.filter fun x : Fin 3 ⊕ (Fin n ⊕ Fin n) ↦ blowupC5Proj x = 0) ⊆
        {.inl 0} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases x with a | (i | j)
      · fin_cases a <;> simp [blowupC5Proj] at hx ⊢
      · simp [blowupC5Proj] at hx
      · simp [blowupC5Proj] at hx
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : (Finset.univ.filter fun x : Fin 3 ⊕ (Fin n ⊕ Fin n) ↦ blowupC5Proj x = 1) ⊆
        Finset.univ.image (fun i : Fin n ↦ (.inr (.inl i) : Fin 3 ⊕ (Fin n ⊕ Fin n))) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases x with a | (i | j)
      · fin_cases a <;> simp [blowupC5Proj] at hx
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · simp [blowupC5Proj] at hx
    exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
  · have hsub : (Finset.univ.filter fun x : Fin 3 ⊕ (Fin n ⊕ Fin n) ↦ blowupC5Proj x = 2) ⊆
        {.inl 1} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases x with a | (i | j)
      · fin_cases a <;> simp [blowupC5Proj] at hx ⊢
      · simp [blowupC5Proj] at hx
      · simp [blowupC5Proj] at hx
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : (Finset.univ.filter fun x : Fin 3 ⊕ (Fin n ⊕ Fin n) ↦ blowupC5Proj x = 3) ⊆
        {.inl 2} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases x with a | (i | j)
      · fin_cases a <;> simp [blowupC5Proj] at hx ⊢
      · simp [blowupC5Proj] at hx
      · simp [blowupC5Proj] at hx
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : (Finset.univ.filter fun x : Fin 3 ⊕ (Fin n ⊕ Fin n) ↦ blowupC5Proj x = 4) ⊆
        Finset.univ.image (fun j : Fin n ↦ (.inr (.inr j) : Fin 3 ⊕ (Fin n ⊕ Fin n))) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases x with a | (i | j)
      · fin_cases a <;> simp [blowupC5Proj] at hx
      · simp [blowupC5Proj] at hx
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))

/-- For every `1 ≤ n`, the clique number of `Y_n` (`blowupC5TwoNonadj n`) is `n + 1`. -/
@[simp] theorem cliqueNum_blowupC5TwoNonadj {n : ℕ} (hn : 1 ≤ n) :
    (blowupC5TwoNonadj n).cliqueNum = n + 1 := by
  apply le_antisymm
  · obtain ⟨K, hK⟩ := (blowupC5TwoNonadj n).exists_isNClique_cliqueNum
    rw [← hK.card_eq]
    let P : Finset (Fin 5) := K.image blowupC5Proj
    have hP_cl : (cycleGraph 5).IsClique (P : Set (Fin 5)) := by
      intro a ha b hb hab
      obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hyK, rfl⟩ := Finset.mem_image.mp hb
      have hxy : x ≠ y := fun h ↦ hab (congrArg blowupC5Proj h)
      exact (blowupC5TwoNonadj_adj.mp (hK.isClique hxK hyK hxy)).2.resolve_left hab
    have hP_le : P.card ≤ 2 := cliqueNum_cycleGraph_five ▸ hP_cl.card_le_cliqueNum
    have hK_sum : K.card = ∑ p ∈ P, (K.filter fun x ↦ blowupC5Proj x = p).card :=
      Finset.card_eq_sum_card_image blowupC5Proj K
    have hfib : ∀ p : Fin 5, (K.filter fun x ↦ blowupC5Proj x = p).card ≤
        if p = 1 ∨ p = 4 then n else 1 := fun p ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ K))).trans
        (blowupC5_fiber_card_le p)
    rcases Nat.eq_zero_or_pos P.card with hP0 | hPpos
    · rw [Finset.card_eq_zero.mp hP0, Finset.sum_empty] at hK_sum; omega
    · by_cases hP1 : P.card = 1
      · obtain ⟨p, hpP⟩ := Finset.card_eq_one.mp hP1
        rw [hpP, Finset.sum_singleton] at hK_sum
        have := hfib p
        split_ifs at this <;> omega
      · have hP2 : P.card = 2 := by omega
        obtain ⟨a, b, hab, hpP⟩ := Finset.card_eq_two.mp hP2
        have hsum2 : ∑ p ∈ P, (K.filter fun x ↦ blowupC5Proj x = p).card =
            (K.filter fun x ↦ blowupC5Proj x = a).card +
            (K.filter fun x ↦ blowupC5Proj x = b).card := by
          rw [hpP, Finset.sum_pair hab]
        have hadj : (cycleGraph 5).Adj a b :=
          hP_cl (hpP ▸ Finset.mem_insert_self a {b})
            (hpP ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hab
        have hnot_both : ¬ ((a = 1 ∨ a = 4) ∧ (b = 1 ∨ b = 4)) := by
          fin_cases a <;> fin_cases b <;> revert hadj <;> decide
        have hfa := hfib a
        have hfb := hfib b
        by_cases ha : a = 1 ∨ a = 4
        · have hb : ¬ (b = 1 ∨ b = 4) := fun hb ↦ hnot_both ⟨ha, hb⟩
          simp only [ha, hb, ↓reduceIte] at hfa hfb
          omega
        · simp only [ha, ↓reduceIte] at hfa
          split_ifs at hfb <;> omega
  · let emb : Fin (n + 1) → Fin 3 ⊕ (Fin n ⊕ Fin n) := fun k ↦
      if hk : k.val = 0 then .inl 0 else .inr (.inl ⟨k.val - 1, by omega⟩)
    have hemb_inj : Function.Injective emb := by
      intro a b h
      dsimp only [emb] at h
      split_ifs at h with ha hb hb <;> simp at h
      · exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
    let S : Finset (Fin 3 ⊕ (Fin n ⊕ Fin n)) := Finset.univ.image emb
    have hS_cl : (blowupC5TwoNonadj n).IsClique (S : Set _) := by
      intro x hx y hy hxy
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
      rw [blowupC5TwoNonadj_adj]
      refine ⟨hxy, ?_⟩
      dsimp only [emb]
      split_ifs with ha hb hb
      · dsimp only [emb] at hxy
        split_ifs at hxy
        exact absurd rfl hxy
      · exact Or.inr (by dsimp only [blowupC5Proj]; decide)
      · exact Or.inr (by dsimp only [blowupC5Proj]; decide)
      · exact Or.inl rfl
    have hcard : S.card = n + 1 := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
    simpa [hcard] using hS_cl.card_le_cliqueNum

/-- For every `n : ℕ`, `Y_n` (`blowupC5TwoNonadj n`) is `(n + 2)`-colorable. -/
theorem colorable_blowupC5TwoNonadj (n : ℕ) : (blowupC5TwoNonadj n).Colorable (n + 2) := by
  let col : Fin 3 ⊕ (Fin n ⊕ Fin n) → Fin (n + 2)
    | .inl 0 => ⟨n, by omega⟩
    | .inl 1 => ⟨n, by omega⟩
    | .inl 2 => ⟨n + 1, by omega⟩
    | .inr (.inl i) => ⟨i.val, by omega⟩
    | .inr (.inr j) => ⟨j.val, by omega⟩
  refine ⟨Coloring.mk col ?_⟩
  intro x y hadj0
  obtain ⟨hxy, hadj⟩ := blowupC5TwoNonadj_adj.mp hadj0
  rcases x with ⟨_ | _ | _ | a, ha⟩ | (i | j) <;>
    rcases y with ⟨_ | _ | _ | b, hb⟩ | (i' | j') <;>
    try omega
  all_goals
    simp only [col, blowupC5Proj, Fin.ext_iff, zero_add, Nat.reduceAdd,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, Sum.inl.injEq, Sum.inr.injEq] at hxy hadj ⊢
    first | omega | (exfalso; revert hadj; decide)

/-- For every `1 ≤ n`, `Y_n` (`blowupC5TwoNonadj n`) is not `(n + 1)`-colorable. -/
theorem not_colorable_blowupC5TwoNonadj {n : ℕ} (_hn : 1 ≤ n) :
    ¬ (blowupC5TwoNonadj n).Colorable (n + 1) := by
  rintro ⟨c⟩
  have hsame : ∀ (v : Fin 3 ⊕ (Fin n ⊕ Fin n))
      (f : Fin n → Fin 3 ⊕ (Fin n ⊕ Fin n)),
      (∀ i j : Fin n, i ≠ j → (blowupC5TwoNonadj n).Adj (f i) (f j)) →
      (∀ i : Fin n, (blowupC5TwoNonadj n).Adj (.inl 0) (f i)) →
      (∀ i : Fin n, (blowupC5TwoNonadj n).Adj v (f i)) →
      c v = c (.inl 0) := by
    intro v f hf_cl h0f hvf
    let img : Finset (Fin (n + 1)) :=
      insert (c (.inl 0)) (Finset.univ.image fun i : Fin n ↦ c (f i))
    have hnotMem : c (.inl 0) ∉ Finset.univ.image (fun i : Fin n ↦ c (f i)) := by
      rw [Finset.mem_image]
      rintro ⟨i, -, hi⟩
      exact c.valid (h0f i) hi.symm
    have hinj : Function.Injective (fun i : Fin n ↦ c (f i)) := fun i j hij ↦ by
      by_contra hne
      exact c.valid (hf_cl i j hne) hij
    have hcard : img.card = Fintype.card (Fin (n + 1)) := by
      rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have hmem : c v ∈ img := (Finset.eq_univ_of_card img hcard).symm ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with h0 | himg
    · exact h0
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp himg
      exact absurd hi.symm (c.valid (hvf i))
  have hc1 : c (.inl 1) = c (.inl 0) :=
    hsame (.inl 1) (fun i ↦ .inr (.inl i))
      (fun i j hij ↦ blowupC5TwoNonadj_adj.mpr ⟨by simp [hij], Or.inl rfl⟩)
      (fun i ↦ blowupC5TwoNonadj_adj.mpr ⟨by simp, Or.inr (by dsimp only [blowupC5Proj]; decide)⟩)
      (fun i ↦ blowupC5TwoNonadj_adj.mpr ⟨by simp, Or.inr (by dsimp only [blowupC5Proj]; decide)⟩)
  have hc2 : c (.inl 2) = c (.inl 0) :=
    hsame (.inl 2) (fun j ↦ .inr (.inr j))
      (fun i j hij ↦ blowupC5TwoNonadj_adj.mpr ⟨by simp [hij], Or.inl rfl⟩)
      (fun j ↦ blowupC5TwoNonadj_adj.mpr ⟨by simp, Or.inr (by dsimp only [blowupC5Proj]; decide)⟩)
      (fun j ↦ blowupC5TwoNonadj_adj.mpr ⟨by simp, Or.inr (by dsimp only [blowupC5Proj]; decide)⟩)
  exact c.valid
    (blowupC5TwoNonadj_adj.mpr ⟨by simp, Or.inr (by dsimp only [blowupC5Proj]; decide)⟩)
    (hc1.trans hc2.symm)

/-- For every `1 ≤ n`, the chromatic number of `Y_n` (`blowupC5TwoNonadj n`) is `(n + 2 : ℕ∞)`. -/
@[simp] theorem chromaticNumber_blowupC5TwoNonadj {n : ℕ} (hn : 1 ≤ n) :
    (blowupC5TwoNonadj n).chromaticNumber = (n + 2 : ℕ∞) := by
  apply le_antisymm
  · exact chromaticNumber_le_iff_colorable.mpr (colorable_blowupC5TwoNonadj n)
  · rcases hchi : (blowupC5TwoNonadj n).chromaticNumber with _ | k
    · exact le_top
    · have hnot : ¬ (blowupC5TwoNonadj n).chromaticNumber ≤ (n + 1 : ℕ) :=
        mt chromaticNumber_le_iff_colorable.mp (not_colorable_blowupC5TwoNonadj hn)
      rw [hchi] at hnot
      exact WithTop.coe_le_coe.mpr
        (by have := mt WithTop.coe_le_coe.mpr hnot; dsimp only; omega)

private lemma not_blowupC5Proj_eq_of_not_true_twin {W : Type*} {H : SimpleGraph W} {n : ℕ}
    (f : H ↪g blowupC5TwoNonadj n) {u v : W} (huv : u ≠ v)
    (hnot_twin : ¬ (H.Adj u v ∧ ∀ w : W, w ≠ u → w ≠ v → (H.Adj u w ↔ H.Adj v w))) :
    blowupC5Proj (f u) ≠ blowupC5Proj (f v) := by
  intro heq
  apply hnot_twin
  have hfuv : f u ≠ f v := f.injective.ne huv
  refine ⟨f.map_adj_iff.mp (blowupC5TwoNonadj_adj.mpr ⟨hfuv, Or.inl heq⟩), fun w hwu hwv ↦ ?_⟩
  have hfwu : f u ≠ f w := f.injective.ne hwu.symm
  have hfwv : f v ≠ f w := f.injective.ne hwv.symm
  rw [← f.map_adj_iff, ← f.map_adj_iff, blowupC5TwoNonadj_adj, blowupC5TwoNonadj_adj]
  simp only [hfwu, hfwv, heq, ne_eq, not_false_eq_true, true_and]

/-- For every `n : ℕ`, `Y_n` (`blowupC5TwoNonadj n`) is induced-gem-free (`p4JoinClique 1`-free). -/
theorem isInducedSubgraphFree_blowupC5TwoNonadj_gem (n : ℕ) :
    (blowupC5TwoNonadj n).IsInducedSubgraphFree (p4JoinClique 1) := by
  rintro ⟨f⟩
  let g : Fin 4 ⊕ Fin 1 → Fin 5 := fun x ↦ blowupC5Proj (f x)
  have hg_inj : Function.Injective g := by
    intro u v huv
    by_contra hne
    refine not_blowupC5Proj_eq_of_not_true_twin f hne ?_ huv
    have hno_twin : ∀ a b : Fin 4 ⊕ Fin 1, (p4JoinClique 1).Adj a b →
        ¬ ∀ w : Fin 4 ⊕ Fin 1, w ≠ a → w ≠ b →
          ((p4JoinClique 1).Adj a w ↔ (p4JoinClique 1).Adj b w) := by
      decide
    rintro ⟨hadj, htwin⟩
    exact hno_twin u v hadj htwin
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by decide⟩
  let iso : p4JoinClique 1 ≃g cycleGraph 5 :=
    { toEquiv := Equiv.ofBijective g hg_bij
      map_rel_iff' {u v} := by
        change (cycleGraph 5).Adj (g u) (g v) ↔ (p4JoinClique 1).Adj u v
        rw [← f.map_adj_iff, blowupC5TwoNonadj_adj]
        rcases eq_or_ne u v with rfl | huv
        · simp
        · have hfuv : f u ≠ f v := f.injective.ne huv
          have hguv : g u ≠ g v := hg_inj.ne huv
          simp [g, hfuv, hguv] }
  have hdeg0 : (p4JoinClique 1).degree (.inr 0) = 4 := by decide
  have hdeg : (cycleGraph 5).degree (iso (.inr 0)) = 4 :=
    (iso.degree_eq (.inr 0)).trans hdeg0
  have hdeg2 : (cycleGraph 5).degree (iso (.inr 0)) = 2 := by
    generalize hx : iso (.inr 0) = x
    fin_cases x <;> decide
  omega

/-- For every `n : ℕ`, `Y_n` (`blowupC5TwoNonadj n`) is induced-HVN-free. -/
theorem isInducedSubgraphFree_blowupC5TwoNonadj_hvnGraph (n : ℕ) :
    (blowupC5TwoNonadj n).IsInducedSubgraphFree hvnGraph := by
  rintro ⟨f⟩
  have h23 : blowupC5Proj (f 2) ≠ blowupC5Proj (f 3) :=
    not_blowupC5Proj_eq_of_not_true_twin f (by decide) fun ⟨_, ht⟩ ↦
      absurd ((ht 0 (by decide) (by decide)).mpr (by decide)) (by decide)
  have h24 : blowupC5Proj (f 2) ≠ blowupC5Proj (f 4) :=
    not_blowupC5Proj_eq_of_not_true_twin f (by decide) fun ⟨_, ht⟩ ↦
      absurd ((ht 0 (by decide) (by decide)).mpr (by decide)) (by decide)
  have h03 : blowupC5Proj (f 0) ≠ blowupC5Proj (f 3) :=
    not_blowupC5Proj_eq_of_not_true_twin f (by decide) fun ⟨_, ht⟩ ↦
      absurd ((ht 2 (by decide) (by decide)).mpr (by decide)) (by decide)
  have h13 : blowupC5Proj (f 1) ≠ blowupC5Proj (f 3) :=
    not_blowupC5Proj_eq_of_not_true_twin f (by decide) fun ⟨_, ht⟩ ↦
      absurd ((ht 2 (by decide) (by decide)).mpr (by decide)) (by decide)
  have hadj23 : (cycleGraph 5).Adj (blowupC5Proj (f 2)) (blowupC5Proj (f 3)) :=
    (blowupC5TwoNonadj_adj.mp (f.map_adj_iff.mpr (by decide))).2.resolve_left h23
  have hadj24 : (cycleGraph 5).Adj (blowupC5Proj (f 2)) (blowupC5Proj (f 4)) :=
    (blowupC5TwoNonadj_adj.mp (f.map_adj_iff.mpr (by decide))).2.resolve_left h24
  have hadj03 : (cycleGraph 5).Adj (blowupC5Proj (f 0)) (blowupC5Proj (f 3)) :=
    (blowupC5TwoNonadj_adj.mp (f.map_adj_iff.mpr (by decide))).2.resolve_left h03
  have hadj13 : (cycleGraph 5).Adj (blowupC5Proj (f 1)) (blowupC5Proj (f 3)) :=
    (blowupC5TwoNonadj_adj.mp (f.map_adj_iff.mpr (by decide))).2.resolve_left h13
  have h34 : blowupC5Proj (f 3) = blowupC5Proj (f 4) := by
    by_contra hne
    have hadj34 : (cycleGraph 5).Adj (blowupC5Proj (f 3)) (blowupC5Proj (f 4)) :=
      (blowupC5TwoNonadj_adj.mp (f.map_adj_iff.mpr (by decide))).2.resolve_left hne
    generalize blowupC5Proj (f 2) = a, blowupC5Proj (f 3) = b, blowupC5Proj (f 4) = c
      at hadj23 hadj24 hadj34
    fin_cases a <;> fin_cases b <;> fin_cases c <;> revert hadj23 hadj24 hadj34 <;> decide
  have h01 : blowupC5Proj (f 0) = blowupC5Proj (f 1) := by
    by_contra hne
    have hadj01 : (cycleGraph 5).Adj (blowupC5Proj (f 0)) (blowupC5Proj (f 1)) :=
      (blowupC5TwoNonadj_adj.mp (f.map_adj_iff.mpr (by decide))).2.resolve_left hne
    generalize blowupC5Proj (f 0) = a, blowupC5Proj (f 1) = b, blowupC5Proj (f 3) = c
      at hadj03 hadj13 hadj01
    fin_cases a <;> fin_cases b <;> fin_cases c <;> revert hadj03 hadj13 hadj01 <;> decide
  have h34_ne : (3 : Fin 5) ≠ 4 := by decide
  have h01_ne : (0 : Fin 5) ≠ 1 := by decide
  have h41_na : ¬ (cycleGraph 5).Adj 4 1 := by decide
  have h14_na : ¬ (cycleGraph 5).Adj 1 4 := by decide
  have hq : blowupC5Proj (f 3) = 1 ∨ blowupC5Proj (f 3) = 4 := by
    rcases blowupC5Proj_eq_iff h34 with heq | ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩
    · exact absurd (f.injective heq) h34_ne
    · left; simp [h3, blowupC5Proj]
    · right; simp [h3, blowupC5Proj]
  have hr : blowupC5Proj (f 0) = 1 ∨ blowupC5Proj (f 0) = 4 := by
    rcases blowupC5Proj_eq_iff h01 with heq | ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩
    · exact absurd (f.injective heq) h01_ne
    · left; simp [h0, blowupC5Proj]
    · right; simp [h0, blowupC5Proj]
  rcases hq with hq1 | hq4 <;> rcases hr with hr1 | hr4
  · rw [hq1, hr1] at h03; exact h03 rfl
  · rw [hq1, hr4] at hadj03; exact h41_na hadj03
  · rw [hq4, hr1] at hadj03; exact h14_na hadj03
  · rw [hq4, hr4] at h03; exact h03 rfl

/-- For every `n : ℕ`, `Y_n` (`blowupC5TwoNonadj n`) is induced-`3K₁`-free. -/
theorem isInducedSubgraphFree_blowupC5TwoNonadj_threeK1 (n : ℕ) :
    (blowupC5TwoNonadj n).IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3)) := by
  rintro ⟨f⟩
  let g : Fin 3 → Fin 5 := fun i ↦ blowupC5Proj (f i)
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    by_contra hne
    exact not_blowupC5Proj_eq_of_not_true_twin f hne (fun ⟨hadj, _⟩ ↦ by simp at hadj) hij
  have h01 : ¬ (cycleGraph 5).Adj (g 0) (g 1) := fun hadj ↦ by
    have : (blowupC5TwoNonadj n).Adj (f 0) (f 1) :=
      blowupC5TwoNonadj_adj.mpr ⟨f.injective.ne (by decide), Or.inr hadj⟩
    exact absurd (f.map_adj_iff.mp this) (by simp)
  have h02 : ¬ (cycleGraph 5).Adj (g 0) (g 2) := fun hadj ↦ by
    have : (blowupC5TwoNonadj n).Adj (f 0) (f 2) :=
      blowupC5TwoNonadj_adj.mpr ⟨f.injective.ne (by decide), Or.inr hadj⟩
    exact absurd (f.map_adj_iff.mp this) (by simp)
  have h12 : ¬ (cycleGraph 5).Adj (g 1) (g 2) := fun hadj ↦ by
    have : (blowupC5TwoNonadj n).Adj (f 1) (f 2) :=
      blowupC5TwoNonadj_adj.mpr ⟨f.injective.ne (by decide), Or.inr hadj⟩
    exact absurd (f.map_adj_iff.mp this) (by simp)
  have hne01 : g 0 ≠ g 1 := hg_inj.ne (by decide)
  have hne02 : g 0 ≠ g 2 := hg_inj.ne (by decide)
  have hne12 : g 1 ≠ g 2 := hg_inj.ne (by decide)
  generalize g 0 = x0, g 1 = x1, g 2 = x2 at h01 h02 h12 hne01 hne02 hne12
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
    first
    | exact hne01 rfl
    | exact hne02 rfl
    | exact hne12 rfl
    | exact h01 (by decide)
    | exact h02 (by decide)
    | exact h12 (by decide)

/-- For every `n : ℕ`, `Y_n` (`blowupC5TwoNonadj n`) is induced-`C₄`-free. -/
theorem isInducedSubgraphFree_blowupC5TwoNonadj_cycleGraph_four (n : ℕ) :
    (blowupC5TwoNonadj n).IsInducedSubgraphFree (cycleGraph 4) := by
  rintro ⟨f⟩
  let g : Fin 4 → Fin 5 := fun i ↦ blowupC5Proj (f i)
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    by_contra hne
    refine not_blowupC5Proj_eq_of_not_true_twin f hne ?_ hij
    have hno_twin : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
        ¬ ∀ w : Fin 4, w ≠ a → w ≠ b → ((cycleGraph 4).Adj a w ↔ (cycleGraph 4).Adj b w) := by
      decide
    rintro ⟨hadj, htwin⟩
    exact hno_twin i j hadj htwin
  let emb : cycleGraph 4 ↪g cycleGraph 5 :=
    { toEmbedding := ⟨g, hg_inj⟩
      map_rel_iff' {i j} := by
        change (cycleGraph 5).Adj (g i) (g j) ↔ (cycleGraph 4).Adj i j
        rw [← f.map_adj_iff, blowupC5TwoNonadj_adj]
        rcases eq_or_ne i j with rfl | hij
        · simp
        · have hfij : f i ≠ f j := f.injective.ne hij
          have hgij : g i ≠ g j := hg_inj.ne hij
          simp [g, hfij, hgij] }
  exact isEmpty_cycleGraph_four_embedding_cycleGraph_five.false emb

/-- Summary of forbidden induced subgraphs for `Y_n` (`blowupC5TwoNonadj n`): for every `n : ℕ`,
`blowupC5TwoNonadj n` is simultaneously `p4JoinClique 1`-free, `hvnGraph`-free, `3K₁`-free, and
`C₄`-free. -/
theorem blowupC5TwoNonadj_forbidden_free (n : ℕ) :
    (blowupC5TwoNonadj n).IsInducedSubgraphFree (p4JoinClique 1) ∧
      (blowupC5TwoNonadj n).IsInducedSubgraphFree hvnGraph ∧
      (blowupC5TwoNonadj n).IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3)) ∧
      (blowupC5TwoNonadj n).IsInducedSubgraphFree (cycleGraph 4) :=
  ⟨isInducedSubgraphFree_blowupC5TwoNonadj_gem n,
   isInducedSubgraphFree_blowupC5TwoNonadj_hvnGraph n,
   isInducedSubgraphFree_blowupC5TwoNonadj_threeK1 n,
   isInducedSubgraphFree_blowupC5TwoNonadj_cycleGraph_four n⟩

end BlowupC5TwoNonadj

/-! ### 5. Classification of `C₄`-Free Complements of Linear Forests -/

section LinearForestComplementClassification

private def twoK2GraphEmbeddingPathGraphFive : twoK2Graph ↪g pathGraph 5 where
  toEmbedding :=
    ⟨fun | .inl 0 => 0 | .inl 1 => 1 | .inr 0 => 3 | .inr 1 => 4,
     fun x y h ↦ by
       rcases x with a | b <;> rcases y with c | d
       · fin_cases a <;> fin_cases c <;> simp at h ⊢
       · fin_cases a <;> fin_cases d <;> simp at h
       · fin_cases b <;> fin_cases c <;> simp at h
       · fin_cases b <;> fin_cases d <;> simp at h ⊢⟩
  map_rel_iff' {x y} := by
    rcases x with a | b <;> rcases y with c | d
    · fin_cases a <;> fin_cases c <;> decide
    · fin_cases a <;> fin_cases d <;> decide
    · fin_cases b <;> fin_cases c <;> decide
    · fin_cases b <;> fin_cases d <;> decide

private def pathGraphThreeComplIso :
    (pathGraph 3)ᶜ ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1)) where
  toFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1
  invFun | .inl 0 => 0 | .inl 1 => 2 | .inr 0 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with a | b
    · fin_cases a <;> rfl
    · fin_cases b; rfl
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;> simp [compl_adj, pathGraph_adj]

private def pathGraphTwoComplIso :
    (pathGraph 2)ᶜ ≃g (⊥ : SimpleGraph (Fin 2)) where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;> simp [compl_adj, pathGraph_adj]

private noncomputable def isoBotOfAllComponentsSubsingleton {W : Type*} [Fintype W]
    {F : SimpleGraph W} (hsub : ∀ c : F.ConnectedComponent, Subsingleton c.supp) :
    F ≃g (⊥ : SimpleGraph (Fin (Fintype.card W))) where
  toEquiv := Fintype.equivFin W
  map_rel_iff' {u v} := by
    simp only [bot_adj, false_iff]
    intro hadj
    let c := F.connectedComponentMk u
    have hv : v ∈ c.supp := (ConnectedComponent.sound hadj.reachable).symm
    exact hadj.ne (congrArg Subtype.val ((hsub c).elim ⟨u, rfl⟩ ⟨v, hv⟩))

private noncomputable def isoSumSingletonComponents {W : Type*} {F : SimpleGraph W}
    (c₀ : F.ConnectedComponent)
    (hother : ∀ c : F.ConnectedComponent, c ≠ c₀ → Subsingleton c.supp) :
    F ≃g (F.induce c₀.supp) ⊕g
      (⊥ : SimpleGraph {c : F.ConnectedComponent // c ≠ c₀}) := by
  classical
  let toF : W → c₀.supp ⊕ {c : F.ConnectedComponent // c ≠ c₀} :=
    fun w ↦ if h : w ∈ c₀.supp then .inl ⟨w, h⟩ else .inr ⟨F.connectedComponentMk w, h⟩
  let invF : c₀.supp ⊕ {c : F.ConnectedComponent // c ≠ c₀} → W := fun
    | .inl x => x.1
    | .inr c => c.1.nonempty_supp.some
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun w ↦ by
        dsimp only [toF, invF]
        split_ifs with h
        · rfl
        · have hsub : Subsingleton (F.connectedComponentMk w).supp := hother _ h
          exact congrArg Subtype.val
            (hsub.elim ⟨_, (F.connectedComponentMk w).nonempty_supp.some_mem⟩ ⟨w, rfl⟩)
      right_inv := fun x ↦ by
        rcases x with ⟨w, hw⟩ | ⟨c, hc⟩
        · dsimp only [toF, invF]
          split_ifs
          rfl
        · dsimp only [toF, invF]
          split_ifs with h0
          · exact absurd (c.nonempty_supp.some_mem.symm.trans h0) hc
          · exact congrArg Sum.inr (Subtype.ext c.nonempty_supp.some_mem)
      map_rel_iff' := fun {u v} ↦ by
        change ((F.induce c₀.supp) ⊕g
          (⊥ : SimpleGraph {c : F.ConnectedComponent // c ≠ c₀})).Adj (toF u) (toF v) ↔ F.Adj u v
        dsimp only [toF]
        split_ifs with hu hv hv
        · exact Iff.rfl
        · refine ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h), fun hadj ↦ ?_⟩
          exact False.elim (hv (hu.symm.trans (ConnectedComponent.sound hadj.reachable)).symm)
        · refine ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h.symm), fun hadj ↦ ?_⟩
          exact False.elim (hu (hv.symm.trans (ConnectedComponent.sound hadj.symm.reachable)).symm)
        · simp only [sum_adj_inr, bot_adj, false_iff]
          intro hadj
          have hcc : F.connectedComponentMk u = F.connectedComponentMk v :=
            ConnectedComponent.sound hadj.reachable
          have hsub : Subsingleton (F.connectedComponentMk u).supp := hother _ hu
          exact hadj.ne (congrArg Subtype.val (hsub.elim ⟨u, rfl⟩ ⟨v, hcc.symm⟩)) }

/-- **Structural classification of `C₄`-free complements of linear forests (`\label{sec:pre}`,
lines 249–250)**: if `H` is a finite simple graph whose complement `Hᶜ` is a linear forest and `H`
is induced-`C₄`-free, then `Hᶜ` is `2K₂`-free and `H` is isomorphic to one of `P₄ ∨ K_n`,
`(K₂ + K₁) ∨ K_n`, `K_{n+2} - e`, or `K_n` for some `n : ℕ`. -/
theorem compl_linearForest_fourCycleFree_cases
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hLF : Hᶜ.IsLinearForest) (hC4 : H.IsInducedSubgraphFree (cycleGraph 4)) :
    Hᶜ.IsInducedSubgraphFree twoK2Graph ∧
      ∃ n : ℕ,
        Nonempty (H ≃g p4JoinClique n) ∨
        Nonempty (H ≃g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
          (⊤ : SimpleGraph (Fin n))) ∨
        Nonempty (H ≃g completeGraphMinusEdge (n + 2)) ∨
        Nonempty (H ≃g (⊤ : SimpleGraph (Fin n))) := by
  classical
  cases nonempty_fintype W
  have h2k2 : Hᶜ.IsInducedSubgraphFree twoK2Graph := by
    have hc4_compl : Hᶜ.IsInducedSubgraphFree (cycleGraph 4)ᶜ :=
      (isInducedSubgraphFree_compl_iff H (cycleGraph 4)).mpr hC4
    exact (twoK2GraphIsoComplCycleFour.isInducedSubgraphFree_iff_right Hᶜ).mpr hc4_compl
  refine ⟨h2k2, ?_⟩
  have hcomp := (isLinearForest_iff_forall_connectedComponent_iso_pathGraph Hᶜ).mp hLF
  have : Fintype Hᶜ.ConnectedComponent := Fintype.ofFinite _
  by_cases hex2 : ∃ c : Hᶜ.ConnectedComponent, 2 ≤ Fintype.card c.supp
  · obtain ⟨c₀, hc₀⟩ := hex2
    have huniq : ∀ c : Hᶜ.ConnectedComponent, c ≠ c₀ → Subsingleton c.supp := by
      intro c hc_ne
      refine Fintype.card_le_one_iff_subsingleton.mp ?_
      by_contra! hc2
      obtain ⟨m₀, hm₀, ⟨em₀⟩⟩ := hcomp c₀
      obtain ⟨m, hm, ⟨em⟩⟩ := hcomp c
      have hm₀_eq : m₀ = Fintype.card c₀.supp := by
        simpa using Fintype.card_congr em₀.toEquiv.symm
      have hm_eq : m = Fintype.card c.supp := by
        simpa using Fintype.card_congr em.toEquiv.symm
      let e₀ : pathGraph 2 ↪g Hᶜ.induce c₀.supp :=
        em₀.symm.toEmbedding.comp (pathGraphEmbeddingOfLE (by omega))
      let e₁ : pathGraph 2 ↪g Hᶜ.induce c.supp :=
        em.symm.toEmbedding.comp (pathGraphEmbeddingOfLE (by omega))
      let fn2 : Fin 2 ⊕ Fin 2 → W := fun | .inl i => (e₀ i).1 | .inr j => (e₁ j).1
      let emb2k2 : twoK2Graph ↪g Hᶜ :=
        { toEmbedding :=
            ⟨fn2,
             fun x y h ↦ by
               rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
               · exact congrArg Sum.inl (e₀.injective (Subtype.ext h))
               · exact absurd
                   ((e₁ j₂).2.symm.trans ((congrArg Hᶜ.connectedComponentMk h.symm).trans
                     (e₀ i₁).2)) hc_ne
               · exact absurd
                   ((e₀ i₂).2.symm.trans ((congrArg Hᶜ.connectedComponentMk h.symm).trans
                     (e₁ j₁).2)) hc_ne.symm
               · exact congrArg Sum.inr (e₁.injective (Subtype.ext h))⟩
          map_rel_iff' {x y} := by
            change Hᶜ.Adj (fn2 x) (fn2 y) ↔ twoK2Graph.Adj x y
            rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
            · dsimp only [fn2]
              exact e₀.map_adj_iff.trans
                (by fin_cases i₁ <;> fin_cases i₂ <;> simp [pathGraph_adj])
            · simp only [fn2, not_twoK2Graph_adj_inl_inr, iff_false]
              intro hadj
              exact hc_ne.symm ((e₀ i₁).2.symm.trans
                ((ConnectedComponent.sound hadj.reachable).trans (e₁ j₂).2))
            · simp only [fn2, not_twoK2Graph_adj_inr_inl, iff_false]
              intro hadj
              exact hc_ne ((e₁ j₁).2.symm.trans
                ((ConnectedComponent.sound hadj.reachable).trans (e₀ i₂).2))
            · dsimp only [fn2]
              exact e₁.map_adj_iff.trans
                (by fin_cases j₁ <;> fin_cases j₂ <;> simp [pathGraph_adj]) }
      exact h2k2 ⟨emb2k2⟩
    obtain ⟨m, hm, ⟨em⟩⟩ := hcomp c₀
    have hm_eq : m = Fintype.card c₀.supp := by
      simpa using Fintype.card_congr em.toEquiv.symm
    let S := {c : Hᶜ.ConnectedComponent // c ≠ c₀}
    let n : ℕ := Fintype.card S
    let eS : S ≃ Fin n := Fintype.equivFin S
    have hbotIso : (⊥ : SimpleGraph S) ≃g (⊥ : SimpleGraph (Fin n)) :=
      { toEquiv := eS, map_rel_iff' := by simp }
    have hFc_iso : Hᶜ ≃g (pathGraph m) ⊕g (⊥ : SimpleGraph (Fin n)) :=
      (isoSumSingletonComponents c₀ huniq).trans (em.sumCongr hbotIso)
    have hm_le4 : m ≤ 4 := by
      by_contra! hm5
      let emb : twoK2Graph ↪g Hᶜ :=
        hFc_iso.symm.toEmbedding.comp
          (Embedding.sumInl.comp
            ((pathGraphEmbeddingOfLE hm5).comp twoK2GraphEmbeddingPathGraphFive))
      exact h2k2 ⟨emb⟩
    have hH_join : H ≃g (pathGraph m)ᶜ.join (⊤ : SimpleGraph (Fin n)) := by
      have hcc : H ≃g Hᶜᶜ :=
        { toEquiv := Equiv.refl W, map_rel_iff' := by simp }
      have hdeMorgan : ((pathGraph m) ⊕g (⊥ : SimpleGraph (Fin n)))ᶜ ≃g
          (pathGraph m)ᶜ.join (⊤ : SimpleGraph (Fin n)) :=
        { toEquiv := Equiv.refl (Fin m ⊕ Fin n)
          map_rel_iff' {x y} := by
            rcases x with a | b <;> rcases y with c | d <;> simp [compl_adj] }
      exact hcc.trans (hFc_iso.compl.trans hdeMorgan)
    refine ⟨n, ?_⟩
    rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl
    · right; right; left
      have hjoin_iso : (pathGraph 2)ᶜ.join (⊤ : SimpleGraph (Fin n)) ≃g
          completeGraphMinusEdge (n + 2) := by
        have hcc : completeGraphMinusEdge (n + 2) ≃g (completeGraphMinusEdge (n + 2))ᶜᶜ :=
          { toEquiv := Equiv.refl _, map_rel_iff' := by simp }
        have hsum_compl : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin n)))ᶜ ≃g
            (pathGraph 2)ᶜ.join (⊤ : SimpleGraph (Fin n)) :=
          { toEquiv := Equiv.refl _
            map_rel_iff' {x y} := by
              rcases x with a | b <;> rcases y with c | d
              · fin_cases a <;> fin_cases c <;> simp [compl_adj, pathGraph_adj]
              · fin_cases a <;> simp
              · fin_cases c <;> simp
              · simp }
        exact (hcc.trans ((completeGraphMinusEdgeComplIso n).compl.trans hsum_compl)).symm
      exact ⟨hH_join.trans hjoin_iso⟩
    · right; left
      let joinThree : ((pathGraph 3)ᶜ.join (⊤ : SimpleGraph (Fin n))) ≃g
          ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
            (⊤ : SimpleGraph (Fin n)) :=
        { toEquiv := pathGraphThreeComplIso.toEquiv.sumCongr (Equiv.refl (Fin n))
          map_rel_iff' {x y} := by
            rcases x with a | b <;> rcases y with c | d
            · exact pathGraphThreeComplIso.map_adj_iff
            · simp
            · simp
            · simp }
      exact ⟨hH_join.trans joinThree⟩
    · left
      let joinFour : ((pathGraph 4)ᶜ.join (⊤ : SimpleGraph (Fin n))) ≃g p4JoinClique n :=
        { toEquiv := pathGraphFourComplIso.symm.toEquiv.sumCongr (Equiv.refl (Fin n))
          map_rel_iff' {x y} := by
            rcases x with a | b <;> rcases y with c | d
            · exact pathGraphFourComplIso.symm.map_adj_iff
            · simp
            · simp
            · simp }
      exact ⟨hH_join.trans joinFour⟩
  · push Not at hex2
    let n : ℕ := Fintype.card W
    have hFc_bot : Hᶜ ≃g (⊥ : SimpleGraph (Fin n)) :=
      isoBotOfAllComponentsSubsingleton fun c ↦
        Fintype.card_le_one_iff_subsingleton.mp (by have := hex2 c; omega)
    have hH_top : H ≃g (⊤ : SimpleGraph (Fin n)) :=
      { toEquiv := hFc_bot.toEquiv
        map_rel_iff' {u v} := by
          have h := hFc_bot.map_adj_iff (v := u) (w := v)
          rw [compl_adj, bot_adj] at h
          rcases eq_or_ne u v with rfl | huv
          · simp
          · simp only [top_adj]
            refine ⟨fun _ ↦ ?_, fun _ ↦ hFc_bot.injective.ne huv⟩
            by_contra hna
            exact h.mpr ⟨huv, hna⟩ }
    exact ⟨Fintype.card W, Or.inr (Or.inr (Or.inr ⟨hH_top⟩))⟩

private def k2PlusK1EmbeddingPathGraphFour :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join (⊤ : SimpleGraph (Fin 0)) ↪g
      pathGraph 4 :=
  let fn : (Fin 2 ⊕ Fin 1) ⊕ Fin 0 → Fin 4 := fun
    | .inl (.inl 0) => 0
    | .inl (.inl 1) => 1
    | .inl (.inr 0) => 3
    | .inr j => j.elim0
  { toEmbedding := ⟨fn, fun x y h ↦ by
      rcases x with (a | b) | j <;> rcases y with (c | d) | k
      · fin_cases a <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;>
          simp [fn] at h ⊢
      · fin_cases a <;> fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;>
          simp [fn] at h
      · exact k.elim0
      · fin_cases b; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;>
          simp [fn] at h
      · fin_cases b; fin_cases d; rfl
      · exact k.elim0
      · exact j.elim0
      · exact j.elim0
      · exact j.elim0⟩
    map_rel_iff' {x y} := by
      change (pathGraph 4).Adj (fn x) (fn y) ↔
        (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
          (⊤ : SimpleGraph (Fin 0))).Adj x y
      rcases x with (a | b) | j <;> rcases y with (c | d) | k
      · fin_cases a <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;>
          simp [fn, pathGraph_adj]
      · fin_cases a <;> fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;>
          simp [fn, pathGraph_adj]
      · exact k.elim0
      · fin_cases b; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;>
          simp [fn, pathGraph_adj]
      · fin_cases b; fin_cases d; simp only [Fin.zero_eta] at *; simp [fn]
      · exact k.elim0
      · exact j.elim0
      · exact j.elim0
      · exact j.elim0 }

private def completeGraphMinusEdgeTwoEmbeddingFour :
    completeGraphMinusEdge 2 ↪g pathGraph 4 :=
  let fn : Fin 2 → Fin 4 := fun | 0 => 0 | 1 => 2
  { toEmbedding := ⟨fn, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [fn] at h ⊢⟩
    map_rel_iff' {i j} := by
      change (pathGraph 4).Adj (fn i) (fn j) ↔ (completeGraphMinusEdge 2).Adj i j
      fin_cases i <;> fin_cases j <;> simp [fn, pathGraph_adj] }

private def completeGraphMinusEdgeThreeEmbeddingFour :
    completeGraphMinusEdge 3 ↪g pathGraph 4 :=
  let fn : Fin 3 → Fin 4 := fun | 0 => 0 | 1 => 2 | 2 => 1
  { toEmbedding := ⟨fn, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [fn] at h ⊢⟩
    map_rel_iff' {i j} := by
      change (pathGraph 4).Adj (fn i) (fn j) ↔ (completeGraphMinusEdge 3).Adj i j
      fin_cases i <;> fin_cases j <;> simp [fn, pathGraph_adj] }

private def topEmbeddingPathGraphFourOfLeTwo {n : ℕ} (hn : n ≤ 2) :
    (⊤ : SimpleGraph (Fin n)) ↪g pathGraph 4 :=
  let fn : Fin n → Fin 4 := fun i ↦ ⟨i.val, by omega⟩
  { toEmbedding := ⟨fn, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    map_rel_iff' {i j} := by
      change (pathGraph 4).Adj (fn i) (fn j) ↔ (⊤ : SimpleGraph (Fin n)).Adj i j
      simp only [fn, pathGraph_adj, top_adj]
      omega }

/-- **Refined classification when `H` is not an induced subgraph of `P₄` (`\label{sec:pre}`,
lines 249–250)**: adding `¬ (H ⊴ pathGraph 4)` to `compl_linearForest_fourCycleFree_cases`
eliminates the small induced subgraphs of `P₄` and leaves `K_n` (`n ≥ 3`), `K_n - e` (`n ≥ 4`),
the paw graph, `P₄ ∨ K_n` (`n ≥ 1`), and `(K₂ + K₁) ∨ K_{n+1}` (`n ≥ 1`). -/
theorem compl_linearForest_fourCycleFree_not_p4_cases
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hLF : Hᶜ.IsLinearForest) (hC4 : H.IsInducedSubgraphFree (cycleGraph 4))
    (hnot_p4 : ¬ (H ⊴ pathGraph 4)) :
    (∃ n ≥ 3, Nonempty (H ≃g (⊤ : SimpleGraph (Fin n)))) ∨
    (∃ n ≥ 4, Nonempty (H ≃g completeGraphMinusEdge n)) ∨
    Nonempty (H ≃g pawGraph) ∨
    (∃ n ≥ 1,
      Nonempty (H ≃g p4JoinClique n) ∨
      Nonempty (H ≃g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
        (⊤ : SimpleGraph (Fin (n + 1))))) := by
  obtain ⟨_, n, hcases⟩ := compl_linearForest_fourCycleFree_cases hLF hC4
  rcases hcases with h1 | h2 | h3 | h4
  · obtain ⟨e⟩ := h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd ⟨p4JoinCliqueZeroIso.toEmbedding.comp e.toEmbedding⟩ hnot_p4
    · exact Or.inr (Or.inr (Or.inr ⟨n, hn, Or.inl ⟨e⟩⟩))
  · obtain ⟨e⟩ := h2
    rcases n with _ | _ | m
    · exact absurd ⟨k2PlusK1EmbeddingPathGraphFour.comp e.toEmbedding⟩ hnot_p4
    · have hpaw : H ≃g pawGraph := by
        let eLeft : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))) ≃g
            (pathGraph 2 ⊕g pathGraph 1) :=
          { toEquiv := Equiv.refl (Fin 2 ⊕ Fin 1)
            map_rel_iff' {x y} := by
              rcases x with a | b <;> rcases y with c | d
              · fin_cases a <;> fin_cases c <;> simp [pathGraph_adj]
              · fin_cases a <;> fin_cases d <;> simp
              · fin_cases b; fin_cases c <;> simp
              · fin_cases b; fin_cases d; simp }
        let joinPaw :
            (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
              (⊤ : SimpleGraph (Fin 1))) ≃g
            ((pathGraph 2 ⊕g pathGraph 1).join (pathGraph 1)) :=
          { toEquiv := eLeft.toEquiv.sumCongr (Equiv.refl (Fin 1))
            map_rel_iff' {x y} := by
              rcases x with a | b <;> rcases y with c | d
              · exact eLeft.map_adj_iff
              · simp
              · simp
              · fin_cases b; fin_cases d; simp }
        exact e.trans (joinPaw.trans pawGraphIsoJoinSumPathGraph.symm)
      exact Or.inr (Or.inr (Or.inl ⟨hpaw⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨m + 1, by omega, Or.inr ⟨e⟩⟩))
  · obtain ⟨e⟩ := h3
    rcases n with _ | _ | m
    · exact absurd ⟨completeGraphMinusEdgeTwoEmbeddingFour.comp e.toEmbedding⟩ hnot_p4
    · exact absurd ⟨completeGraphMinusEdgeThreeEmbeddingFour.comp e.toEmbedding⟩ hnot_p4
    · exact Or.inr (Or.inl ⟨m + 4, by omega, ⟨e⟩⟩)
  · obtain ⟨e⟩ := h4
    by_cases hn : n ≤ 2
    · exact absurd ⟨(topEmbeddingPathGraphFourOfLeTwo hn).comp e.toEmbedding⟩ hnot_p4
    · exact Or.inl ⟨n, by omega, ⟨e⟩⟩

end LinearForestComplementClassification

end Papers.arxiv_2303_18003
