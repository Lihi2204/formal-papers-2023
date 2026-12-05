module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dheer Noal Desai, "Spectral Turán problems
   for intersecting even cycles", arXiv:2303.15635, https://arxiv.org/abs/2303.15635, DOI:
   https://doi.org/10.1016/j.laa.2023.11.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2303_15635.IntersectingCycles

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Templates, Auxiliary Constants, and Vertex Partition Sets (`arXiv:2303.15635`)

This module re-exports `Papers.arxiv_2303_15635.IntersectingCycles` and defines the spectral
extremal graph templates, auxiliary positive constants, Perron-weight and distance-layer vertex
subsets, and common-neighborhood / exceptional vertex partitions used in Dheer Noal Desai,
*Spectral Turán problems for intersecting even cycles* (`main.tex`),
under standard Lean axioms.

## Main declarations

- **Extremal templates**: `maxMatchingGraph` ($M_k$), `oneEdgeGraph`, `snkGraph` ($S_{n,k}$),
  `snkPlusGraph` ($S_{n,k}^+$), `fnkGraph` ($F_{n,k}$), `pathThreeHeadGraph`, `twoK2HeadGraph`,
  `kabPathGraph` ($K_{a,b}^p$), `kabMatchGraph` ($K_{a,b}^m$), together with vertex/edge counts
  and connectedness.
- **Auxiliary constants & vertex subsets**: `sectionTwoBounds` (with existence witness
  `exists_sectionTwoBounds`), `largeWeightSet`, `smallWeightSet`, `midWeightSet`,
  `veryLargeWeightSet`, `aboveWeightSet`, `distLayer`, `distLayerIn`, and `degIn`.
- **Common neighborhood & exceptional set**: `commonRSet` ($R$), `exceptionalSet` ($\mathcal{E}$),
  `disjoint_commonRSet`, `pairwise_disjoint_veryLarge_commonR_exceptional`,
  `veryLarge_union_commonR_union_exceptional_eq_univ`, and
  `card_veryLarge_add_card_commonR_add_card_exceptional`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`lines 123–126`): `maxMatchingGraph`, `snkGraph`, `snkPlusGraph`, `fnkGraph`.
- Section 2 (`lines 192–212`): `sectionTwoBounds`,
  `exists_sectionTwoBounds`, `largeWeightSet`, `smallWeightSet`, `midWeightSet`,
  `veryLargeWeightSet`, `aboveWeightSet`, `distLayer`, `distLayerIn`, `degIn`.
- Section 4 (`lines 681–696`): `commonRSet`, `exceptionalSet`, `kabPathGraph`, `kabMatchGraph`.

## Formalization Notes

None in this module; source statement notes are documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2303_15635

open Finset SimpleGraph

/-! ### 1. Spectral Extremal Graph Templates ($M_k$, $S_{n,k}$, $S_{n,k}^+$, $F_{n,k}$,
$K_{a,b}^p$, $K_{a,b}^m$) -/

section ExtremalTemplates

/-- A maximal matching $M_k = \lfloor k / 2 \rfloor K_2 \cup (k \bmod 2) K_1$ on `Fin k`. -/
def maxMatchingGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i.1 / 2 = j.1 / 2 ∧ i ≠ j
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

theorem maxMatchingGraph_def (k : ℕ) :
    (maxMatchingGraph k).Adj = fun i j ↦ i.1 / 2 = j.1 / 2 ∧ i ≠ j :=
  rfl

/-- Decidability of adjacency in `maxMatchingGraph`. -/
instance instDecidableRelMaxMatchingGraphAdj (k : ℕ) :
    DecidableRel (maxMatchingGraph k).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

@[simp, grind =]
theorem maxMatchingGraph_adj {k : ℕ} {i j : Fin k} :
    (maxMatchingGraph k).Adj i j ↔ i.1 / 2 = j.1 / 2 ∧ i ≠ j :=
  Iff.rfl

/-- Every vertex in `maxMatchingGraph k` has degree at most `1`. -/
theorem degree_maxMatchingGraph_le_one (k : ℕ) (i : Fin k) :
    (maxMatchingGraph k).degree i ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  let partner : ℕ := if i.1 % 2 = 0 then min (i.1 + 1) (k - 1) else i.1 - 1
  have hpartner : partner < k := by
    dsimp [partner]; split_ifs <;> [exact min_lt_of_right_lt (Nat.sub_lt i.pos one_pos); omega]
  have hsub : (maxMatchingGraph k).neighborFinset i ⊆ {⟨partner, hpartner⟩} := by
    intro j hj
    rw [mem_neighborFinset, maxMatchingGraph_adj, ne_eq, Fin.ext_iff] at hj
    simp only [Finset.mem_singleton, Fin.ext_iff, partner]
    have hjk : j.1 < k := j.2
    rcases hj with ⟨hdiv, hne⟩
    split_ifs <;> omega
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

/-- Exact edge count `k / 2` of `maxMatchingGraph k`. -/
theorem card_edgeFinset_maxMatchingGraph (k : ℕ) :
    (maxMatchingGraph k).edgeFinset.card = k / 2 := by
  have hdeg : ∀ i : Fin k, (maxMatchingGraph k).degree i =
      if i.1 % 2 = 0 ∧ i.1 + 1 < k ∨ i.1 % 2 = 1 then 1 else 0 := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    split_ifs with h
    · have hj_lt : (if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1) < k := by
        rcases h with ⟨_, hlt⟩ | h1 <;> split_ifs <;> omega
      let j : Fin k := ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, hj_lt⟩
      have hset : (maxMatchingGraph k).neighborFinset i = {j} := by
        ext x
        simp only [mem_neighborFinset, maxMatchingGraph_adj, Finset.mem_singleton, Fin.ext_iff, j]
        have hx : x.1 < k := x.2
        split_ifs <;> omega
      rw [hset, Finset.card_singleton]
    · have hset : (maxMatchingGraph k).neighborFinset i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_neighborFinset, maxMatchingGraph_adj, ne_eq, Fin.ext_iff] at hx
        have hxlt : x.1 < k := x.2
        omega
      rw [hset, Finset.card_empty]
  have hsum := (maxMatchingGraph k).sum_degrees_eq_twice_card_edges
  have hsum_val : ∑ i : Fin k, (maxMatchingGraph k).degree i = 2 * (k / 2) := by
    have hcount : ∑ i : Fin k, (maxMatchingGraph k).degree i =
        #(Finset.univ.filter fun i : Fin k ↦ i.1 % 2 = 0 ∧ i.1 + 1 < k ∨ i.1 % 2 = 1) := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦ hdeg i
    rw [hcount]
    have hbij : #(Finset.univ.filter fun i : Fin k ↦ i.1 % 2 = 0 ∧ i.1 + 1 < k ∨ i.1 % 2 = 1) =
        #(Finset.univ : Finset (Fin (k / 2) × Bool)) := by
      refine Finset.card_bij
        (fun i hi ↦ (⟨i.1 / 2, by
          have hi' := (Finset.mem_filter.mp hi).2
          have hik : i.1 < k := i.2
          omega⟩, decide (i.1 % 2 = 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb hEq ↦ by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have h1 := congrArg (fun p : Fin (k / 2) × Bool ↦ p.1.1) hEq
          dsimp only at h1
          have h2 := congrArg (fun p : Fin (k / 2) × Bool ↦ p.2) hEq
          simp only [decide_eq_decide] at h2
          have hmod : a.1 % 2 = b.1 % 2 := by
            by_cases ha1 : a.1 % 2 = 1
            · have hb1 := h2.mp ha1; omega
            · have hb1 : b.1 % 2 ≠ 1 := fun hb1 ↦ ha1 (h2.mpr hb1)
              omega
          exact Fin.ext (by omega))
        (fun ⟨m, b⟩ _ ↦ ⟨⟨2 * m.1 + if b then 1 else 0, by
          have hm : m.1 < k / 2 := m.2
          cases b <;> simp <;> omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hm : m.1 < k / 2 := m.2
            cases b
            · simp; omega
            · simp⟩,
          by
            cases b
            · simp
            · simp [Prod.ext_iff, Fin.ext_iff]; omega⟩)
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  omega

/-- Single-edge graph on `Fin m` having edge `{0, 1}` when `2 ≤ m`, and edgeless when `m < 2`. -/
def oneEdgeGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)
  symm.symm _ _ h := h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)
  loopless.irrefl _ h := by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega

theorem oneEdgeGraph_def (m : ℕ) :
    (oneEdgeGraph m).Adj = fun i j ↦ (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) :=
  rfl

/-- Decidability of adjacency in `oneEdgeGraph`. -/
instance instDecidableRelOneEdgeGraphAdj (m : ℕ) : DecidableRel (oneEdgeGraph m).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

@[simp, grind =]
theorem oneEdgeGraph_adj {m : ℕ} {i j : Fin m} :
    (oneEdgeGraph m).Adj i j ↔ (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) :=
  Iff.rfl

/-- `oneEdgeGraph m ≤ maxMatchingGraph m`. -/
theorem oneEdgeGraph_le_maxMatchingGraph (m : ℕ) : oneEdgeGraph m ≤ maxMatchingGraph m := by
  intro i j hij
  rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
    exact ⟨by omega, fun h ↦ by have := congrArg Fin.val h; omega⟩

/-- Exact edge count of `oneEdgeGraph m`: `1` when `2 ≤ m`, and `0` otherwise. -/
theorem card_edgeFinset_oneEdgeGraph (m : ℕ) :
    (oneEdgeGraph m).edgeFinset.card = if 2 ≤ m then 1 else 0 := by
  split_ifs with hm
  · have hset : (oneEdgeGraph m).edgeFinset = {s(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
      ext e
      refine Sym2.ind (fun a b ↦ ?_) e
      simp only [mem_edgeFinset, mem_edgeSet, oneEdgeGraph_adj, Finset.mem_singleton,
        Sym2.eq_iff, Fin.ext_iff]
    rw [hset, Finset.card_singleton]
  · have hbot : oneEdgeGraph m = ⊥ := by
      ext i j
      simp only [oneEdgeGraph_adj, bot_adj, iff_false]
      have hi : i.1 < m := i.2
      have hj : j.1 < m := j.2
      omega
    simp [hbot]

/-- When `2 ≤ m`, `oneEdgeGraph m` has exactly `1` edge. -/
theorem card_edgeFinset_oneEdgeGraph_of_le {m : ℕ} (hm : 2 ≤ m) :
    (oneEdgeGraph m).edgeFinset.card = 1 := by
  simp [card_edgeFinset_oneEdgeGraph, hm]

private lemma degree_join_inl {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (u : V) :
    (G.join H).degree (.inl u) = G.degree u + Fintype.card W := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hset : (G.join H).neighborFinset (.inl u) =
      (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset W).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    cases x <;> simp [mem_neighborFinset]
  have hdisj : Disjoint ((G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset W).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    simp
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_univ]

private lemma degree_join_inr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (w : W) :
    (G.join H).degree (.inr w) = H.degree w + Fintype.card V := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hset : (G.join H).neighborFinset (.inr w) =
      (Finset.univ : Finset V).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    cases x <;> simp [mem_neighborFinset]
  have hdisj : Disjoint ((Finset.univ : Finset V).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    simp
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_univ, add_comm]

private lemma card_edgeFinset_join {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.join H).edgeFinset.card =
      G.edgeFinset.card + H.edgeFinset.card + Fintype.card V * Fintype.card W := by
  have h2 : 2 * (G.join H).edgeFinset.card =
      2 * (G.edgeFinset.card + H.edgeFinset.card + Fintype.card V * Fintype.card W) := by
    rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
    simp_rw [degree_join_inl, degree_join_inr, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, sum_degrees_eq_twice_card_edges]
    ring
  omega

/-- The graph $S_{n,k} := K_k \vee (n - k) K_1$ on `Fin k ⊕ Fin (n - k)`. -/
def snkGraph (n k : ℕ) : SimpleGraph (Fin k ⊕ Fin (n - k)) :=
  (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))

/-- The graph $S_{n,k}^+$ obtained by adding one edge to the independent set of $S_{n,k}$. -/
def snkPlusGraph (n k : ℕ) : SimpleGraph (Fin k ⊕ Fin (n - k)) :=
  (⊤ : SimpleGraph (Fin k)).join (oneEdgeGraph (n - k))

/-- The graph $F_{n,k} := K_k \vee M_{n - k}$ obtained by adding a maximal matching to the
independent set of $S_{n,k}$. -/
def fnkGraph (n k : ℕ) : SimpleGraph (Fin k ⊕ Fin (n - k)) :=
  (⊤ : SimpleGraph (Fin k)).join (maxMatchingGraph (n - k))

/-- Decidability of adjacency in `snkGraph`. -/
instance instDecidableRelSnkGraphAdj (n k : ℕ) : DecidableRel (snkGraph n k).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin k)) (⊥ : SimpleGraph (Fin (n - k)))

/-- Decidability of adjacency in `snkPlusGraph`. -/
instance instDecidableRelSnkPlusGraphAdj (n k : ℕ) : DecidableRel (snkPlusGraph n k).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin k)) (oneEdgeGraph (n - k))

/-- Decidability of adjacency in `fnkGraph`. -/
instance instDecidableRelFnkGraphAdj (n k : ℕ) : DecidableRel (fnkGraph n k).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin k)) (maxMatchingGraph (n - k))

theorem snkGraph_def (n k : ℕ) :
    snkGraph n k = (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))) := rfl

theorem snkPlusGraph_def (n k : ℕ) :
    snkPlusGraph n k = (⊤ : SimpleGraph (Fin k)).join (oneEdgeGraph (n - k)) := rfl

theorem fnkGraph_def (n k : ℕ) :
    fnkGraph n k = (⊤ : SimpleGraph (Fin k)).join (maxMatchingGraph (n - k)) := rfl

@[simp, grind =]
theorem snkGraph_adj_inl_inl {n k : ℕ} {a b : Fin k} :
    (snkGraph n k).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp]
theorem not_snkGraph_adj_inr_inr {n k : ℕ} {a b : Fin (n - k)} :
    ¬ (snkGraph n k).Adj (.inr a) (.inr b) := id

@[simp, grind .]
theorem snkGraph_adj_inl_inr {n k : ℕ} (a : Fin k) (b : Fin (n - k)) :
    (snkGraph n k).Adj (.inl a) (.inr b) := trivial

@[simp, grind .]
theorem snkGraph_adj_inr_inl {n k : ℕ} (b : Fin (n - k)) (a : Fin k) :
    (snkGraph n k).Adj (.inr b) (.inl a) := trivial

@[simp, grind =]
theorem snkPlusGraph_adj_inl_inl {n k : ℕ} {a b : Fin k} :
    (snkPlusGraph n k).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp, grind =]
theorem snkPlusGraph_adj_inr_inr {n k : ℕ} {a b : Fin (n - k)} :
    (snkPlusGraph n k).Adj (.inr a) (.inr b) ↔
      (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0) := Iff.rfl

@[simp, grind .]
theorem snkPlusGraph_adj_inl_inr {n k : ℕ} (a : Fin k) (b : Fin (n - k)) :
    (snkPlusGraph n k).Adj (.inl a) (.inr b) := trivial

@[simp, grind .]
theorem snkPlusGraph_adj_inr_inl {n k : ℕ} (b : Fin (n - k)) (a : Fin k) :
    (snkPlusGraph n k).Adj (.inr b) (.inl a) := trivial

@[simp, grind =]
theorem fnkGraph_adj_inl_inl {n k : ℕ} {a b : Fin k} :
    (fnkGraph n k).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp, grind =]
theorem fnkGraph_adj_inr_inr {n k : ℕ} {a b : Fin (n - k)} :
    (fnkGraph n k).Adj (.inr a) (.inr b) ↔ a.1 / 2 = b.1 / 2 ∧ a ≠ b := Iff.rfl

@[simp, grind .]
theorem fnkGraph_adj_inl_inr {n k : ℕ} (a : Fin k) (b : Fin (n - k)) :
    (fnkGraph n k).Adj (.inl a) (.inr b) := trivial

@[simp, grind .]
theorem fnkGraph_adj_inr_inl {n k : ℕ} (b : Fin (n - k)) (a : Fin k) :
    (fnkGraph n k).Adj (.inr b) (.inl a) := trivial

/-- `snkGraph n k` is a spanning subgraph of `snkPlusGraph n k`. -/
theorem snkGraph_le_snkPlusGraph (n k : ℕ) : snkGraph n k ≤ snkPlusGraph n k := by
  rintro (a | b) (a' | b') h
  · exact h
  · exact h
  · exact h
  · exact False.elim h

/-- `snkPlusGraph n k` is a spanning subgraph of `fnkGraph n k`. -/
theorem snkPlusGraph_le_fnkGraph (n k : ℕ) : snkPlusGraph n k ≤ fnkGraph n k := by
  rintro (a | b) (a' | b') h
  · exact h
  · exact h
  · exact h
  · exact oneEdgeGraph_le_maxMatchingGraph (n - k) h

/-- Vertex count `n` of `snkGraph n k` when `k ≤ n`. -/
theorem card_snkGraph {n k : ℕ} (hk : k ≤ n) :
    Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
  simp [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Vertex count `n` of `fnkGraph n k` (and `snkPlusGraph n k`) when `k ≤ n`. -/
theorem card_fnkGraph {n k : ℕ} (hk : k ≤ n) :
    Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Exact edge count of `snkGraph n k`. -/
theorem card_edgeFinset_snkGraph (n k : ℕ) :
    (snkGraph n k).edgeFinset.card = k.choose 2 + k * (n - k) := by
  have h := card_edgeFinset_join (G := (⊤ : SimpleGraph (Fin k)))
    (H := (⊥ : SimpleGraph (Fin (n - k))))
  have hbot : ∀ {inst : Fintype ↑(⊥ : SimpleGraph (Fin (n - k))).edgeSet},
      (@edgeFinset _ (⊥ : SimpleGraph (Fin (n - k))) inst).card = 0 := by
    intro inst
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    simp at he
  rw [card_edgeFinset_top_eq_card_choose_two, hbot, Fintype.card_fin, Fintype.card_fin,
    add_zero] at h
  have h' : (snkGraph n k).edgeFinset.card =
      ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))).edgeFinset.card := by
    convert rfl
    exact (snkGraph_def n k).symm
  omega

/-- Exact edge count of `snkPlusGraph n k`. -/
theorem card_edgeFinset_snkPlusGraph (n k : ℕ) :
    (snkPlusGraph n k).edgeFinset.card =
      k.choose 2 + k * (n - k) + if 2 ≤ n - k then 1 else 0 := by
  have h := card_edgeFinset_join (G := (⊤ : SimpleGraph (Fin k)))
    (H := oneEdgeGraph (n - k))
  rw [card_edgeFinset_top_eq_card_choose_two, card_edgeFinset_oneEdgeGraph,
    Fintype.card_fin, Fintype.card_fin] at h
  have h' : (snkPlusGraph n k).edgeFinset.card =
      ((⊤ : SimpleGraph (Fin k)).join (oneEdgeGraph (n - k))).edgeFinset.card := by
    convert rfl
    exact (snkPlusGraph_def n k).symm
  omega

/-- Exact edge count of `snkPlusGraph n k` when `k + 2 ≤ n`. -/
theorem card_edgeFinset_snkPlusGraph_of_le {n k : ℕ} (hk : k + 2 ≤ n) :
    (snkPlusGraph n k).edgeFinset.card = k.choose 2 + k * (n - k) + 1 := by
  simp [card_edgeFinset_snkPlusGraph, (by omega : 2 ≤ n - k)]

/-- Exact edge count of `fnkGraph n k`. -/
theorem card_edgeFinset_fnkGraph (n k : ℕ) :
    (fnkGraph n k).edgeFinset.card = k.choose 2 + k * (n - k) + (n - k) / 2 := by
  have h := card_edgeFinset_join (G := (⊤ : SimpleGraph (Fin k)))
    (H := maxMatchingGraph (n - k))
  rw [card_edgeFinset_top_eq_card_choose_two, card_edgeFinset_maxMatchingGraph,
    Fintype.card_fin, Fintype.card_fin] at h
  have h' : (fnkGraph n k).edgeFinset.card =
      ((⊤ : SimpleGraph (Fin k)).join (maxMatchingGraph (n - k))).edgeFinset.card := by
    convert rfl
    exact (fnkGraph_def n k).symm
  omega

/-- `snkGraph n k` is connected for `1 ≤ k`. -/
theorem connected_snkGraph {n k : ℕ} (hk : 1 ≤ k) : (snkGraph n k).Connected := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  rcases u with a | b <;> rcases v with a' | b'
  · by_cases ha : a = a'
    · subst ha; exact Reachable.refl _
    · exact Adj.reachable ha
  · exact Adj.reachable trivial
  · exact Adj.reachable trivial
  · exact (Adj.reachable (snkGraph_adj_inr_inl b ⟨0, hk⟩)).trans
      (Adj.reachable (snkGraph_adj_inl_inr ⟨0, hk⟩ b'))

/-- `snkPlusGraph n k` is connected for `1 ≤ k`. -/
theorem connected_snkPlusGraph {n k : ℕ} (hk : 1 ≤ k) : (snkPlusGraph n k).Connected :=
  (connected_snkGraph hk).mono (snkGraph_le_snkPlusGraph n k)

/-- `fnkGraph n k` is connected for `1 ≤ k`. -/
theorem connected_fnkGraph {n k : ℕ} (hk : 1 ≤ k) : (fnkGraph n k).Connected :=
  (connected_snkPlusGraph hk).mono (snkPlusGraph_le_fnkGraph n k)

/-- Graph on `Fin b` containing the 3-vertex path `0 ~ 1 ~ 2` (when `3 ≤ b`). -/
def pathThreeHeadGraph (b : ℕ) : SimpleGraph (Fin b) where
  Adj i j := (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
    (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1)
  symm.symm _ _ h := by tauto
  loopless.irrefl _ h := by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> omega

theorem pathThreeHeadGraph_def (b : ℕ) :
    (pathThreeHeadGraph b).Adj = fun i j ↦ (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
      (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) :=
  rfl

@[simp, grind =]
theorem pathThreeHeadGraph_adj {b : ℕ} {i j : Fin b} :
    (pathThreeHeadGraph b).Adj i j ↔
      (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
      (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) :=
  Iff.rfl

/-- Graph on `Fin b` containing the 2-edge matching `0 ~ 1, 2 ~ 3` (when `4 ≤ b`). -/
def twoK2HeadGraph (b : ℕ) : SimpleGraph (Fin b) where
  Adj i j := (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
    (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2)
  symm.symm _ _ h := by tauto
  loopless.irrefl _ h := by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h2, h3⟩ | ⟨h3, h2⟩ <;> omega

theorem twoK2HeadGraph_def (b : ℕ) :
    (twoK2HeadGraph b).Adj = fun i j ↦ (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
      (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) :=
  rfl

@[simp, grind =]
theorem twoK2HeadGraph_adj {b : ℕ} {i j : Fin b} :
    (twoK2HeadGraph b).Adj i j ↔
      (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
      (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) :=
  Iff.rfl

/-- Decidability of adjacency in `pathThreeHeadGraph`. -/
instance instDecidableRelPathThreeHeadGraphAdj (b : ℕ) : DecidableRel (pathThreeHeadGraph b).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- Decidability of adjacency in `twoK2HeadGraph`. -/
instance instDecidableRelTwoK2HeadGraphAdj (b : ℕ) : DecidableRel (twoK2HeadGraph b).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- The almost-bipartite graph $K_{a,b}^p = a K_1 \vee ((b - 3) K_1 \cup P_3)$ obtained from
$K_{a,b}$ by adding a 3-vertex path inside the right part. -/
def kabPathGraph (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) :=
  (⊥ : SimpleGraph (Fin a)).join (pathThreeHeadGraph b)

/-- The almost-bipartite graph $K_{a,b}^m = a K_1 \vee ((b - 4) K_1 \cup 2 K_2)$ obtained from
$K_{a,b}$ by adding a two-edge matching inside the right part. -/
def kabMatchGraph (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) :=
  (⊥ : SimpleGraph (Fin a)).join (twoK2HeadGraph b)

theorem kabPathGraph_def (a b : ℕ) :
    kabPathGraph a b = (⊥ : SimpleGraph (Fin a)).join (pathThreeHeadGraph b) :=
  rfl

theorem kabMatchGraph_def (a b : ℕ) :
    kabMatchGraph a b = (⊥ : SimpleGraph (Fin a)).join (twoK2HeadGraph b) :=
  rfl

/-- Decidability of adjacency in `kabPathGraph`. -/
instance instDecidableRelKabPathGraphAdj (a b : ℕ) : DecidableRel (kabPathGraph a b).Adj :=
  instDecidableRelJoinAdj (⊥ : SimpleGraph (Fin a)) (pathThreeHeadGraph b)

/-- Decidability of adjacency in `kabMatchGraph`. -/
instance instDecidableRelKabMatchGraphAdj (a b : ℕ) : DecidableRel (kabMatchGraph a b).Adj :=
  instDecidableRelJoinAdj (⊥ : SimpleGraph (Fin a)) (twoK2HeadGraph b)

@[simp]
theorem not_kabPathGraph_adj_inl_inl {a b : ℕ} {u v : Fin a} :
    ¬ (kabPathGraph a b).Adj (.inl u) (.inl v) := id

@[simp, grind =]
theorem kabPathGraph_adj_inr_inr {a b : ℕ} {u v : Fin b} :
    (kabPathGraph a b).Adj (.inr u) (.inr v) ↔
      (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
      (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) := Iff.rfl

@[simp, grind .]
theorem kabPathGraph_adj_inl_inr {a b : ℕ} (u : Fin a) (v : Fin b) :
    (kabPathGraph a b).Adj (.inl u) (.inr v) := trivial

@[simp, grind .]
theorem kabPathGraph_adj_inr_inl {a b : ℕ} (v : Fin b) (u : Fin a) :
    (kabPathGraph a b).Adj (.inr v) (.inl u) := trivial

@[simp]
theorem not_kabMatchGraph_adj_inl_inl {a b : ℕ} {u v : Fin a} :
    ¬ (kabMatchGraph a b).Adj (.inl u) (.inl v) := id

@[simp, grind =]
theorem kabMatchGraph_adj_inr_inr {a b : ℕ} {u v : Fin b} :
    (kabMatchGraph a b).Adj (.inr u) (.inr v) ↔
      (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
      (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2) := Iff.rfl

@[simp, grind .]
theorem kabMatchGraph_adj_inl_inr {a b : ℕ} (u : Fin a) (v : Fin b) :
    (kabMatchGraph a b).Adj (.inl u) (.inr v) := trivial

@[simp, grind .]
theorem kabMatchGraph_adj_inr_inl {a b : ℕ} (v : Fin b) (u : Fin a) :
    (kabMatchGraph a b).Adj (.inr v) (.inl u) := trivial

end ExtremalTemplates

/-! ### 2. Auxiliary Constants, Weight Layers, Distance Layers, and Partition Sets -/

section SectionTwoNotation

/-- Predicate characterizing the positive auxiliary constants `(η, ε, α)` satisfying the standing
parameter inequalities associated with `(κ, t)`. -/
def sectionTwoBounds (κ t : ℕ) (η ε α : ℝ) : Prop :=
  0 < η ∧ 0 < ε ∧ 0 < α ∧
  η < 1 / (10 * (κ : ℝ)) ∧
  η < ((1 - 4 / (5 * (κ : ℝ))) * ((κ : ℝ) - 1 / (16 * (κ : ℝ) ^ 2)) - ((κ : ℝ) - 1)) /
    ((κ + t : ℕ) : ℝ) ∧
  ε < η ∧ ε < η / 2 ∧ ε < 1 / (16 * (κ : ℝ) ^ 3) ∧ ε < η / (32 * (κ : ℝ) ^ 3 + 2) ∧
  α < η ∧ α < ε ^ 2 / (20 * (κ : ℝ))

theorem sectionTwoBounds_def (κ t : ℕ) (η ε α : ℝ) :
    sectionTwoBounds κ t η ε α =
      (0 < η ∧ 0 < ε ∧ 0 < α ∧
      η < 1 / (10 * (κ : ℝ)) ∧
      η < ((1 - 4 / (5 * (κ : ℝ))) * ((κ : ℝ) - 1 / (16 * (κ : ℝ) ^ 2)) - ((κ : ℝ) - 1)) /
        ((κ + t : ℕ) : ℝ) ∧
      ε < η ∧ ε < η / 2 ∧ ε < 1 / (16 * (κ : ℝ) ^ 3) ∧ ε < η / (32 * (κ : ℝ) ^ 3 + 2) ∧
      α < η ∧ α < ε ^ 2 / (20 * (κ : ℝ))) :=
  rfl

@[simp, grind =]
theorem sectionTwoBounds_iff {κ t : ℕ} {η ε α : ℝ} :
    sectionTwoBounds κ t η ε α ↔
      0 < η ∧ 0 < ε ∧ 0 < α ∧
      η < 1 / (10 * (κ : ℝ)) ∧
      η < ((1 - 4 / (5 * (κ : ℝ))) * ((κ : ℝ) - 1 / (16 * (κ : ℝ) ^ 2)) - ((κ : ℝ) - 1)) /
        ((κ + t : ℕ) : ℝ) ∧
      ε < η ∧ ε < η / 2 ∧ ε < 1 / (16 * (κ : ℝ) ^ 3) ∧ ε < η / (32 * (κ : ℝ) ^ 3 + 2) ∧
      α < η ∧ α < ε ^ 2 / (20 * (κ : ℝ)) :=
  Iff.rfl

/-- For any integers `1 ≤ κ` and `1 ≤ t`, there exist constants `(η, ε, α)` satisfying
`sectionTwoBounds κ t η ε α`. -/
theorem exists_sectionTwoBounds {κ t : ℕ} (hκ : 1 ≤ κ) (ht : 1 ≤ t) :
    ∃ η ε α : ℝ, sectionTwoBounds κ t η ε α := by
  have hκR : (1 : ℝ) ≤ (κ : ℝ) := Nat.one_le_cast.mpr hκ
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by linarith
  have hnum_pos : 0 < (1 - 4 / (5 * (κ : ℝ))) * ((κ : ℝ) - 1 / (16 * (κ : ℝ) ^ 2)) -
      ((κ : ℝ) - 1) := by
    have hmul : (1 - 4 / (5 * (κ : ℝ))) * ((κ : ℝ) - 1 / (16 * (κ : ℝ) ^ 2)) - ((κ : ℝ) - 1) =
        (16 * (κ : ℝ) ^ 3 - 5 * (κ : ℝ) + 4) / (80 * (κ : ℝ) ^ 3) := by
      field_simp
      ring
    rw [hmul]
    have h1 : 5 * (κ : ℝ) ≤ 5 * (κ : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hκR (by decide)) (by norm_num)
    have hpos : 0 < 16 * (κ : ℝ) ^ 3 - 5 * (κ : ℝ) + 4 := by
      have hpow : (1 : ℝ) ≤ (κ : ℝ) ^ 3 := one_le_pow₀ hκR
      linarith
    exact div_pos hpos (by positivity)
  let Bη : ℝ := min (1 / (10 * (κ : ℝ)))
    (((1 - 4 / (5 * (κ : ℝ))) * ((κ : ℝ) - 1 / (16 * (κ : ℝ) ^ 2)) - ((κ : ℝ) - 1)) /
      ((κ + t : ℕ) : ℝ))
  have hkt : (0 : ℝ) < ((κ + t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < κ + t)
  have hBη : 0 < Bη := lt_min (by positivity) (div_pos hnum_pos hkt)
  let η : ℝ := Bη / 2
  have hη : 0 < η := by positivity
  let Bε : ℝ := min η (min (η / 2) (min (1 / (16 * (κ : ℝ) ^ 3)) (η / (32 * (κ : ℝ) ^ 3 + 2))))
  have hBε : 0 < Bε := lt_min hη (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let ε : ℝ := Bε / 2
  have hε : 0 < ε := by positivity
  let Bα : ℝ := min η (ε ^ 2 / (20 * (κ : ℝ)))
  have hBα : 0 < Bα := lt_min hη (by positivity)
  let α : ℝ := Bα / 2
  have hα : 0 < α := by positivity
  refine ⟨η, ε, α, hη, hε, hα, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (half_lt_self hBη).trans_le (min_le_left _ _)
  · exact (half_lt_self hBη).trans_le (min_le_right _ _)
  · exact (half_lt_self hBε).trans_le (min_le_left _ _)
  · exact (half_lt_self hBε).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · exact (half_lt_self hBε).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact (half_lt_self hBε).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  · exact (half_lt_self hBα).trans_le (min_le_left _ _)
  · exact (half_lt_self hBα).trans_le (min_le_right _ _)

/-- Set of vertices with large Perron weight `L := {v | α ≤ x v}`. -/
noncomputable def largeWeightSet {V : Type*} [Fintype V] (x : V → ℝ) (α : ℝ) : Finset V :=
  by classical exact Finset.univ.filter fun v ↦ α ≤ x v

/-- Set of vertices with small Perron weight `S := {v | x v < α}`. -/
noncomputable def smallWeightSet {V : Type*} [Fintype V] (x : V → ℝ) (α : ℝ) : Finset V :=
  by classical exact Finset.univ.filter fun v ↦ x v < α

/-- Set of vertices with not-too-small Perron weight `M := {v | α / 4 ≤ x v}`. -/
noncomputable def midWeightSet {V : Type*} [Fintype V] (x : V → ℝ) (α : ℝ) : Finset V :=
  by classical exact Finset.univ.filter fun v ↦ α / 4 ≤ x v

/-- Set of vertices with very large Perron weight `L' := {v | η ≤ x v}`. -/
noncomputable def veryLargeWeightSet {V : Type*} [Fintype V] (x : V → ℝ) (η : ℝ) : Finset V :=
  by classical exact Finset.univ.filter fun v ↦ η ≤ x v

/-- Filtered subset `A^γ := {v ∈ A | γ ≤ x v}`. -/
noncomputable def aboveWeightSet {V : Type*} (A : Finset V) (x : V → ℝ) (γ : ℝ) : Finset V :=
  by classical exact A.filter fun v ↦ γ ≤ x v

/-- Distance layer `N_i(u) := {v | G.edist u v = i}` in `G`. -/
noncomputable def distLayer {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) (i : ℕ) :
    Finset V :=
  by classical exact Finset.univ.filter fun v ↦ G.edist u v = (i : ℕ∞)

/-- Subset distance layer `A_i(u) := A ∩ N_i(u)`. -/
noncomputable def distLayerIn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (u : V) (i : ℕ) : Finset V :=
  A ∩ distLayer G u i

/-- Degree `d_A(u)` of `u` into a vertex subset `A` in `G`. -/
def degIn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (u : V) : ℕ :=
  #(A ∩ G.neighborFinset u)

/-- Common neighborhood `R := {w | ∀ u ∈ S, G.Adj u w}` of a vertex subset `S` in `G`. -/
noncomputable def commonRSet {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Finset V :=
  by classical exact Finset.univ.filter fun w ↦ ∀ u ∈ S, G.Adj u w

/-- Exceptional vertex set `𝓔 := univ \ (L' ∪ R)` outside `veryLargeWeightSet x η` and its common
neighborhood `commonRSet G (veryLargeWeightSet x η)`. -/
noncomputable def exceptionalSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V → ℝ) (η : ℝ) : Finset V :=
  Finset.univ \ (veryLargeWeightSet x η ∪ commonRSet G (veryLargeWeightSet x η))

theorem exceptionalSet_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V → ℝ) (η : ℝ) :
    exceptionalSet G x η =
      Finset.univ \ (veryLargeWeightSet x η ∪ commonRSet G (veryLargeWeightSet x η)) :=
  rfl

@[simp, grind =]
theorem mem_largeWeightSet {V : Type*} [Fintype V] {x : V → ℝ} {α : ℝ} {v : V} :
    v ∈ largeWeightSet x α ↔ α ≤ x v := by
  classical
  simp [largeWeightSet]

@[simp, grind =]
theorem mem_smallWeightSet {V : Type*} [Fintype V] {x : V → ℝ} {α : ℝ} {v : V} :
    v ∈ smallWeightSet x α ↔ x v < α := by
  classical
  simp [smallWeightSet]

@[simp, grind =]
theorem mem_midWeightSet {V : Type*} [Fintype V] {x : V → ℝ} {α : ℝ} {v : V} :
    v ∈ midWeightSet x α ↔ α / 4 ≤ x v := by
  classical
  simp [midWeightSet]

@[simp, grind =]
theorem mem_veryLargeWeightSet {V : Type*} [Fintype V] {x : V → ℝ} {η : ℝ} {v : V} :
    v ∈ veryLargeWeightSet x η ↔ η ≤ x v := by
  classical
  simp [veryLargeWeightSet]

@[simp, grind =]
theorem mem_aboveWeightSet {V : Type*} {A : Finset V} {x : V → ℝ} {γ : ℝ} {v : V} :
    v ∈ aboveWeightSet A x γ ↔ v ∈ A ∧ γ ≤ x v := by
  classical
  simp [aboveWeightSet]

@[simp, grind =]
theorem mem_distLayer {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V} {i : ℕ} :
    v ∈ distLayer G u i ↔ G.edist u v = (i : ℕ∞) := by
  classical
  simp [distLayer]

@[simp, grind =]
theorem mem_distLayerIn {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {u v : V} {i : ℕ} :
    v ∈ distLayerIn G A u i ↔ v ∈ A ∧ G.edist u v = (i : ℕ∞) := by
  simp [distLayerIn]

theorem degIn_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (u : V) : degIn G A u = #(A ∩ G.neighborFinset u) := rfl

@[simp]
theorem degIn_empty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : degIn G ∅ u = 0 := by simp [degIn]

@[simp]
theorem degIn_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : degIn G Finset.univ u = G.degree u := by
  simp [degIn, card_neighborFinset_eq_degree]

/-- `degIn G A u` never exceeds `G.degree u`. -/
theorem degIn_le_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (u : V) :
    degIn G A u ≤ G.degree u := by
  rw [degIn_def, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_right

/-- `degIn G A u` never exceeds `#A`. -/
theorem degIn_le_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (u : V) :
    degIn G A u ≤ #A := by
  rw [degIn_def]
  exact Finset.card_le_card Finset.inter_subset_left

/-- `largeWeightSet x α` and `smallWeightSet x α` are disjoint. -/
theorem disjoint_largeWeightSet_smallWeightSet {V : Type*} [Fintype V] (x : V → ℝ) (α : ℝ) :
    Disjoint (largeWeightSet x α) (smallWeightSet x α) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [mem_largeWeightSet] at h1
  rw [mem_smallWeightSet] at h2
  linarith

/-- `largeWeightSet x α` and `smallWeightSet x α` cover `Finset.univ`. -/
theorem largeWeightSet_union_smallWeightSet {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ℝ) (α : ℝ) :
    largeWeightSet x α ∪ smallWeightSet x α = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_largeWeightSet, mem_smallWeightSet, Finset.mem_univ, iff_true]
  exact le_or_gt α (x v)

/-- For `0 ≤ α`, `largeWeightSet x α ⊆ midWeightSet x α`. -/
theorem largeWeightSet_subset_midWeightSet {V : Type*} [Fintype V] {x : V → ℝ} {α : ℝ}
    (hα : 0 ≤ α) : largeWeightSet x α ⊆ midWeightSet x α := fun _ hv ↦ by
  rw [mem_largeWeightSet] at hv
  rw [mem_midWeightSet]
  linarith

/-- For `α ≤ η`, `veryLargeWeightSet x η ⊆ largeWeightSet x α`. -/
theorem veryLargeWeightSet_subset_largeWeightSet {V : Type*} [Fintype V] {x : V → ℝ} {η α : ℝ}
    (hαη : α ≤ η) : veryLargeWeightSet x η ⊆ largeWeightSet x α := fun _ hv ↦ by
  rw [mem_veryLargeWeightSet] at hv
  rw [mem_largeWeightSet]
  linarith

/-- Distance-1 layer `distLayer G u 1` equals `G.neighborFinset u`. -/
theorem distLayer_one_eq_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    distLayer G u 1 = G.neighborFinset u := by
  ext v
  rw [mem_distLayer, mem_neighborFinset, Nat.cast_one, edist_eq_one_iff_adj]

/-- Distance-0 layer `distLayer G u 0` is the singleton `{u}`. -/
theorem distLayer_zero_eq_singleton {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    distLayer G u 0 = {u} := by
  ext v
  rw [mem_distLayer, Finset.mem_singleton, Nat.cast_zero, edist_eq_zero_iff, eq_comm]

/-- Distinct distance layers from `u` are pairwise disjoint. -/
theorem pairwise_disjoint_distLayer {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    Pairwise fun i j ↦ Disjoint (distLayer G u i) (distLayer G u j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [mem_distLayer] at h1 h2
  exact hij (Nat.cast_injective (h1.symm.trans h2))

@[simp, grind =]
theorem mem_commonRSet {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {w : V} :
    w ∈ commonRSet G S ↔ ∀ u ∈ S, G.Adj u w := by
  classical
  simp [commonRSet]

@[simp, grind =]
theorem mem_exceptionalSet {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x : V → ℝ} {η : ℝ} {v : V} :
    v ∈ exceptionalSet G x η ↔
      ¬ η ≤ x v ∧ ¬ ∀ u, η ≤ x u → G.Adj u v := by
  simp [exceptionalSet]

/-- Since `G` is loopless, any vertex set `S` is disjoint from its common neighborhood
`commonRSet G S`. -/
theorem disjoint_commonRSet {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Disjoint S (commonRSet G S) := by
  rw [Finset.disjoint_left]
  intro w hwS hwR
  exact G.loopless.irrefl w (mem_commonRSet.mp hwR w hwS)

/-- `veryLargeWeightSet x η`, `commonRSet G (veryLargeWeightSet x η)`, and `exceptionalSet G x η`
are pairwise disjoint. -/
theorem pairwise_disjoint_veryLarge_commonR_exceptional {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V → ℝ) (η : ℝ) :
    Disjoint (veryLargeWeightSet x η) (commonRSet G (veryLargeWeightSet x η)) ∧
    Disjoint (veryLargeWeightSet x η) (exceptionalSet G x η) ∧
    Disjoint (commonRSet G (veryLargeWeightSet x η)) (exceptionalSet G x η) := by
  refine ⟨disjoint_commonRSet G _, ?_, ?_⟩
  · rw [exceptionalSet_def]
    exact Disjoint.mono_left Finset.subset_union_left disjoint_sdiff_self_right
  · rw [exceptionalSet_def]
    exact Disjoint.mono_left Finset.subset_union_right disjoint_sdiff_self_right

/-- `veryLargeWeightSet x η`, `commonRSet G (veryLargeWeightSet x η)`, and `exceptionalSet G x η`
cover `Finset.univ`. -/
theorem veryLarge_union_commonR_union_exceptional_eq_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V → ℝ) (η : ℝ) :
    veryLargeWeightSet x η ∪ commonRSet G (veryLargeWeightSet x η) ∪ exceptionalSet G x η =
      Finset.univ := by
  rw [exceptionalSet_def, Finset.union_sdiff_of_subset (Finset.subset_univ _)]

/-- Cardinality partition identity `|L'| + |R| + |𝓔| = |V|`. -/
theorem card_veryLarge_add_card_commonR_add_card_exceptional {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (x : V → ℝ) (η : ℝ) :
    #(veryLargeWeightSet x η) + #(commonRSet G (veryLargeWeightSet x η)) +
      #(exceptionalSet G x η) = Fintype.card V := by
  obtain ⟨hd₁, hd₂, hd₃⟩ := pairwise_disjoint_veryLarge_commonR_exceptional G x η
  have hd₁₂ : Disjoint (veryLargeWeightSet x η ∪ commonRSet G (veryLargeWeightSet x η))
      (exceptionalSet G x η) := Finset.disjoint_union_left.mpr ⟨hd₂, hd₃⟩
  rw [← Finset.card_union_of_disjoint hd₁, ← Finset.card_union_of_disjoint hd₁₂,
    veryLarge_union_commonR_union_exceptional_eq_univ, Finset.card_univ]

end SectionTwoNotation

/-! ### 3. Concrete Sanity Witness -/

section Witnesses

/-- Concrete sanity witness: `C_{4,4}` (`intersectingEvenCycle ![2, 2]`) has `7` vertices,
smaller color class of size `3`, larger color class of size `4`, and contains `C_4`. -/
theorem intersectingEvenCycle_four_four_witness :
    let k : Fin 2 → ℕ := ![2, 2]
    Fintype.card (Option (Σ i : Fin 2, Fin (2 * k i - 1))) = 7 ∧
    #(iecEvenPart k) = 3 ∧
    #(iecOddPart k) = 4 ∧
    cycleGraph 4 ⊑ intersectingEvenCycle k := by
  intro k
  have hk : ∀ i : Fin 2, 2 ≤ k i := fun i ↦ by fin_cases i <;> decide
  have hκ : kappaVal k = 2 := by
    rw [kappaVal_def, Fin.sum_univ_two]
    simp [k]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_intersectingEvenCycle hk, hκ]
  · rw [card_iecEvenPart hk, hκ]
  · rw [card_iecOddPart hk, hκ]
  · simpa [k] using cycleGraph_isContained_intersectingEvenCycle (k := k) 0 (by decide)

end Witnesses

end Papers.arxiv_2303_15635
