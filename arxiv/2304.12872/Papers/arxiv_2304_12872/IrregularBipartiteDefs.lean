module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Braida, Simon Martiel, Ioan Todinca,
   "Anti-crossings occurrence as exponentially closing gaps in Quantum Annealing",
   arXiv:2304.12872, https://arxiv.org/abs/2304.12872, DOI:
   https://doi.org/10.1103/PhysRevA.109.022415. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2304_12872.MaxCutRegular

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Section 4.2 Foundations: General Bipartite MaxCut, L352 Counterexample, and `G(r, l, k₁, k₂)`

This module sets up the general-bipartite MaxCut formula, the counterexample to the L352 Claim 2
remark on general bipartite graphs, the rectangular grid `rectGrid`, and the basic structural
invariants (order, bipartiteness, connectivity, exact edge count, and `minDegree = 2`) of the
Section 4.2 irregular bipartite family `irregBipartiteGraph r l k₁ k₂`.

## Main definitions

* `Papers.arxiv_2304_12872.claim2CounterexampleGraph`: `13`-vertex connected bipartite graph
  with `minDegree = 2`, `firstExcitedGap = 1`, and `0 < locMaxDegree`.
* `Papers.arxiv_2304_12872.rectGrid`: rectangular `m₁ × m₂` grid graph.
* `Papers.arxiv_2304_12872.IrregVert`, `Papers.arxiv_2304_12872.irregColor`,
  `Papers.arxiv_2304_12872.irregBipartiteGraph`: the Section 4.2 family `G(r, l, k₁, k₂)`.

## Main results

* `Papers.arxiv_2304_12872.general_bipartite_n_mul_alphaT`: `1 ≤ ΔH₁ ≤ d_min(G)` and
  `n · α_T = 4 · ΔH₁ / d_avg(G)` for any finite connected bipartite graph with an edge.
* `Papers.arxiv_2304_12872.counterexample_claim2_general_bipartite`: refutation of L352's
  remark that Claim 2 holds for arbitrary bipartite graphs with `minDegree`.
* `Papers.arxiv_2304_12872.avgDegree_rectGrid_and_spectralRadius_le`: exact grid average degree
  and spectral radius lower bound.
* `Papers.arxiv_2304_12872.card_edgeFinset_and_minDegree_irregBipartiteGraph`: exact edge count
  `r² + l² + k₁ + k₂ + 2` and `minDegree = 2` for `irregBipartiteGraph r l k₁ k₂`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2304_12872

/-! ### General Bipartite `n · α_T` Formula and Counterexample to L352 Claim 2 Remark -/

section GeneralBipartiteBasics

/-- **Section 4.2 (`\label{sub:gen_bip}`, L352) general bipartite formula**: for any finite
connected bipartite graph `G` with at least one edge, pinned vertex `v₀`, and unique ground state
`y_gs`:
1. `1 ≤ firstExcitedGap G ≤ G.minDegree`.
2. `n · α_T = 4 · firstExcitedGap G / d_avg(G)` where `d_avg(G) = 2|E(G)| / |V(G)|`. -/
theorem general_bipartite_n_mul_alphaT {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hbip : G.IsBipartite) (hE : 0 < G.edgeFinset.card)
    (v₀ : V) {y_gs : FixedConfig v₀} (hgs : uncutCard G (extendFixed v₀ y_gs) = 0) :
    1 ≤ firstExcitedGap G ∧
    firstExcitedGap G ≤ G.minDegree ∧
    (Fintype.card V : ℝ) *
      alphaT (maxCutFixedEnergy G v₀) y_gs (maxCutFirstExcitedEnergy G) =
      4 * (firstExcitedGap G : ℝ) /
        (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) := by
  have hne : Nonempty V := hconn.nonempty
  have hmin_pos : 0 < G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    have hcard_ge2 : 2 ≤ Fintype.card V := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp hE
      induction e using Sym2.ind with
      | _ u w =>
        have huw : u ≠ w := G.ne_of_adj (mem_edgeFinset.mp he)
        have hc := Finset.card_le_card (Finset.subset_univ ({u, w} : Finset V))
        rw [Finset.card_pair huw, Finset.card_univ] at hc
        exact hc
    obtain ⟨u, hu⟩ : ∃ u : V, u ≠ v := by
      by_contra hall
      push Not at hall
      have hle : Fintype.card V ≤ 1 := by
        have hsub : (Finset.univ : Finset V) ⊆ {v} := fun x _ ↦ mem_singleton.mpr (hall x)
        simpa using Finset.card_le_card hsub
      omega
    obtain ⟨p⟩ := hconn v u
    cases p with
    | nil => exact (hu rfl).elim
    | @cons _ w _ hadj _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hadj⟩
  obtain ⟨vmin, hvmin⟩ := G.exists_minimal_degree_vertex
  have hl_pos : 1 ≤ firstExcitedGap G := firstExcitedGap_pos hE
  have hl_le : firstExcitedGap G ≤ G.minDegree := by
    rw [hvmin]
    exact firstExcitedGap_le_degree_of_bipartite hbip (by omega)
  refine ⟨hl_pos, hl_le, ?_⟩
  have hgs_E : maxCutFixedEnergy G v₀ y_gs = -(G.edgeFinset.card : ℝ) := by
    rw [maxCutFixedEnergy_eq, maxCutEnergy_eq_uncut, hgs]; simp
  have hmean : meanEnergy (maxCutFixedEnergy G v₀) = -(G.edgeFinset.card : ℝ) / 2 :=
    meanEnergy_maxCutFixedEnergy G v₀
  have hE_ne : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.ne'
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [alphaT_eq, hgs_E, hmean, maxCutFirstExcitedEnergy_eq]
  field_simp [hE_ne, hn_ne]
  ring

/-- `13`-vertex connected bipartite graph consisting of two disjoint `K_{3,3}` copies
(`{0,1,2} × {3,4,5}` and `{6,7,8} × {9,10,11}`) joined through a single degree-`2` bridge vertex
`12` adjacent to `0` and `6`. -/
def claim2CounterexampleGraph : SimpleGraph (Fin 13) where
  Adj u v :=
    (u.1 < 3 ∧ 3 ≤ v.1 ∧ v.1 < 6) ∨ (v.1 < 3 ∧ 3 ≤ u.1 ∧ u.1 < 6) ∨
    (6 ≤ u.1 ∧ u.1 < 9 ∧ 9 ≤ v.1 ∧ v.1 < 12) ∨ (6 ≤ v.1 ∧ v.1 < 9 ∧ 9 ≤ u.1 ∧ u.1 < 12) ∨
    (u.1 = 12 ∧ (v.1 = 0 ∨ v.1 = 6)) ∨ (v.1 = 12 ∧ (u.1 = 0 ∨ u.1 = 6))
  symm := ⟨by
    intro u v h
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨_, a, b, _⟩ | ⟨_, a, b, _⟩ | ⟨a, b | b⟩ | ⟨a, b | b⟩ <;>
      omega⟩

/-- Semantic adjacency characterization of `claim2CounterexampleGraph`. -/
theorem claim2CounterexampleGraph_adj {u v : Fin 13} :
    claim2CounterexampleGraph.Adj u v ↔
      (u.1 < 3 ∧ 3 ≤ v.1 ∧ v.1 < 6) ∨ (v.1 < 3 ∧ 3 ≤ u.1 ∧ u.1 < 6) ∨
      (6 ≤ u.1 ∧ u.1 < 9 ∧ 9 ≤ v.1 ∧ v.1 < 12) ∨ (6 ≤ v.1 ∧ v.1 < 9 ∧ 9 ≤ u.1 ∧ u.1 < 12) ∨
      (u.1 = 12 ∧ (v.1 = 0 ∨ v.1 = 6)) ∨ (v.1 = 12 ∧ (u.1 = 0 ∨ u.1 = 6)) := by rfl

instance instDecidableRelClaim2Counterexample : DecidableRel claim2CounterexampleGraph.Adj :=
  fun u v ↦ by
    rw [claim2CounterexampleGraph_adj]
    infer_instance

/-- **Formalization Note 2 (Counterexample to L352 Claim 2 remark on general bipartite graphs)**:
`claim2CounterexampleGraph` is finite, connected, and bipartite with `minDegree = 2`, yet
`firstExcitedGap = 1 < 2 = minDegree` and `0 < locMaxDegree` (pinning vertex `0`, flipping
`{6..11}` leaves only `{12, 6}` uncut, and vertex `12` is flippable in `G_loc`). -/
theorem counterexample_claim2_general_bipartite :
    claim2CounterexampleGraph.Connected ∧
    claim2CounterexampleGraph.IsBipartite ∧
    claim2CounterexampleGraph.minDegree = 2 ∧
    firstExcitedGap claim2CounterexampleGraph = 1 ∧
    0 < locMaxDegree (maxCutFixedEnergy claim2CounterexampleGraph 0)
      (maxCutFirstExcitedEnergy claim2CounterexampleGraph) := by
  have hbip : claim2CounterexampleGraph.IsBipartite := by
    refine ⟨Coloring.mk (fun v : Fin 13 ↦
      if v.1 < 3 ∨ (6 ≤ v.1 ∧ v.1 < 9) then (0 : Fin 2) else 1) ?_⟩
    intro u v hadj
    rw [claim2CounterexampleGraph_adj] at hadj
    rcases hadj with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ |
        ⟨a, b | b⟩ | ⟨a, b | b⟩ <;>
      split_ifs <;> simp <;> omega
  have hconn : claim2CounterexampleGraph.Connected := by
    have hreach0 : ∀ v : Fin 13, claim2CounterexampleGraph.Reachable 0 v := by
      have h03 : claim2CounterexampleGraph.Adj 0 3 := by decide
      have h012 : claim2CounterexampleGraph.Adj 0 12 := by decide
      have h126 : claim2CounterexampleGraph.Adj 12 6 := by decide
      have h69 : claim2CounterexampleGraph.Adj 6 9 := by decide
      intro v
      fin_cases v
      · exact Reachable.refl _
      · exact h03.reachable.trans (show claim2CounterexampleGraph.Adj 3 1 by decide).reachable
      · exact h03.reachable.trans (show claim2CounterexampleGraph.Adj 3 2 by decide).reachable
      · exact h03.reachable
      · exact (show claim2CounterexampleGraph.Adj 0 4 by decide).reachable
      · exact (show claim2CounterexampleGraph.Adj 0 5 by decide).reachable
      · exact h012.reachable.trans h126.reachable
      · exact (h012.reachable.trans h126.reachable).trans
          (h69.reachable.trans (show claim2CounterexampleGraph.Adj 9 7 by decide).reachable)
      · exact (h012.reachable.trans h126.reachable).trans
          (h69.reachable.trans (show claim2CounterexampleGraph.Adj 9 8 by decide).reachable)
      · exact (h012.reachable.trans h126.reachable).trans h69.reachable
      · exact (h012.reachable.trans h126.reachable).trans
          (show claim2CounterexampleGraph.Adj 6 10 by decide).reachable
      · exact (h012.reachable.trans h126.reachable).trans
          (show claim2CounterexampleGraph.Adj 6 11 by decide).reachable
      · exact h012.reachable
    exact { preconnected := fun u v ↦ (hreach0 u).symm.trans (hreach0 v), nonempty := ⟨0⟩ }
  have hmin : claim2CounterexampleGraph.minDegree = 2 := by
    apply le_antisymm
    · have h12 : claim2CounterexampleGraph.degree 12 = 2 := by decide
      rw [← h12]; exact claim2CounterexampleGraph.minDegree_le_degree 12
    · apply claim2CounterexampleGraph.le_minDegree_of_forall_le_degree
      intro v; revert v; decide
  let y : FixedConfig (0 : Fin 13) := fun w ↦
    if w.1.1 < 6 ∨ w.1.1 = 12 then decide (3 ≤ w.1.1) else decide (w.1.1 < 9)
  have hy_val : ∀ u : Fin 13, extendFixed 0 y u =
      if u.1 < 6 ∨ u.1 = 12 then decide (3 ≤ u.1) else decide (u.1 < 9) := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · simp [extendFixed_of_ne 0 y hu, y]
  have huncut_y : uncutCard claim2CounterexampleGraph (extendFixed 0 y) = 1 := by
    have hE_eq : uncutEdges claim2CounterexampleGraph (extendFixed 0 y) = {s(6, 12)} := by
      ext e
      rw [mem_uncutEdges_iff, mem_edgeFinset, mem_singleton]
      induction e using Sym2.ind with
      | _ u v =>
        rw [isCutEdge_eq_false_iff, hy_val u, hy_val v]
        revert u v
        decide
    rw [uncutCard_eq, hE_eq, Finset.card_singleton]
  have hE_pos : 0 < claim2CounterexampleGraph.edgeFinset.card := by
    have : s((0 : Fin 13), 3) ∈ claim2CounterexampleGraph.edgeFinset :=
      mem_edgeFinset.mpr (by decide)
    exact Finset.card_pos.mpr ⟨_, this⟩
  have hgap : firstExcitedGap claim2CounterexampleGraph = 1 :=
    le_antisymm (huncut_y ▸ firstExcitedGap_le_of_pos (by omega)) (firstExcitedGap_pos hE_pos)
  have hloc_pos : 0 < locMaxDegree (maxCutFixedEnergy claim2CounterexampleGraph 0)
      (maxCutFirstExcitedEnergy claim2CounterexampleGraph) := by
    classical
    rw [locMaxDegree_eq_maxDegree]
    have hy_mem : y ∈ locSet (maxCutFixedEnergy claim2CounterexampleGraph 0)
        (maxCutFirstExcitedEnergy claim2CounterexampleGraph) := by
      rw [mem_maxCutLocSet_iff, hgap]; exact huncut_y
    have h12_flip : (12 : Fin 13) ∈ flippableVerts claim2CounterexampleGraph (extendFixed 0 y) := by
      rw [mem_flippableVerts_iff]
      have hdeg12 : claim2CounterexampleGraph.degree 12 = 2 := by decide
      have hun12 : uncutDeg claim2CounterexampleGraph (extendFixed 0 y) 12 = 1 := by
        have hnb : uncutNeighbors claim2CounterexampleGraph (extendFixed 0 y) 12 = {6} := by
          ext w
          rw [mem_uncutNeighbors_iff, mem_singleton, hy_val w, hy_val 12]
          revert w; decide
        rw [uncutDeg_eq, hnb, Finset.card_singleton]
      omega
    have hdeg_y : 0 < (maxCutLocGraph claim2CounterexampleGraph 0).degree ⟨y, hy_mem⟩ := by
      rw [degree_maxCutLocGraph_eq_card_flippable]
      exact Finset.card_pos.mpr ⟨12, mem_erase.mpr ⟨by decide, h12_flip⟩⟩
    exact lt_of_lt_of_le hdeg_y ((maxCutLocGraph claim2CounterexampleGraph 0).degree_le_maxDegree _)
  exact ⟨hconn, hbip, hmin, hgap, hloc_pos⟩

end GeneralBipartiteBasics

/-! ### Rectangular Grid Graph `rectGrid m₁ m₂` -/

section RectangularGrid

/-- The rectangular `m₁ × m₂` grid graph on `Fin m₁ × Fin m₂`. -/
def rectGrid (m₁ m₂ : ℕ) : SimpleGraph (Fin m₁ × Fin m₂) where
  Adj p q :=
    (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
    (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1))
  symm := ⟨by
    rintro p q (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩⟩
  loopless := ⟨by
    intro p h
    rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega⟩

/-- Semantic adjacency characterization of `rectGrid m₁ m₂`. -/
theorem rectGrid_adj {m₁ m₂ : ℕ} {p q : Fin m₁ × Fin m₂} :
    (rectGrid m₁ m₂).Adj p q ↔
      (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
      (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) := by rfl

instance instDecidableRelRectGrid (m₁ m₂ : ℕ) : DecidableRel (rectGrid m₁ m₂).Adj :=
  fun p q ↦ by
    rw [rectGrid_adj]
    infer_instance

/-- Exact vertex degree in `rectGrid (k₁ + 1) (k₂ + 1)`. -/
theorem degree_rectGrid {k₁ k₂ : ℕ} (p : Fin (k₁ + 1) × Fin (k₂ + 1)) :
    (rectGrid (k₁ + 1) (k₂ + 1)).degree p =
      (if 0 < p.1.1 then 1 else 0) + (if p.1.1 < k₁ then 1 else 0) +
      (if 0 < p.2.1 then 1 else 0) + (if p.2.1 < k₂ then 1 else 0) := by
  let s₁ : Finset (Fin (k₁ + 1) × Fin (k₂ + 1)) :=
    if h : 0 < p.1.1 then {(⟨p.1.1 - 1, by omega⟩, p.2)} else ∅
  let s₂ : Finset (Fin (k₁ + 1) × Fin (k₂ + 1)) :=
    if h : p.1.1 < k₁ then {(⟨p.1.1 + 1, by omega⟩, p.2)} else ∅
  let s₃ : Finset (Fin (k₁ + 1) × Fin (k₂ + 1)) :=
    if h : 0 < p.2.1 then {(p.1, ⟨p.2.1 - 1, by omega⟩)} else ∅
  let s₄ : Finset (Fin (k₁ + 1) × Fin (k₂ + 1)) :=
    if h : p.2.1 < k₂ then {(p.1, ⟨p.2.1 + 1, by omega⟩)} else ∅
  have h1 : ∀ q, q ∈ s₁ ↔ q.2 = p.2 ∧ q.1.1 + 1 = p.1.1 := fun q ↦ by
    by_cases h : 0 < p.1.1
    · simp only [s₁, h, ↓reduceDIte, mem_singleton, Prod.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨a, b⟩; exact ⟨b, by omega⟩
      · rintro ⟨b, a⟩; exact ⟨by omega, b⟩
    · simp only [s₁, h, ↓reduceDIte, notMem_empty, false_iff]; rintro ⟨_, a⟩; omega
  have h2 : ∀ q, q ∈ s₂ ↔ q.2 = p.2 ∧ p.1.1 + 1 = q.1.1 := fun q ↦ by
    by_cases h : p.1.1 < k₁
    · simp only [s₂, h, ↓reduceDIte, mem_singleton, Prod.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨a, b⟩; exact ⟨b, by omega⟩
      · rintro ⟨b, a⟩; exact ⟨by omega, b⟩
    · simp only [s₂, h, ↓reduceDIte, notMem_empty, false_iff]; rintro ⟨_, a⟩; have := q.1.2; omega
  have h3 : ∀ q, q ∈ s₃ ↔ q.1 = p.1 ∧ q.2.1 + 1 = p.2.1 := fun q ↦ by
    by_cases h : 0 < p.2.1
    · simp only [s₃, h, ↓reduceDIte, mem_singleton, Prod.ext_iff, Fin.ext_iff]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
    · simp only [s₃, h, ↓reduceDIte, notMem_empty, false_iff]; rintro ⟨_, b⟩; omega
  have h4 : ∀ q, q ∈ s₄ ↔ q.1 = p.1 ∧ p.2.1 + 1 = q.2.1 := fun q ↦ by
    by_cases h : p.2.1 < k₂
    · simp only [s₄, h, ↓reduceDIte, mem_singleton, Prod.ext_iff, Fin.ext_iff]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
    · simp only [s₄, h, ↓reduceDIte, notMem_empty, false_iff]; rintro ⟨_, b⟩; have := q.2.2; omega
  have hnb : (rectGrid (k₁ + 1) (k₂ + 1)).neighborFinset p = ((s₁ ∪ s₂) ∪ s₃) ∪ s₄ := by
    ext q
    simp only [mem_neighborFinset, rectGrid_adj, mem_union, h1, h2, h3, h4, eq_comm]
    tauto
  have hd12 : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun q ha hb ↦ by
    have := (h1 q).mp ha; have := (h2 q).mp hb; omega
  have hd12_3 : Disjoint (s₁ ∪ s₂) s₃ := Finset.disjoint_left.mpr fun q hab hc ↦ by
    have hc' := (h3 q).mp hc
    have hq1 : q.1.1 = p.1.1 := congrArg Fin.val hc'.1
    rcases mem_union.mp hab with ha | hb
    · have := (h1 q).mp ha; omega
    · have := (h2 q).mp hb; omega
  have hd123_4 : Disjoint ((s₁ ∪ s₂) ∪ s₃) s₄ := Finset.disjoint_left.mpr fun q habc hd ↦ by
    have hd' := (h4 q).mp hd
    have hq1 : q.1.1 = p.1.1 := congrArg Fin.val hd'.1
    rcases mem_union.mp habc with hab | hc
    · rcases mem_union.mp hab with ha | hb
      · have := (h1 q).mp ha; omega
      · have := (h2 q).mp hb; omega
    · have := (h3 q).mp hc; omega
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hd123_4,
    Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
  have hc1 : s₁.card = if 0 < p.1.1 then 1 else 0 := by by_cases h : 0 < p.1.1 <;> simp [s₁, h]
  have hc2 : s₂.card = if p.1.1 < k₁ then 1 else 0 := by by_cases h : p.1.1 < k₁ <;> simp [s₂, h]
  have hc3 : s₃.card = if 0 < p.2.1 then 1 else 0 := by by_cases h : 0 < p.2.1 <;> simp [s₃, h]
  have hc4 : s₄.card = if p.2.1 < k₂ then 1 else 0 := by by_cases h : p.2.1 < k₂ <;> simp [s₄, h]
  rw [hc1, hc2, hc3, hc4]

/-- **Section 4.2 (L391–L394)**: exact average degree and spectral radius lower bound for the
`(k₁ + 1) × (k₂ + 1)` grid:
`d_avg(rectGrid (k₁ + 1) (k₂ + 1)) = (4 k₁ k₂ + 2(k₁ + k₂)) / ((k₁ + 1)(k₂ + 1)) ≤ ρ`. -/
theorem avgDegree_rectGrid_and_spectralRadius_le (k₁ k₂ : ℕ) :
    (∑ p : Fin (k₁ + 1) × Fin (k₂ + 1), ((rectGrid (k₁ + 1) (k₂ + 1)).degree p : ℝ)) /
        (Fintype.card (Fin (k₁ + 1) × Fin (k₂ + 1)) : ℝ) =
      (4 * (k₁ : ℝ) * (k₂ : ℝ) + 2 * ((k₁ : ℝ) + (k₂ : ℝ))) /
        (((k₁ : ℝ) + 1) * ((k₂ : ℝ) + 1)) ∧
    (4 * (k₁ : ℝ) * (k₂ : ℝ) + 2 * ((k₁ : ℝ) + (k₂ : ℝ))) /
        (((k₁ : ℝ) + 1) * ((k₂ : ℝ) + 1)) ≤
      (rectGrid (k₁ + 1) (k₂ + 1)).adjSpectralRadius := by
  have hsum_gt0 : ∀ m : ℕ, (Finset.univ.filter fun i : Fin (m + 1) ↦ 0 < i.1).card = m := by
    intro m
    have hcomp : Finset.univ.filter (fun i : Fin (m + 1) ↦ 0 < i.1) =
        Finset.univ.erase (0 : Fin (m + 1)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq, Fin.ext_iff,
        Fin.val_zero]
      omega
    rw [hcomp, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_lt : ∀ m : ℕ, (Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 < m).card = m := by
    intro m
    have hcomp : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < m) =
        Finset.univ.erase (⟨m, by omega⟩ : Fin (m + 1)) := by
      ext i
      have hi := i.2
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq, Fin.ext_iff]
      omega
    rw [hcomp, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_nat : ∑ p : Fin (k₁ + 1) × Fin (k₂ + 1), (rectGrid (k₁ + 1) (k₂ + 1)).degree p =
      4 * k₁ * k₂ + 2 * (k₁ + k₂) := by
    simp_rw [degree_rectGrid, Finset.sum_add_distrib, ← Finset.card_filter]
    have hc1 : (Finset.univ.filter fun p : Fin (k₁ + 1) × Fin (k₂ + 1) ↦ 0 < p.1.1).card =
        k₁ * (k₂ + 1) := by
      have h : (Finset.univ.filter fun p : Fin (k₁ + 1) × Fin (k₂ + 1) ↦ 0 < p.1.1) =
          (Finset.univ.filter fun i : Fin (k₁ + 1) ↦ 0 < i.1) ×ˢ Finset.univ := by
        ext ⟨i, j⟩; simp
      rw [h, Finset.card_product, hsum_gt0, Finset.card_univ, Fintype.card_fin]
    have hc2 : (Finset.univ.filter fun p : Fin (k₁ + 1) × Fin (k₂ + 1) ↦ p.1.1 < k₁).card =
        k₁ * (k₂ + 1) := by
      have h : (Finset.univ.filter fun p : Fin (k₁ + 1) × Fin (k₂ + 1) ↦ p.1.1 < k₁) =
          (Finset.univ.filter fun i : Fin (k₁ + 1) ↦ i.1 < k₁) ×ˢ Finset.univ := by
        ext ⟨i, j⟩; simp
      rw [h, Finset.card_product, hsum_lt, Finset.card_univ, Fintype.card_fin]
    have hc3 : (Finset.univ.filter fun p : Fin (k₁ + 1) × Fin (k₂ + 1) ↦ 0 < p.2.1).card =
        (k₁ + 1) * k₂ := by
      have h : (Finset.univ.filter fun p : Fin (k₁ + 1) × Fin (k₂ + 1) ↦ 0 < p.2.1) =
          Finset.univ ×ˢ (Finset.univ.filter fun j : Fin (k₂ + 1) ↦ 0 < j.1) := by
        ext ⟨i, j⟩; simp
      rw [h, Finset.card_product, hsum_gt0, Finset.card_univ, Fintype.card_fin]
    have hc4 : (Finset.univ.filter fun p : Fin (k₁ + 1) × Fin (k₂ + 1) ↦ p.2.1 < k₂).card =
        (k₁ + 1) * k₂ := by
      have h : (Finset.univ.filter fun p : Fin (k₁ + 1) × Fin (k₂ + 1) ↦ p.2.1 < k₂) =
          Finset.univ ×ˢ (Finset.univ.filter fun j : Fin (k₂ + 1) ↦ j.1 < k₂) := by
        ext ⟨i, j⟩; simp
      rw [h, Finset.card_product, hsum_lt, Finset.card_univ, Fintype.card_fin]
    rw [hc1, hc2, hc3, hc4]
    ring
  have havg : (∑ p : Fin (k₁ + 1) × Fin (k₂ + 1), ((rectGrid (k₁ + 1) (k₂ + 1)).degree p : ℝ)) /
      (Fintype.card (Fin (k₁ + 1) × Fin (k₂ + 1)) : ℝ) =
      (4 * (k₁ : ℝ) * (k₂ : ℝ) + 2 * ((k₁ : ℝ) + (k₂ : ℝ))) /
        (((k₁ : ℝ) + 1) * ((k₂ : ℝ) + 1)) := by
    rw [← Nat.cast_sum, hsum_nat, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  refine ⟨havg, ?_⟩
  rw [← havg]
  exact avgDegree_le_adjSpectralRadius (rectGrid (k₁ + 1) (k₂ + 1))

end RectangularGrid

/-! ### Explicit Irregular Bipartite AC Family `G(r, l, k₁, k₂)` (Definitions & Basic Stats) -/

section IrregularBipartiteFamilyDefs

/-- Vertex type of the Section 4.2 irregular bipartite graph `G(r, l, k₁, k₂)`: two complete
bipartite cliques `K_{l,l}` (`leftA`, `leftB`) and `K_{r,r}` (`rightA`, `rightB`) connected by
two disjoint degree-`2` paths `P₁` (`path1`) and `P₂` (`path2`) of `k₁` and `k₂` internal nodes. -/
inductive IrregVert (r l k₁ k₂ : ℕ) where
  /-- Left clique `K_{l,l}`, part A. -/
  | leftA (i : Fin l)
  /-- Left clique `K_{l,l}`, part B. -/
  | leftB (i : Fin l)
  /-- Right clique `K_{r,r}`, part A. -/
  | rightA (i : Fin r)
  /-- Right clique `K_{r,r}`, part B. -/
  | rightB (i : Fin r)
  /-- Internal vertices of path `P₁`. -/
  | path1 (i : Fin k₁)
  /-- Internal vertices of path `P₂`. -/
  | path2 (i : Fin k₂)
  deriving DecidableEq

/-- Equivalence unpacking `IrregVert r l k₁ k₂` into standard `Sum` types. -/
def irregVertEquiv (r l k₁ k₂ : ℕ) :
    IrregVert r l k₁ k₂ ≃ (Fin l ⊕ Fin l) ⊕ (Fin r ⊕ Fin r) ⊕ (Fin k₁ ⊕ Fin k₂) where
  toFun
    | .leftA i => Sum.inl (Sum.inl i)
    | .leftB i => Sum.inl (Sum.inr i)
    | .rightA i => Sum.inr (Sum.inl (Sum.inl i))
    | .rightB i => Sum.inr (Sum.inl (Sum.inr i))
    | .path1 i => Sum.inr (Sum.inr (Sum.inl i))
    | .path2 i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl (Sum.inl i) => .leftA i
    | Sum.inl (Sum.inr i) => .leftB i
    | Sum.inr (Sum.inl (Sum.inl i)) => .rightA i
    | Sum.inr (Sum.inl (Sum.inr i)) => .rightB i
    | Sum.inr (Sum.inr (Sum.inl i)) => .path1 i
    | Sum.inr (Sum.inr (Sum.inr i)) => .path2 i
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (i | i) | ((i | i) | (i | i)) <;> rfl

instance instFintypeIrregVert (r l k₁ k₂ : ℕ) : Fintype (IrregVert r l k₁ k₂) :=
  Fintype.ofEquiv _ (irregVertEquiv r l k₁ k₂).symm

/-- Order of `IrregVert r l k₁ k₂`: `k₁ + k₂ + 2r + 2l` (Section 4.2, L395). -/
theorem card_irregVert (r l k₁ k₂ : ℕ) :
    Fintype.card (IrregVert r l k₁ k₂) = k₁ + k₂ + 2 * r + 2 * l := by
  rw [Fintype.card_congr (irregVertEquiv r l k₁ k₂)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Canonical `2`-coloring of `IrregVert r l k₁ k₂` (`false` on `leftA`, `rightA`, odd-index path
nodes; `true` on `leftB`, `rightB`, even-index path nodes). -/
def irregColor {r l k₁ k₂ : ℕ} : IrregVert r l k₁ k₂ → Bool
  | .leftA _ => false
  | .leftB _ => true
  | .rightA _ => false
  | .rightB _ => true
  | .path1 i => decide (Even i.1)
  | .path2 i => decide (Even i.1)

/-- Semantic evaluation lemmas for `irregColor`. -/
@[simp] theorem irregColor_leftA {r l k₁ k₂ : ℕ} (i : Fin l) :
    irregColor (.leftA i : IrregVert r l k₁ k₂) = false := by rfl

/-- Semantic evaluation of `irregColor` on `leftB`. -/
@[simp] theorem irregColor_leftB {r l k₁ k₂ : ℕ} (i : Fin l) :
    irregColor (.leftB i : IrregVert r l k₁ k₂) = true := by rfl

/-- Semantic evaluation of `irregColor` on `rightA`. -/
@[simp] theorem irregColor_rightA {r l k₁ k₂ : ℕ} (i : Fin r) :
    irregColor (.rightA i : IrregVert r l k₁ k₂) = false := by rfl

/-- Semantic evaluation of `irregColor` on `rightB`. -/
@[simp] theorem irregColor_rightB {r l k₁ k₂ : ℕ} (i : Fin r) :
    irregColor (.rightB i : IrregVert r l k₁ k₂) = true := by rfl

/-- Semantic evaluation of `irregColor` on `path1`. -/
@[simp] theorem irregColor_path1 {r l k₁ k₂ : ℕ} (i : Fin k₁) :
    irregColor (.path1 i : IrregVert r l k₁ k₂) = decide (Even i.1) := by rfl

/-- Semantic evaluation of `irregColor` on `path2`. -/
@[simp] theorem irregColor_path2 {r l k₁ k₂ : ℕ} (i : Fin k₂) :
    irregColor (.path2 i : IrregVert r l k₁ k₂) = decide (Even i.1) := by rfl

/-- Symmetric adjacency relation of `irregBipartiteGraph r l k₁ k₂`. -/
def irregAdj {r l k₁ k₂ : ℕ} (u v : IrregVert r l k₁ k₂) : Prop :=
  match u, v with
  | .leftA _, .leftB _ => True
  | .leftB _, .leftA _ => True
  | .rightA _, .rightB _ => True
  | .rightB _, .rightA _ => True
  | .leftA i, .path1 j => i.1 = 0 ∧ j.1 = 0
  | .path1 j, .leftA i => i.1 = 0 ∧ j.1 = 0
  | .leftA i, .path2 j => i.1 = 1 ∧ j.1 = 0
  | .path2 j, .leftA i => i.1 = 1 ∧ j.1 = 0
  | .path1 i, .path1 j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .path2 i, .path2 j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .path1 j, .rightB i => Even k₁ ∧ j.1 + 1 = k₁ ∧ i.1 = 0
  | .rightB i, .path1 j => Even k₁ ∧ j.1 + 1 = k₁ ∧ i.1 = 0
  | .path1 j, .rightA i => Odd k₁ ∧ j.1 + 1 = k₁ ∧ i.1 = 0
  | .rightA i, .path1 j => Odd k₁ ∧ j.1 + 1 = k₁ ∧ i.1 = 0
  | .path2 j, .rightB i => Even k₂ ∧ j.1 + 1 = k₂ ∧ i.1 = 1
  | .rightB i, .path2 j => Even k₂ ∧ j.1 + 1 = k₂ ∧ i.1 = 1
  | .path2 j, .rightA i => Odd k₂ ∧ j.1 + 1 = k₂ ∧ i.1 = 1
  | .rightA i, .path2 j => Odd k₂ ∧ j.1 + 1 = k₂ ∧ i.1 = 1
  | _, _ => False

/-- The Section 4.2 irregular bipartite graph `G(r, l, k₁, k₂)`. -/
def irregBipartiteGraph (r l k₁ k₂ : ℕ) : SimpleGraph (IrregVert r l k₁ k₂) where
  Adj := irregAdj
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp only [irregAdj] at h ⊢
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨by
    intro u h
    cases u <;> simp only [irregAdj] at h <;> omega⟩

/-- Semantic adjacency characterization of `irregBipartiteGraph r l k₁ k₂`. -/
theorem irregBipartiteGraph_adj {r l k₁ k₂ : ℕ} {u v : IrregVert r l k₁ k₂} :
    (irregBipartiteGraph r l k₁ k₂).Adj u v ↔ irregAdj u v := by rfl

/-- Semantic unfolding of `irregAdj`. -/
theorem irregAdj_eq {r l k₁ k₂ : ℕ} (u v : IrregVert r l k₁ k₂) :
    irregAdj u v =
      match u, v with
      | .leftA _, .leftB _ => True
      | .leftB _, .leftA _ => True
      | .rightA _, .rightB _ => True
      | .rightB _, .rightA _ => True
      | .leftA i, .path1 j => i.1 = 0 ∧ j.1 = 0
      | .path1 j, .leftA i => i.1 = 0 ∧ j.1 = 0
      | .leftA i, .path2 j => i.1 = 1 ∧ j.1 = 0
      | .path2 j, .leftA i => i.1 = 1 ∧ j.1 = 0
      | .path1 i, .path1 j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      | .path2 i, .path2 j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      | .path1 j, .rightB i => Even k₁ ∧ j.1 + 1 = k₁ ∧ i.1 = 0
      | .rightB i, .path1 j => Even k₁ ∧ j.1 + 1 = k₁ ∧ i.1 = 0
      | .path1 j, .rightA i => Odd k₁ ∧ j.1 + 1 = k₁ ∧ i.1 = 0
      | .rightA i, .path1 j => Odd k₁ ∧ j.1 + 1 = k₁ ∧ i.1 = 0
      | .path2 j, .rightB i => Even k₂ ∧ j.1 + 1 = k₂ ∧ i.1 = 1
      | .rightB i, .path2 j => Even k₂ ∧ j.1 + 1 = k₂ ∧ i.1 = 1
      | .path2 j, .rightA i => Odd k₂ ∧ j.1 + 1 = k₂ ∧ i.1 = 1
      | .rightA i, .path2 j => Odd k₂ ∧ j.1 + 1 = k₂ ∧ i.1 = 1
      | _, _ => False := by rfl

instance instDecidableRelIrregBipartiteGraph (r l k₁ k₂ : ℕ) :
    DecidableRel (irregBipartiteGraph r l k₁ k₂).Adj := by
  intro u v
  rw [irregBipartiteGraph_adj, irregAdj_eq]
  cases u <;> cases v <;> dsimp <;> infer_instance

/-- `irregColor` is a proper `2`-coloring of `irregBipartiteGraph r l k₁ k₂`, so the graph is
bipartite with `uncutCard = 0` on `irregColor`. -/
theorem uncutCard_irregColor_eq_zero (r l k₁ k₂ : ℕ) :
    uncutCard (irregBipartiteGraph r l k₁ k₂) irregColor = 0 := by
  rw [uncutCard_eq_zero_iff]
  intro u v hadj
  rw [irregBipartiteGraph_adj] at hadj
  cases u with
  | leftA i =>
    cases v with
    | leftB j => simp
    | path1 j => simp only [irregAdj] at hadj; simp [hadj.2]
    | path2 j => simp only [irregAdj] at hadj; simp [hadj.2]
    | _ => simp [irregAdj] at hadj
  | leftB i =>
    cases v with
    | leftA j => simp
    | _ => simp [irregAdj] at hadj
  | rightA i =>
    cases v with
    | rightB j => simp
    | path1 j =>
      simp only [irregAdj] at hadj
      rcases hadj with ⟨⟨m, hm⟩, hj, _⟩
      have hev : Even j.1 := ⟨m, by omega⟩
      simp [hev]
    | path2 j =>
      simp only [irregAdj] at hadj
      rcases hadj with ⟨⟨m, hm⟩, hj, _⟩
      have hev : Even j.1 := ⟨m, by omega⟩
      simp [hev]
    | _ => simp [irregAdj] at hadj
  | rightB i =>
    cases v with
    | rightA j => simp
    | path1 j =>
      simp only [irregAdj] at hadj
      rcases hadj with ⟨⟨m, hm⟩, hj, _⟩
      have hnev : ¬ Even j.1 := by intro ⟨t, ht⟩; omega
      simp [hnev]
    | path2 j =>
      simp only [irregAdj] at hadj
      rcases hadj with ⟨⟨m, hm⟩, hj, _⟩
      have hnev : ¬ Even j.1 := by intro ⟨t, ht⟩; omega
      simp [hnev]
    | _ => simp [irregAdj] at hadj
  | path1 i =>
    cases v with
    | leftA j => simp only [irregAdj] at hadj; simp [hadj.2]
    | rightA j =>
      simp only [irregAdj] at hadj
      rcases hadj with ⟨⟨m, hm⟩, hj, _⟩
      have hev : Even i.1 := ⟨m, by omega⟩
      simp [hev]
    | rightB j =>
      simp only [irregAdj] at hadj
      rcases hadj with ⟨⟨m, hm⟩, hj, _⟩
      have hnev : ¬ Even i.1 := by intro ⟨t, ht⟩; omega
      simp [hnev]
    | path1 j =>
      simp only [irregAdj] at hadj
      simp only [irregColor_path1, ne_eq, decide_eq_decide]
      rcases hadj with h | h <;> rw [← h, Nat.even_add_one] <;> tauto
    | _ => simp [irregAdj] at hadj
  | path2 i =>
    cases v with
    | leftA j => simp only [irregAdj] at hadj; simp [hadj.2]
    | rightA j =>
      simp only [irregAdj] at hadj
      rcases hadj with ⟨⟨m, hm⟩, hj, _⟩
      have hev : Even i.1 := ⟨m, by omega⟩
      simp [hev]
    | rightB j =>
      simp only [irregAdj] at hadj
      rcases hadj with ⟨⟨m, hm⟩, hj, _⟩
      have hnev : ¬ Even i.1 := by intro ⟨t, ht⟩; omega
      simp [hnev]
    | path2 j =>
      simp only [irregAdj] at hadj
      simp only [irregColor_path2, ne_eq, decide_eq_decide]
      rcases hadj with h | h <;> rw [← h, Nat.even_add_one] <;> tauto
    | _ => simp [irregAdj] at hadj

/-- `irregBipartiteGraph r l k₁ k₂` is bipartite. -/
theorem isBipartite_irregBipartiteGraph (r l k₁ k₂ : ℕ) :
    (irregBipartiteGraph r l k₁ k₂).IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ if irregColor v then (1 : Fin 2) else 0) ?_⟩
  intro u v hadj
  have hne := (uncutCard_eq_zero_iff _ _).mp (uncutCard_irregColor_eq_zero r l k₁ k₂) u v hadj
  cases h1 : irregColor u <;> cases h2 : irregColor v <;> simp_all

/-- For `3 ≤ r`, `3 ≤ l`, `1 ≤ k₁`, `irregBipartiteGraph r l k₁ k₂` is connected. -/
theorem connected_irregBipartiteGraph {r l k₁ k₂ : ℕ}
    (hr : 3 ≤ r) (hl : 3 ≤ l) (hk₁ : 1 ≤ k₁) :
    (irregBipartiteGraph r l k₁ k₂).Connected := by
  let G := irregBipartiteGraph r l k₁ k₂
  let base : IrregVert r l k₁ k₂ := .leftA ⟨0, by omega⟩
  have hL_B : ∀ j : Fin l, G.Reachable base (.leftB j) := fun j ↦
    (show G.Adj base (.leftB j) from trivial).reachable
  have hL_A : ∀ i : Fin l, G.Reachable base (.leftA i) := fun i ↦
    (hL_B ⟨0, by omega⟩).trans (show G.Adj (.leftB ⟨0, by omega⟩) (.leftA i) from trivial).reachable
  have hP1 : ∀ t : ℕ, (ht : t < k₁) → G.Reachable base (.path1 ⟨t, ht⟩) := by
    intro t
    induction t with
    | zero =>
      intro ht
      exact (show G.Adj base (.path1 ⟨0, ht⟩) from ⟨rfl, rfl⟩).reachable
    | succ t ih =>
      intro ht
      exact (ih (by omega)).trans
        (show G.Adj (.path1 ⟨t, by omega⟩) (.path1 ⟨t + 1, ht⟩) from Or.inl rfl).reachable
  have hP2 : ∀ t : ℕ, (ht : t < k₂) → G.Reachable base (.path2 ⟨t, ht⟩) := by
    intro t
    induction t with
    | zero =>
      intro ht
      exact (hL_A ⟨1, by omega⟩).trans
        (show G.Adj (.leftA ⟨1, by omega⟩) (.path2 ⟨0, ht⟩) from ⟨rfl, rfl⟩).reachable
    | succ t ih =>
      intro ht
      exact (ih (by omega)).trans
        (show G.Adj (.path2 ⟨t, by omega⟩) (.path2 ⟨t + 1, ht⟩) from Or.inl rfl).reachable
  have hR_one : G.Reachable base (.rightA ⟨0, by omega⟩) := by
    rcases Nat.even_or_odd k₁ with hev | hodd
    · have hp := hP1 (k₁ - 1) (by omega)
      have hadj1 : G.Adj (.path1 ⟨k₁ - 1, by omega⟩) (.rightB ⟨0, by omega⟩) :=
        ⟨hev, Nat.sub_add_cancel hk₁, rfl⟩
      have hadj2 : G.Adj (.rightB ⟨0, by omega⟩) (.rightA ⟨0, by omega⟩) := trivial
      exact (hp.trans hadj1.reachable).trans hadj2.reachable
    · have hp := hP1 (k₁ - 1) (by omega)
      have hadj1 : G.Adj (.path1 ⟨k₁ - 1, by omega⟩) (.rightA ⟨0, by omega⟩) :=
        ⟨hodd, Nat.sub_add_cancel hk₁, rfl⟩
      exact hp.trans hadj1.reachable
  have hR_B : ∀ j : Fin r, G.Reachable base (.rightB j) := fun j ↦
    hR_one.trans (show G.Adj (.rightA ⟨0, by omega⟩) (.rightB j) from trivial).reachable
  have hR_A : ∀ i : Fin r, G.Reachable base (.rightA i) := fun i ↦
    (hR_B ⟨0, by omega⟩).trans
      (show G.Adj (.rightB ⟨0, by omega⟩) (.rightA i) from trivial).reachable
  have hall : ∀ v : IrregVert r l k₁ k₂, G.Reachable base v := fun v ↦ by
    cases v with
    | leftA i => exact hL_A i
    | leftB j => exact hL_B j
    | rightA i => exact hR_A i
    | rightB j => exact hR_B j
    | path1 i => exact hP1 i.1 i.2
    | path2 i => exact hP2 i.1 i.2
  exact { preconnected := fun u v ↦ (hall u).symm.trans (hall v), nonempty := ⟨base⟩ }

/-- Exact edge count and minimum degree of `irregBipartiteGraph r l k₁ k₂` (`3 ≤ r`, `3 ≤ l`,
`1 ≤ k₁`, `1 ≤ k₂`): `|E| = r² + l² + k₁ + k₂ + 2` and `minDegree = 2` (Section 4.2, L388, L395). -/
theorem card_edgeFinset_and_minDegree_irregBipartiteGraph {r l k₁ k₂ : ℕ}
    (hr : 3 ≤ r) (hl : 3 ≤ l) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (irregBipartiteGraph r l k₁ k₂).edgeFinset.card = r ^ 2 + l ^ 2 + k₁ + k₂ + 2 ∧
    (irregBipartiteGraph r l k₁ k₂).minDegree = 2 := by
  let G := irregBipartiteGraph r l k₁ k₂
  have hdeg_leftB : ∀ j : Fin l, G.degree (.leftB j) = l := by
    intro j
    rw [← card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset (.leftB j) = Finset.univ.image IrregVert.leftA := by
      ext u; rw [mem_neighborFinset, irregBipartiteGraph_adj]
      cases u <;> simp [irregAdj]
    rw [hnb, Finset.card_image_of_injective _ (fun _ _ h ↦ IrregVert.leftA.inj h),
      Finset.card_univ, Fintype.card_fin]
  have hdeg_leftA : ∀ i : Fin l, G.degree (.leftA i) =
      l + (if i.1 = 0 then 1 else 0) + (if i.1 = 1 then 1 else 0) := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    let base : Finset (IrregVert r l k₁ k₂) := Finset.univ.image IrregVert.leftB
    let ext1 : Finset (IrregVert r l k₁ k₂) :=
      if i.1 = 0 then {.path1 ⟨0, by omega⟩} else ∅
    let ext2 : Finset (IrregVert r l k₁ k₂) :=
      if i.1 = 1 then {.path2 ⟨0, by omega⟩} else ∅
    have hnb : G.neighborFinset (.leftA i) = (base ∪ ext1) ∪ ext2 := by
      ext u; rw [mem_neighborFinset, irregBipartiteGraph_adj]
      cases u with
      | leftB j => simp [base, ext1, ext2, irregAdj]
      | path1 j =>
        by_cases h0 : i.1 = 0
        · simp [base, ext1, ext2, h0, irregAdj, Fin.ext_iff]
        · simp only [base, ext1, ext2, h0, irregAdj, ↓reduceIte, mem_union, mem_image, mem_univ,
            true_and, reduceCtorEq, exists_false, notMem_empty, or_self, false_and, false_iff]
          split_ifs <;> simp
      | path2 j =>
        by_cases h1 : i.1 = 1
        · simp [base, ext1, ext2, h1, irregAdj, Fin.ext_iff]
        · simp only [base, ext1, ext2, h1, irregAdj, ↓reduceIte, mem_union, mem_image, mem_univ,
            true_and, reduceCtorEq, exists_false, notMem_empty, or_false, false_and, false_iff]
          split_ifs <;> simp
      | _ =>
        simp only [base, ext1, ext2, irregAdj, mem_union, mem_image, mem_univ, true_and]
        split_ifs <;> simp
    have hd1 : Disjoint base ext1 := Finset.disjoint_left.mpr fun u hu h1 ↦ by
      simp only [base, mem_image] at hu; rcases hu with ⟨_, _, rfl⟩
      simp only [ext1] at h1; split_ifs at h1 <;> simp at h1
    have hd2 : Disjoint (base ∪ ext1) ext2 := Finset.disjoint_left.mpr fun u hu h2 ↦ by
      simp only [ext2] at h2; split_ifs at h2 <;> simp only [mem_singleton, notMem_empty] at h2
      subst h2
      rcases mem_union.mp hu with hb | h1
      · simp [base] at hb
      · simp only [ext1] at h1; split_ifs at h1 <;> simp at h1
    rw [hnb, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hb_card : base.card = l := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ IrregVert.leftB.inj h),
        Finset.card_univ, Fintype.card_fin]
    have h1_card : ext1.card = if i.1 = 0 then 1 else 0 := by
      by_cases h : i.1 = 0 <;> simp [ext1, h]
    have h2_card : ext2.card = if i.1 = 1 then 1 else 0 := by
      by_cases h : i.1 = 1 <;> simp [ext2, h]
    rw [hb_card, h1_card, h2_card]
  have hdeg_rightA : ∀ i : Fin r, G.degree (.rightA i) =
      r + (if Odd k₁ ∧ i.1 = 0 then 1 else 0) + (if Odd k₂ ∧ i.1 = 1 then 1 else 0) := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    let base : Finset (IrregVert r l k₁ k₂) := Finset.univ.image IrregVert.rightB
    let ext1 : Finset (IrregVert r l k₁ k₂) :=
      if Odd k₁ ∧ i.1 = 0 then {.path1 ⟨k₁ - 1, by omega⟩} else ∅
    let ext2 : Finset (IrregVert r l k₁ k₂) :=
      if Odd k₂ ∧ i.1 = 1 then {.path2 ⟨k₂ - 1, by omega⟩} else ∅
    have hnb : G.neighborFinset (.rightA i) = (base ∪ ext1) ∪ ext2 := by
      ext u; rw [mem_neighborFinset, irregBipartiteGraph_adj]
      cases u with
      | rightB j => simp [base, ext1, ext2, irregAdj]
      | path1 j =>
        by_cases h1 : Odd k₁ ∧ i.1 = 0
        · simp only [base, ext1, ext2, h1, ↓reduceIte, irregAdj, mem_union, mem_image, mem_univ,
            true_and, mem_singleton, reduceCtorEq, exists_false, false_or,
            IrregVert.path1.injEq, Fin.ext_iff]
          split_ifs <;> simp <;> omega
        · simp only [base, ext1, ext2, h1, ↓reduceIte, irregAdj, mem_union, mem_image, mem_univ,
            true_and, notMem_empty, reduceCtorEq, exists_false, or_false]
          split_ifs <;> simp <;> tauto
      | path2 j =>
        by_cases h2 : Odd k₂ ∧ i.1 = 1
        · simp only [base, ext1, ext2, h2, ↓reduceIte, irregAdj, mem_union, mem_image, mem_univ,
            true_and, mem_singleton, reduceCtorEq, exists_false, false_or,
            IrregVert.path2.injEq, Fin.ext_iff]
          split_ifs <;> simp <;> omega
        · simp only [base, ext1, ext2, h2, ↓reduceIte, irregAdj, mem_union, mem_image, mem_univ,
            true_and, notMem_empty, reduceCtorEq, exists_false, or_false]
          split_ifs <;> simp <;> tauto
      | _ =>
        simp only [base, ext1, ext2, irregAdj, mem_union, mem_image, mem_univ, true_and]
        split_ifs <;> simp
    have hd1 : Disjoint base ext1 := Finset.disjoint_left.mpr fun u hu h1 ↦ by
      simp only [base, mem_image] at hu; rcases hu with ⟨_, _, rfl⟩
      simp only [ext1] at h1; split_ifs at h1 <;> simp at h1
    have hd2 : Disjoint (base ∪ ext1) ext2 := Finset.disjoint_left.mpr fun u hu h2 ↦ by
      simp only [ext2] at h2; split_ifs at h2 <;> simp only [mem_singleton, notMem_empty] at h2
      subst h2
      rcases mem_union.mp hu with hb | h1
      · simp [base] at hb
      · simp only [ext1] at h1; split_ifs at h1 <;> simp at h1
    rw [hnb, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hb_card : base.card = r := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ IrregVert.rightB.inj h),
        Finset.card_univ, Fintype.card_fin]
    have h1_card : ext1.card = if Odd k₁ ∧ i.1 = 0 then 1 else 0 := by
      by_cases h : Odd k₁ ∧ i.1 = 0 <;> simp [ext1, h]
    have h2_card : ext2.card = if Odd k₂ ∧ i.1 = 1 then 1 else 0 := by
      by_cases h : Odd k₂ ∧ i.1 = 1 <;> simp [ext2, h]
    rw [hb_card, h1_card, h2_card]
  have hdeg_rightB : ∀ i : Fin r, G.degree (.rightB i) =
      r + (if Even k₁ ∧ i.1 = 0 then 1 else 0) + (if Even k₂ ∧ i.1 = 1 then 1 else 0) := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    let base : Finset (IrregVert r l k₁ k₂) := Finset.univ.image IrregVert.rightA
    let ext1 : Finset (IrregVert r l k₁ k₂) :=
      if Even k₁ ∧ i.1 = 0 then {.path1 ⟨k₁ - 1, by omega⟩} else ∅
    let ext2 : Finset (IrregVert r l k₁ k₂) :=
      if Even k₂ ∧ i.1 = 1 then {.path2 ⟨k₂ - 1, by omega⟩} else ∅
    have hnb : G.neighborFinset (.rightB i) = (base ∪ ext1) ∪ ext2 := by
      ext u; rw [mem_neighborFinset, irregBipartiteGraph_adj]
      cases u with
      | rightA j => simp [base, ext1, ext2, irregAdj]
      | path1 j =>
        by_cases h1 : Even k₁ ∧ i.1 = 0
        · simp only [base, ext1, ext2, h1, ↓reduceIte, irregAdj, mem_union, mem_image, mem_univ,
            true_and, mem_singleton, reduceCtorEq, exists_false, false_or,
            IrregVert.path1.injEq, Fin.ext_iff]
          split_ifs <;> simp <;> omega
        · simp only [base, ext1, ext2, h1, ↓reduceIte, irregAdj, mem_union, mem_image, mem_univ,
            true_and, notMem_empty, reduceCtorEq, exists_false, or_false]
          split_ifs <;> simp <;> tauto
      | path2 j =>
        by_cases h2 : Even k₂ ∧ i.1 = 1
        · simp only [base, ext1, ext2, h2, ↓reduceIte, irregAdj, mem_union, mem_image, mem_univ,
            true_and, mem_singleton, reduceCtorEq, exists_false, false_or,
            IrregVert.path2.injEq, Fin.ext_iff]
          split_ifs <;> simp <;> omega
        · simp only [base, ext1, ext2, h2, ↓reduceIte, irregAdj, mem_union, mem_image, mem_univ,
            true_and, notMem_empty, reduceCtorEq, exists_false, or_false]
          split_ifs <;> simp <;> tauto
      | _ =>
        simp only [base, ext1, ext2, irregAdj, mem_union, mem_image, mem_univ, true_and]
        split_ifs <;> simp
    have hd1 : Disjoint base ext1 := Finset.disjoint_left.mpr fun u hu h1 ↦ by
      simp only [base, mem_image] at hu; rcases hu with ⟨_, _, rfl⟩
      simp only [ext1] at h1; split_ifs at h1 <;> simp at h1
    have hd2 : Disjoint (base ∪ ext1) ext2 := Finset.disjoint_left.mpr fun u hu h2 ↦ by
      simp only [ext2] at h2; split_ifs at h2 <;> simp only [mem_singleton, notMem_empty] at h2
      subst h2
      rcases mem_union.mp hu with hb | h1
      · simp [base] at hb
      · simp only [ext1] at h1; split_ifs at h1 <;> simp at h1
    rw [hnb, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hb_card : base.card = r := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ IrregVert.rightA.inj h),
        Finset.card_univ, Fintype.card_fin]
    have h1_card : ext1.card = if Even k₁ ∧ i.1 = 0 then 1 else 0 := by
      by_cases h : Even k₁ ∧ i.1 = 0 <;> simp [ext1, h]
    have h2_card : ext2.card = if Even k₂ ∧ i.1 = 1 then 1 else 0 := by
      by_cases h : Even k₂ ∧ i.1 = 1 <;> simp [ext2, h]
    rw [hb_card, h1_card, h2_card]
  have hdeg_path1 : ∀ j : Fin k₁, G.degree (.path1 j) = 2 := by
    intro j
    rw [← card_neighborFinset_eq_degree]
    let leftNb : IrregVert r l k₁ k₂ :=
      if h : j.1 = 0 then .leftA ⟨0, by omega⟩ else .path1 ⟨j.1 - 1, by omega⟩
    let rightNb : IrregVert r l k₁ k₂ :=
      if h : j.1 + 1 = k₁ then
        if Even k₁ then .rightB ⟨0, by omega⟩ else .rightA ⟨0, by omega⟩
      else .path1 ⟨j.1 + 1, by omega⟩
    have hne : leftNb ≠ rightNb := by
      dsimp only [leftNb, rightNb]
      split_ifs with h1 h2 h3
      · simp
      · simp
      · simp
      · simp
      · simp
      · intro heq
        have := congrArg Fin.val (IrregVert.path1.inj heq)
        dsimp at this; omega
    have hnb : G.neighborFinset (.path1 j) = {leftNb, rightNb} := by
      ext u
      rw [mem_neighborFinset, irregBipartiteGraph_adj, mem_insert, mem_singleton]
      cases u with
      | leftA a =>
        dsimp only [irregAdj, leftNb, rightNb]
        split_ifs with h1 h2 h3 <;> simp [Fin.ext_iff, h1]
      | rightA a =>
        have hneL : IrregVert.rightA a ≠ leftNb := by dsimp only [leftNb]; split_ifs <;> simp
        simp only [hneL, false_or]
        dsimp only [irregAdj, rightNb]
        by_cases h2 : j.1 + 1 = k₁
        · by_cases h3 : Even k₁
          · have hno : ¬ Odd k₁ := Nat.not_odd_iff_even.mpr h3
            simp [h2, h3, hno]
          · have ho : Odd k₁ := Nat.not_even_iff_odd.mp h3
            simp [h2, h3, ho, Fin.ext_iff]
        · simp [h2]
      | rightB a =>
        have hneL : IrregVert.rightB a ≠ leftNb := by dsimp only [leftNb]; split_ifs <;> simp
        simp only [hneL, false_or]
        dsimp only [irregAdj, rightNb]
        by_cases h2 : j.1 + 1 = k₁
        · by_cases h3 : Even k₁
          · simp [h2, h3, Fin.ext_iff]
          · simp [h2, h3]
        · simp [h2]
      | path1 a =>
        dsimp only [irregAdj, leftNb, rightNb]
        split_ifs with h1 h2 h3 <;> simp [Fin.ext_iff] <;> omega
      | _ =>
        dsimp only [irregAdj, leftNb, rightNb]
        split_ifs <;> simp
    rw [hnb, Finset.card_pair hne]
  have hdeg_path2 : ∀ j : Fin k₂, G.degree (.path2 j) = 2 := by
    intro j
    rw [← card_neighborFinset_eq_degree]
    let leftNb : IrregVert r l k₁ k₂ :=
      if h : j.1 = 0 then .leftA ⟨1, by omega⟩ else .path2 ⟨j.1 - 1, by omega⟩
    let rightNb : IrregVert r l k₁ k₂ :=
      if h : j.1 + 1 = k₂ then
        if Even k₂ then .rightB ⟨1, by omega⟩ else .rightA ⟨1, by omega⟩
      else .path2 ⟨j.1 + 1, by omega⟩
    have hne : leftNb ≠ rightNb := by
      dsimp only [leftNb, rightNb]
      split_ifs with h1 h2 h3
      · simp
      · simp
      · simp
      · simp
      · simp
      · intro heq
        have := congrArg Fin.val (IrregVert.path2.inj heq)
        dsimp at this; omega
    have hnb : G.neighborFinset (.path2 j) = {leftNb, rightNb} := by
      ext u
      rw [mem_neighborFinset, irregBipartiteGraph_adj, mem_insert, mem_singleton]
      cases u with
      | leftA a =>
        dsimp only [irregAdj, leftNb, rightNb]
        split_ifs with h1 h2 h3 <;> simp [Fin.ext_iff, h1]
      | rightA a =>
        have hneL : IrregVert.rightA a ≠ leftNb := by dsimp only [leftNb]; split_ifs <;> simp
        simp only [hneL, false_or]
        dsimp only [irregAdj, rightNb]
        by_cases h2 : j.1 + 1 = k₂
        · by_cases h3 : Even k₂
          · have hno : ¬ Odd k₂ := Nat.not_odd_iff_even.mpr h3
            simp [h2, h3, hno]
          · have ho : Odd k₂ := Nat.not_even_iff_odd.mp h3
            simp [h2, h3, ho, Fin.ext_iff]
        · simp [h2]
      | rightB a =>
        have hneL : IrregVert.rightB a ≠ leftNb := by dsimp only [leftNb]; split_ifs <;> simp
        simp only [hneL, false_or]
        dsimp only [irregAdj, rightNb]
        by_cases h2 : j.1 + 1 = k₂
        · by_cases h3 : Even k₂
          · simp [h2, h3, Fin.ext_iff]
          · simp [h2, h3]
        · simp [h2]
      | path2 a =>
        dsimp only [irregAdj, leftNb, rightNb]
        split_ifs with h1 h2 h3 <;> simp [Fin.ext_iff] <;> omega
      | _ =>
        dsimp only [irregAdj, leftNb, rightNb]
        split_ifs <;> simp
    rw [hnb, Finset.card_pair hne]
  have hsum_deg : ∑ v : IrregVert r l k₁ k₂, G.degree v =
      2 * (r ^ 2 + l ^ 2 + k₁ + k₂ + 2) := by
    have h1 := Fintype.sum_equiv (irregVertEquiv r l k₁ k₂)
      (fun v ↦ G.degree v)
      (Sum.elim (Sum.elim (fun i ↦ G.degree (.leftA i)) (fun i ↦ G.degree (.leftB i)))
        (Sum.elim (Sum.elim (fun i ↦ G.degree (.rightA i)) (fun i ↦ G.degree (.rightB i)))
          (Sum.elim (fun i ↦ G.degree (.path1 i)) (fun i ↦ G.degree (.path2 i)))))
      (fun v ↦ by cases v <;> rfl)
    rw [h1]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      hdeg_leftA, hdeg_leftB, hdeg_rightA, hdeg_rightB, hdeg_path1, hdeg_path2,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hfin0 : ∀ m : ℕ, 2 ≤ m →
        (∑ i : Fin m, if i.1 = 0 then (1 : ℕ) else 0) = 1 := fun m hm ↦ by
      rw [← Finset.card_filter]
      have h : (Finset.univ.filter fun i : Fin m ↦ i.1 = 0) = {⟨0, by omega⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [h, Finset.card_singleton]
    have hfin1 : ∀ m : ℕ, 2 ≤ m →
        (∑ i : Fin m, if i.1 = 1 then (1 : ℕ) else 0) = 1 := fun m hm ↦ by
      rw [← Finset.card_filter]
      have h : (Finset.univ.filter fun i : Fin m ↦ i.1 = 1) = {⟨1, by omega⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [h, Finset.card_singleton]
    have hpar0 : ∀ (p : Prop) [Decidable p] (m : ℕ), 2 ≤ m →
        (∑ i : Fin m, if p ∧ i.1 = 0 then (1 : ℕ) else 0) = if p then 1 else 0 := by
      intro p _ m hm
      by_cases hp : p
      · simp only [hp, true_and, ↓reduceIte]; exact hfin0 m hm
      · simp [hp]
    have hpar1 : ∀ (p : Prop) [Decidable p] (m : ℕ), 2 ≤ m →
        (∑ i : Fin m, if p ∧ i.1 = 1 then (1 : ℕ) else 0) = if p then 1 else 0 := by
      intro p _ m hm
      by_cases hp : p
      · simp only [hp, true_and, ↓reduceIte]; exact hfin1 m hm
      · simp [hp]
    rw [hfin0 l (by omega), hfin1 l (by omega),
      hpar0 (Odd k₁) r (by omega), hpar1 (Odd k₂) r (by omega),
      hpar0 (Even k₁) r (by omega), hpar1 (Even k₂) r (by omega)]
    have hk1_par : (if Odd k₁ then 1 else 0) + (if Even k₁ then 1 else 0) = 1 := by
      rcases Nat.even_or_odd k₁ with h | h
      · have hno : ¬ Odd k₁ := Nat.not_odd_iff_even.mpr h
        simp [h, hno]
      · have hne : ¬ Even k₁ := Nat.not_even_iff_odd.mpr h
        simp [h, hne]
    have hk2_par : (if Odd k₂ then 1 else 0) + (if Even k₂ then 1 else 0) = 1 := by
      rcases Nat.even_or_odd k₂ with h | h
      · have hno : ¬ Odd k₂ := Nat.not_odd_iff_even.mpr h
        simp [h, hno]
      · have hne : ¬ Even k₂ := Nat.not_even_iff_odd.mpr h
        simp [h, hne]
    nlinarith [hk1_par, hk2_par]
  have hE : G.edgeFinset.card = r ^ 2 + l ^ 2 + k₁ + k₂ + 2 := by
    have hhs := G.sum_degrees_eq_twice_card_edges
    omega
  have hmin : G.minDegree = 2 := by
    have : Nonempty (IrregVert r l k₁ k₂) := ⟨.leftA ⟨0, by omega⟩⟩
    apply le_antisymm
    · have hp := hdeg_path1 ⟨0, by omega⟩
      rw [← hp]; exact G.minDegree_le_degree _
    · apply G.le_minDegree_of_forall_le_degree
      intro v
      cases v with
      | leftA i => rw [hdeg_leftA]; omega
      | leftB i => rw [hdeg_leftB]; omega
      | rightA i => rw [hdeg_rightA]; omega
      | rightB i => rw [hdeg_rightB]; omega
      | path1 i => rw [hdeg_path1]
      | path2 i => rw [hdeg_path2]
  exact ⟨hE, hmin⟩

end IrregularBipartiteFamilyDefs

end Papers.arxiv_2304_12872
