module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeCaseForkExt
import Papers.arxiv_2301_01696.TreeCaseForkDefAPI

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.3 (`TreeCaseForkChain`): `forkQ` Neighbourhoods & Degree-2 Chain Decomposition

This module provides the structural building blocks for Claims 1–7 of `lem:main_forks`
(`arXiv:2301.01696`, Section 4.3, `main.tex:1994–2275`):
1. Exact neighbourhood characterisations of all vertex classes in `forkQ k a b`.
2. Even-edge uniqueness and adjacency characterisation in a rainbow `T`-copy `S`.
3. Generic degree-`2` `Q`-chain decomposition (`fork_deg2_chain_split`): any path of
   degree-`2` internal vertices in `forkQ` has at most one break in `S`.
4. Symmetric length-`2m` path split (`fork_sym_path_split`): if no non-external `2`-path of
   length `> m` in `S` meets the chain, the chain splits at the midpoint `m` into two disjoint
   even-vertex length-`m` rays with degree-`≥ 3` sources and distinct degree-`1` leaves.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. Exact Neighbourhoods in `forkQ k a b` -/

section ForkQNeighbors

/-- Helper: every edge `(x, y)` of `forkQ k a b` falls into one of the `4` path families
(`S`, `M`, `B`, `L`), unpacked via `mem_forkPathEdges_iff`. -/
theorem forkQ_adj_unpack {k a b x y : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hadj : (forkQ k a b).toSimpleGraph.Adj x y) :
    ∃ v < 2 * k * (2 * k),
      ((x, y) ∈ forkPathEdges (forkV1 v) (forkMid k a b 0 v) a (forkSInt k a v) ∨
       (y, x) ∈ forkPathEdges (forkV1 v) (forkMid k a b 0 v) a (forkSInt k a v)) ∨
      ((x, y) ∈ forkPathEdges (forkV1 v) (forkMid k a b 1 v) b (forkMInt k a b v) ∨
       (y, x) ∈ forkPathEdges (forkV1 v) (forkMid k a b 1 v) b (forkMInt k a b v)) ∨
      ((x, y) ∈ forkPathEdges (forkV2 v) (forkV1 v) a (forkBInt k a b v) ∨
       (y, x) ∈ forkPathEdges (forkV2 v) (forkV1 v) a (forkBInt k a b v)) ∨
      ((x, y) ∈ forkPathEdges (forkV2 v) (forkMid k a b 2 v) b (forkLInt k a b v) ∨
       (y, x) ∈ forkPathEdges (forkV2 v) (forkMid k a b 2 v) b (forkLInt k a b v)) := by
  have _ := ha; have _ := hb
  rcases (Graph.toSimpleGraph_adj.mp hadj).2 with h | h
  · obtain ⟨v, hv, h1 | h2 | h3 | h4⟩ := forkQ_mem_edges_iff.mp h
    · exact ⟨v, hv, Or.inl (Or.inl h1)⟩
    · exact ⟨v, hv, Or.inr (Or.inl (Or.inl h2))⟩
    · exact ⟨v, hv, Or.inr (Or.inr (Or.inl (Or.inl h3)))⟩
    · exact ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
  · obtain ⟨v, hv, h1 | h2 | h3 | h4⟩ := forkQ_mem_edges_iff.mp h
    · exact ⟨v, hv, Or.inl (Or.inr h1)⟩
    · exact ⟨v, hv, Or.inr (Or.inl (Or.inr h2))⟩
    · exact ⟨v, hv, Or.inr (Or.inr (Or.inl (Or.inr h3)))⟩
    · exact ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr h4)))⟩

private theorem forkQ_mul_two (k a b : ℕ) :
    2 * (2 * k * (2 * k)) * (a - 1) =
        (2 * k * (2 * k)) * (a - 1) + (2 * k * (2 * k)) * (a - 1) ∧
    2 * (2 * k * (2 * k)) * (b - 1) =
        (2 * k * (2 * k)) * (b - 1) + (2 * k * (2 * k)) * (b - 1) :=
  ⟨by ring, by ring⟩

/-- Exact neighbours of `forkSInt k a v t` (`1 ≤ t < a`) in `forkQ k a b`. -/
theorem forkQ_adj_forkSInt {k a b v t q : ℕ} (hv : v < 2 * k * (2 * k))
    (ht1 : 1 ≤ t) (ht2 : t < a) (hb : 1 ≤ b)
    (hadj : (forkQ k a b).toSimpleGraph.Adj (forkSInt k a v t) q) :
    q = (if t = 1 then forkV1 v else forkSInt k a v (t - 1)) ∨
    q = (if t + 1 < a then forkSInt k a v (t + 1) else forkMid k a b 0 v) := by
  have ⟨h2a, h2b⟩ := forkQ_mul_two k a b
  have hSb := forkSInt_bounds (a := a) hv ht1 ht2
  obtain ⟨v', hv', (h | h) | (h | h) | (h | h) | (h | h)⟩ :=
    forkQ_adj_unpack (by omega) hb hadj
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨h1, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := forkSInt_inj ht1 ht2 hs1 (by omega) h1
      right; simp only [hs2, ↓reduceIte]; exact h2
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := forkSInt_inj ht1 ht2 (by omega) (by omega) h1
      right; simp only [show ¬(a - 1 + 1 < a) by omega, ↓reduceIte]; exact h2
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨h1, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := forkSInt_inj ht1 ht2 le_rfl (by omega) h2
      left; simp only [↓reduceIte]; exact h1
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, hte⟩ := forkSInt_inj ht1 ht2 (by omega) hs2 h2
      left; simp only [show ¬(t = 1) by omega, ↓reduceIte]
      rw [h1, show t - 1 = s by omega]
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hv' hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) (t := b - 1) hv' (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hv' le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hv' (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hv' hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) (t := a - 1) hv' (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hv' le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hv' (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hv' hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) (t := b - 1) hv' (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hv' le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hv' (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega

/-- Exact neighbours of `forkMInt k a b v t` (`1 ≤ t < b`) in `forkQ k a b`. -/
theorem forkQ_adj_forkMInt {k a b v t q : ℕ} (hv : v < 2 * k * (2 * k))
    (ha : 1 ≤ a) (ht1 : 1 ≤ t) (ht2 : t < b)
    (hadj : (forkQ k a b).toSimpleGraph.Adj (forkMInt k a b v t) q) :
    q = (if t = 1 then forkV1 v else forkMInt k a b v (t - 1)) ∨
    q = (if t + 1 < b then forkMInt k a b v (t + 1) else forkMid k a b 1 v) := by
  have ⟨h2a, h2b⟩ := forkQ_mul_two k a b
  have hMb := forkMInt_bounds (a := a) (b := b) hv ht1 ht2
  obtain ⟨v', hv', (h | h) | (h | h) | (h | h) | (h | h)⟩ :=
    forkQ_adj_unpack ha (by omega) hadj
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hv' hs1 (by omega)).2; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) (t := a - 1) hv' (by omega) (by omega)).2; omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hv' le_rfl (by omega)).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hv' (by omega) hs2).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨h1, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := forkMInt_inj ht1 ht2 hs1 (by omega) h1
      right; simp only [hs2, ↓reduceIte]; exact h2
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := forkMInt_inj ht1 ht2 (by omega) (by omega) h1
      right; simp only [show ¬(b - 1 + 1 < b) by omega, ↓reduceIte]; exact h2
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨h1, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := forkMInt_inj ht1 ht2 le_rfl (by omega) h2
      left; simp only [↓reduceIte]; exact h1
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, hte⟩ := forkMInt_inj ht1 ht2 (by omega) hs2 h2
      left; simp only [show ¬(t = 1) by omega, ↓reduceIte]
      rw [h1, show t - 1 = s by omega]
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hv' hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) (t := a - 1) hv' (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hv' le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hv' (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hv' hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) (t := b - 1) hv' (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hv' le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hv' (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega

/-- Exact neighbours of `forkBInt k a b v t` (`1 ≤ t < a`) in `forkQ k a b`. -/
theorem forkQ_adj_forkBInt {k a b v t q : ℕ} (hv : v < 2 * k * (2 * k))
    (ht1 : 1 ≤ t) (ht2 : t < a) (hb : 1 ≤ b)
    (hadj : (forkQ k a b).toSimpleGraph.Adj (forkBInt k a b v t) q) :
    q = (if t = 1 then forkV2 v else forkBInt k a b v (t - 1)) ∨
    q = (if t + 1 < a then forkBInt k a b v (t + 1) else forkV1 v) := by
  have ⟨h2a, h2b⟩ := forkQ_mul_two k a b
  have hBb := forkBInt_bounds (a := a) (b := b) hv ht1 ht2
  obtain ⟨v', hv', (h | h) | (h | h) | (h | h) | (h | h)⟩ :=
    forkQ_adj_unpack (by omega) hb hadj
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hv' hs1 (by omega)).2; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) (t := a - 1) hv' (by omega) (by omega)).2; omega
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hv' le_rfl (by omega)).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hv' (by omega) hs2).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hv' hs1 (by omega)).2; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) (t := b - 1) hv' (by omega) (by omega)).2; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hv' le_rfl (by omega)).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hv' (by omega) hs2).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨h1, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := forkBInt_inj ht1 ht2 hs1 (by omega) h1
      right; simp only [hs2, ↓reduceIte]; exact h2
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := forkBInt_inj ht1 ht2 (by omega) (by omega) h1
      right; simp only [show ¬(a - 1 + 1 < a) by omega, ↓reduceIte]; exact h2
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨h1, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := forkBInt_inj ht1 ht2 le_rfl (by omega) h2
      left; simp only [↓reduceIte]; exact h1
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, hte⟩ := forkBInt_inj ht1 ht2 (by omega) hs2 h2
      left; simp only [show ¬(t = 1) by omega, ↓reduceIte]
      rw [h1, show t - 1 = s by omega]
    · obtain ⟨_, h2⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hv' hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) (t := b - 1) hv' (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hv' le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hv' (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega

/-- Exact neighbours of `forkLInt k a b v t` (`1 ≤ t < b`) in `forkQ k a b`. -/
theorem forkQ_adj_forkLInt {k a b v t q : ℕ} (hv : v < 2 * k * (2 * k))
    (ha : 1 ≤ a) (ht1 : 1 ≤ t) (ht2 : t < b)
    (hadj : (forkQ k a b).toSimpleGraph.Adj (forkLInt k a b v t) q) :
    q = (if t = 1 then forkV2 v else forkLInt k a b v (t - 1)) ∨
    q = (if t + 1 < b then forkLInt k a b v (t + 1) else forkMid k a b 2 v) := by
  have ⟨h2a, h2b⟩ := forkQ_mul_two k a b
  have hLb := forkLInt_bounds (a := a) (b := b) hv ht1 ht2
  obtain ⟨v', hv', (h | h) | (h | h) | (h | h) | (h | h)⟩ :=
    forkQ_adj_unpack ha (by omega) hadj
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hv' hs1 (by omega)).2; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) (t := a - 1) hv' (by omega) (by omega)).2; omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hv' le_rfl (by omega)).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hv' (by omega) hs2).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hv' hs1 (by omega)).2; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) (t := b - 1) hv' (by omega) (by omega)).2; omega
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hv' le_rfl (by omega)).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hv' (by omega) hs2).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hv' hs1 (by omega)).2; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) (t := a - 1) hv' (by omega) (by omega)).2; omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hv' le_rfl (by omega)).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hv' (by omega) hs2).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he; have := forkV1_lt hv'; omega
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨h1, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hv'; omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := forkLInt_inj ht1 ht2 hs1 (by omega) h1
      right; simp only [hs2, ↓reduceIte]; exact h2
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := forkLInt_inj ht1 ht2 (by omega) (by omega) h1
      right; simp only [show ¬(b - 1 + 1 < b) by omega, ↓reduceIte]; exact h2
  · rcases (mem_forkPathEdges_iff (by omega)).mp h with
      ⟨h1, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := forkLInt_inj ht1 ht2 le_rfl (by omega) h2
      left; simp only [↓reduceIte]; exact h1
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, hte⟩ := forkLInt_inj ht1 ht2 (by omega) hs2 h2
      left; simp only [show ¬(t = 1) by omega, ↓reduceIte]
      rw [h1, show t - 1 = s by omega]
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega

/-- Exact neighbours of `forkMid k a b c v` (`c < 3`) in `forkQ k a b`. -/
theorem forkQ_adj_forkMid {k a b c v q : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hv : v < 2 * k * (2 * k)) (hc : c < 3)
    (hadj : (forkQ k a b).toSimpleGraph.Adj (forkMid k a b c v) q) :
    let v' := hexWallNbr k v ⟨c, hc⟩
    (c = 0 → q = (if a = 1 then forkV1 v else forkSInt k a v (a - 1)) ∨
             q = (if a = 1 then forkV1 v' else forkSInt k a v' (a - 1))) ∧
    (c = 1 → q = (if b = 1 then forkV1 v else forkMInt k a b v (b - 1)) ∨
             q = (if b = 1 then forkV1 v' else forkMInt k a b v' (b - 1))) ∧
    (c = 2 → q = (if b = 1 then forkV2 v else forkLInt k a b v (b - 1)) ∨
             q = (if b = 1 then forkV2 v' else forkLInt k a b v' (b - 1))) := by
  have ⟨h2a, h2b⟩ := forkQ_mul_two k a b
  have hM := forkMid_ge (k := k) (a := a) (b := b) (c := c) (v := v)
  obtain ⟨u, hu, (h | h) | (h | h) | (h | h) | (h | h)⟩ := forkQ_adj_unpack ha hb hadj
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hu; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hu; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hu hs1 (by omega)).2; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) (t := a - 1) hu (by omega) (by omega)).2; omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨ha1, he⟩ | ⟨ha2, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, hvu⟩ := (forkMid_eq_iff (c₂ := 0) hk hv hu hc (by omega)).mp h2
      refine ⟨fun _ => ?_, fun h0 => by omega, fun h0 => by omega⟩
      subst ha1; simp only [↓reduceIte]
      rcases hvu with hvu | hvu
      · rw [hvu]; exact Or.inl h1
      · right; rw [hvu, hexWallNbr_invol hk hu ⟨0, by omega⟩]; exact h1
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hu le_rfl (by omega)).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hu (by omega) hs2).2; omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, hvu⟩ := (forkMid_eq_iff (c₂ := 0) hk hv hu hc (by omega)).mp h2
      refine ⟨fun _ => ?_, fun h0 => by omega, fun h0 => by omega⟩
      simp only [show a ≠ 1 by omega, ↓reduceIte]
      rcases hvu with hvu | hvu
      · rw [hvu]; exact Or.inl h1
      · right; rw [hvu, hexWallNbr_invol hk hu ⟨0, by omega⟩]; exact h1
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hu; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV1_lt hu; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hu hs1 (by omega)).2; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) (t := b - 1) hu (by omega) (by omega)).2; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨hb1, he⟩ | ⟨hb2, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, hvu⟩ := (forkMid_eq_iff (c₂ := 1) hk hv hu hc (by omega)).mp h2
      refine ⟨fun h0 => by omega, fun _ => ?_, fun h0 => by omega⟩
      subst hb1; simp only [↓reduceIte]
      rcases hvu with hvu | hvu
      · rw [hvu]; exact Or.inl h1
      · right; rw [hvu, hexWallNbr_invol hk hu ⟨1, by omega⟩]; exact h1
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hu le_rfl (by omega)).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hu (by omega) hs2).2; omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, hvu⟩ := (forkMid_eq_iff (c₂ := 1) hk hv hu hc (by omega)).mp h2
      refine ⟨fun h0 => by omega, fun _ => ?_, fun h0 => by omega⟩
      simp only [show b ≠ 1 by omega, ↓reduceIte]
      rcases hvu with hvu | hvu
      · rw [hvu]; exact Or.inl h1
      · right; rw [hvu, hexWallNbr_invol hk hu ⟨1, by omega⟩]; exact h1
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hu; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hu; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hu hs1 (by omega)).2; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) (t := a - 1) hu (by omega) (by omega)).2; omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he; have := forkV1_lt hu; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hu le_rfl (by omega)).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hu (by omega) hs2).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he; have := forkV1_lt hu; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hu; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; have := forkV2_lt hu; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hu hs1 (by omega)).2; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) (t := b - 1) hu (by omega) (by omega)).2; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨hb1, he⟩ | ⟨hb2, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, hvu⟩ := (forkMid_eq_iff (c₂ := 2) hk hv hu hc (by omega)).mp h2
      refine ⟨fun h0 => by omega, fun h0 => by omega, fun _ => ?_⟩
      subst hb1; simp only [↓reduceIte]
      rcases hvu with hvu | hvu
      · rw [hvu]; exact Or.inl h1
      · right; rw [hvu, hexWallNbr_invol hk hu ⟨2, by omega⟩]; exact h1
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hu le_rfl (by omega)).2; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hu (by omega) hs2).2; omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨rfl, hvu⟩ := (forkMid_eq_iff (c₂ := 2) hk hv hu hc (by omega)).mp h2
      refine ⟨fun h0 => by omega, fun h0 => by omega, fun _ => ?_⟩
      simp only [show b ≠ 1 by omega, ↓reduceIte]
      rcases hvu with hvu | hvu
      · rw [hvu]; exact Or.inl h1
      · right; rw [hvu, hexWallNbr_invol hk hu ⟨2, by omega⟩]; exact h1

/-- Exact neighbours of `forkV1 v` in `forkQ k a b`: `S`-start, `M`-start, and `B`-end. -/
theorem forkQ_adj_forkV1 {k a b v q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hv : v < 2 * k * (2 * k))
    (hadj : (forkQ k a b).toSimpleGraph.Adj (forkV1 v) q) :
    q = (if a = 1 then forkMid k a b 0 v else forkSInt k a v 1) ∨
    q = (if b = 1 then forkMid k a b 1 v else forkMInt k a b v 1) ∨
    q = (if a = 1 then forkV2 v else forkBInt k a b v (a - 1)) := by
  have ⟨h2a, h2b⟩ := forkQ_mul_two k a b
  have hV1 := forkV1_lt hv
  obtain ⟨u, hu, (h | h) | (h | h) | (h | h) | (h | h)⟩ := forkQ_adj_unpack ha hb hadj
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨ha1, he⟩ | ⟨ha2, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      have : v = u := by simp only [forkV1_def] at h1; omega
      subst this; subst ha1; left; simp only [↓reduceIte]; exact h2
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      have : v = u := by simp only [forkV1_def] at h1; omega
      subst this; left; simp only [show a ≠ 1 by omega, ↓reduceIte]; exact h2
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hu hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) (t := a - 1) hu (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := u); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hu le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hu (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := u); omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨hb1, he⟩ | ⟨hb2, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      have : v = u := by simp only [forkV1_def] at h1; omega
      subst this; subst hb1; right; left; simp only [↓reduceIte]; exact h2
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      have : v = u := by simp only [forkV1_def] at h1; omega
      subst this; right; left; simp only [show b ≠ 1 by omega, ↓reduceIte]; exact h2
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hu hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) (t := b - 1) hu (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := u); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hu le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hu (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := u); omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; exact absurd h1 (forkV1_ne_forkV2 v u)
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; exact absurd h1 (forkV1_ne_forkV2 v u)
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hu hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) (t := a - 1) hu (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨ha1, he⟩ | ⟨ha2, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      have : v = u := by simp only [forkV1_def] at h2; omega
      subst this; subst ha1; right; right; simp only [↓reduceIte]; exact h1
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hu le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hu (by omega) hs2).1; omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      have : v = u := by simp only [forkV1_def] at h2; omega
      subst this; right; right; simp only [show a ≠ 1 by omega, ↓reduceIte]; exact h1
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; exact absurd h1 (forkV1_ne_forkV2 v u)
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; exact absurd h1 (forkV1_ne_forkV2 v u)
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hu hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) (t := b - 1) hu (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := u); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hu le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hu (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := u); omega

/-- Exact neighbours of `forkV2 v` in `forkQ k a b`: `B`-start and `L`-start. -/
theorem forkQ_adj_forkV2 {k a b v q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hv : v < 2 * k * (2 * k))
    (hadj : (forkQ k a b).toSimpleGraph.Adj (forkV2 v) q) :
    q = (if a = 1 then forkV1 v else forkBInt k a b v 1) ∨
    q = (if b = 1 then forkMid k a b 2 v else forkLInt k a b v 1) := by
  have ⟨h2a, h2b⟩ := forkQ_mul_two k a b
  have hV2 := forkV2_lt hv
  obtain ⟨u, hu, (h | h) | (h | h) | (h | h) | (h | h)⟩ := forkQ_adj_unpack ha hb hadj
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; exact absurd h1.symm (forkV1_ne_forkV2 u v)
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; exact absurd h1.symm (forkV1_ne_forkV2 u v)
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hu hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) (t := a - 1) hu (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := u); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hu le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkSInt_bounds (a := a) hu (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := u); omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; exact absurd h1.symm (forkV1_ne_forkV2 u v)
    · obtain ⟨h1, _⟩ := Prod.mk.inj he; exact absurd h1.symm (forkV1_ne_forkV2 u v)
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hu hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) (t := b - 1) hu (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := u); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hu le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkMInt_bounds (a := a) (b := b) hu (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := u); omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨ha1, he⟩ | ⟨ha2, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      have : v = u := by simp only [forkV2_def] at h1; omega
      subst this; subst ha1; left; simp only [↓reduceIte]; exact h2
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      have : v = u := by simp only [forkV2_def] at h1; omega
      subst this; left; simp only [show a ≠ 1 by omega, ↓reduceIte]; exact h2
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hu hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) (t := a - 1) hu (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff ha).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he; exact absurd h2.symm (forkV1_ne_forkV2 u v)
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hu le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkBInt_bounds (a := a) (b := b) hu (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he; exact absurd h2.symm (forkV1_ne_forkV2 u v)
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨hb1, he⟩ | ⟨hb2, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      have : v = u := by simp only [forkV2_def] at h1; omega
      subst this; subst hb1; right; simp only [↓reduceIte]; exact h2
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      have : v = u := by simp only [forkV2_def] at h1; omega
      subst this; right; simp only [show b ≠ 1 by omega, ↓reduceIte]; exact h2
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hu hs1 (by omega)).1; omega
    · obtain ⟨h1, _⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) (t := b - 1) hu (by omega) (by omega)).1; omega
  · rcases (mem_forkPathEdges_iff hb).mp h with ⟨_, he⟩ | ⟨_, he | ⟨s, hs1, hs2, he⟩ | he⟩
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := u); omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hu le_rfl (by omega)).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := (forkLInt_bounds (a := a) (b := b) hu (by omega) hs2).1; omega
    · obtain ⟨_, h2⟩ := Prod.mk.inj he
      have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := u); omega

end ForkQNeighbors

/-! ### 2. Even-Edge Uniqueness, Adjacency Characterisation & Degree-2 Chain Split -/

section ForkChainSplit

private theorem quotientHost_hasEdgeColor_of_adj {T : Graph} {coreMap : List (ℕ × ℕ)}
    {x : CpHomInstance} {u v : ℕ}
    (hadj : (quotientHost ((T, coreMap), x)).2.toGraph.toSimpleGraph.Adj u v) :
    ∃ c, (quotientHost ((T, coreMap), x)).2.HasEdgeColor u v c := by
  rcases (Graph.toSimpleGraph_adj.mp hadj).2 with h | h
  · simp only [quotientHost_def, EdgeColHost.toGraph_def, List.nil_append, List.mem_map] at h
    rcases h with ⟨⟨e, c⟩, hc, heq⟩
    dsimp only at heq
    exact ⟨c, Or.inl (by rw [← heq]; exact hc)⟩
  · simp only [quotientHost_def, EdgeColHost.toGraph_def, List.nil_append, List.mem_map] at h
    rcases h with ⟨⟨e, c⟩, hc, heq⟩
    dsimp only at heq
    exact ⟨c, Or.inr (by rw [← heq]; exact hc)⟩

/-- In a rainbow `T`-copy `S` inside `quotientHost`, every `forkQ`-edge `(q₁, q₂)` is realized by
a UNIQUE ordered pair `(u, v)` of adjacent EVEN vertices of `S` with `col u = q₁, col v = q₂`. -/
theorem fork_even_edge_exists_unique {T : Graph}
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ (forkQ k a b).vertices) (hq₂ : q₂ ∈ (forkQ k a b).vertices)
    (hadj : (forkQ k a b).toSimpleGraph.Adj q₁ q₂) :
    ∃! p : S.verts × S.verts,
      p.1.1.1 % 2 = 0 ∧ p.2.1.1 % 2 = 0 ∧
      lookupCol x.host x.colList (p.1.1.1 / 2) = q₁ ∧
      lookupCol x.host x.colList (p.2.1.1 / 2) = q₂ ∧
      S.coe.Adj p.1 p.2 := by
  let coreMap := forkCoreMap k a b sources raysA raysB
  obtain ⟨u, v, hu, hv, huv, hcu, hcv⟩ := hspec.edge_surj q₁ q₂ hq₁ hq₂ hadj
  have hsp := rainbow_coreEndpt_spec hspec hIso hRain hu hv huv
  rcases hsp.2.2 with ⟨hp1, hp2, hSadj⟩
  let g₁ := rainbow_coreEndpt hspec hIso hRain hu hv huv
  let g₂ := rainbow_coreEndpt hspec hIso hRain hv hu huv.symm
  let uS : S.verts := ⟨⟨2 * g₁.1, hp1⟩, S.edge_vert hSadj⟩
  let vS : S.verts := ⟨⟨2 * g₂.1, hp2⟩, S.edge_vert hSadj.symm⟩
  refine ⟨(uS, vS), ⟨by dsimp [uS]; omega, by dsimp [vS]; omega, ?_, ?_, hSadj⟩, ?_⟩
  · dsimp only [uS]; rw [Nat.mul_div_right _ (by omega), hsp.1, hcu]
  · dsimp only [vS]
    have hsp2 := rainbow_coreEndpt_spec hspec hIso hRain hv hu huv.symm
    rw [Nat.mul_div_right _ (by omega), hsp2.1, hcv]
  · rintro ⟨aS, bS⟩ ⟨ha_ev, hb_ev, ha_col, hb_col, habS⟩
    dsimp only at ha_ev hb_ev ha_col hb_col habS
    have haV : aS.1.1 / 2 ∈ x.host.vertices := by
      rcases (quotientHost_mem_vertices_iff aS.1.1).mp aS.1.2 with
        ⟨g, hg, hge⟩ | ⟨_, _, _, hte⟩
      · have : aS.1.1 / 2 = g := by omega
        rwa [this]
      · omega
    have hbV : bS.1.1 / 2 ∈ x.host.vertices := by
      rcases (quotientHost_mem_vertices_iff bS.1.1).mp bS.1.2 with
        ⟨g, hg, hge⟩ | ⟨_, _, _, hte⟩
      · have : bS.1.1 / 2 = g := by omega
        rwa [this]
      · omega
    have hHadj : (quotientHost ((T, coreMap), x)).2.toGraph.toSimpleGraph.Adj aS.1.1 bS.1.1 :=
      S.adj_sub habS
    have hGadj : x.host.toSimpleGraph.Adj (aS.1.1 / 2) (bS.1.1 / 2) := by
      obtain ⟨c, hc⟩ := quotientHost_hasEdgeColor_of_adj hHadj
      rw [quotientHost_hasEdgeColor_iff] at hc
      rcases hc with ⟨_, _, _,
        ⟨_, _, g₁', g₂', _, _, hga, _, h1, h2⟩ |
        ⟨_, _, _, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨_, _, _, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
      · have : aS.1.1 / 2 = g₁' := by omega
        have : bS.1.1 / 2 = g₂' := by omega
        rwa [‹aS.1.1 / 2 = g₁'›, ‹bS.1.1 / 2 = g₂'›]
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    have hp1' : 2 * (aS.1.1 / 2) ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices := by
      have : 2 * (aS.1.1 / 2) = aS.1.1 := by omega
      rw [this]; exact aS.1.2
    have hp2' : 2 * (bS.1.1 / 2) ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices := by
      have : 2 * (bS.1.1 / 2) = bS.1.1 := by omega
      rw [this]; exact bS.1.2
    have hSadj' : S.Adj ⟨2 * (aS.1.1 / 2), hp1'⟩ ⟨2 * (bS.1.1 / 2), hp2'⟩ := by
      have hae : (⟨2 * (aS.1.1 / 2), hp1'⟩ : {z // z ∈ _}) = aS.1 :=
        Subtype.ext (by dsimp only; omega)
      have hbe : (⟨2 * (bS.1.1 / 2), hp2'⟩ : {z // z ∈ _}) = bS.1 :=
        Subtype.ext (by dsimp only; omega)
      rw [hae, hbe]; exact habS
    obtain ⟨he1, he2⟩ := rainbow_coreEndpt_eq_of_adj hspec hIso hRain hu hv huv
      (g₁ := ⟨aS.1.1 / 2, haV⟩) (g₂ := ⟨bS.1.1 / 2, hbV⟩)
      (ha_col.trans hcu.symm) (hb_col.trans hcv.symm) hGadj hSadj'
    apply Prod.ext
    · apply Subtype.ext; apply Subtype.ext
      have := congrArg Subtype.val he1; dsimp only [uS, g₁] at this ⊢; omega
    · apply Subtype.ext; apply Subtype.ext
      have := congrArg Subtype.val he2; dsimp only [vS, g₂] at this ⊢; omega

/-- Adjacency characterisation for any EVEN vertex `u` in `S`: every even neighbour `w` induces
an edge `(col u, col w)` in `forkQ k a b`, and every odd neighbour `w` forces
`col u = forkSourceColor idx` for some `idx < 2 * (2k)^2` with `T`-edge from `w / 2 ∉ C` to
`sources[idx]`. -/
theorem fork_even_adj_char {T : Graph}
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    {u w : S.verts} (hu_ev : u.1.1 % 2 = 0) (hadj : S.coe.Adj u w) :
    (w.1.1 % 2 = 0 ∧
      lookupCol x.host x.colList (u.1.1 / 2) ∈ (forkQ k a b).vertices ∧
      lookupCol x.host x.colList (w.1.1 / 2) ∈ (forkQ k a b).vertices ∧
      (forkQ k a b).toSimpleGraph.Adj
        (lookupCol x.host x.colList (u.1.1 / 2))
        (lookupCol x.host x.colList (w.1.1 / 2))) ∨
    (w.1.1 % 2 = 1 ∧
      ∃ idx, ∃ _ : idx < 2 * (2 * k * (2 * k)),
        lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx ∧
        w.1.1 / 2 ∈ T.vertices ∧ w.1.1 / 2 ∉ coreVerts (forkCoreMap k a b sources raysA raysB) ∧
        T.toSimpleGraph.Adj (w.1.1 / 2) (sources.getD idx 0)) := by
  let coreMap := forkCoreMap k a b sources raysA raysB
  have hHadj : (quotientHost ((T, coreMap), x)).2.toGraph.toSimpleGraph.Adj u.1.1 w.1.1 :=
    S.adj_sub hadj
  obtain ⟨c, hc⟩ := quotientHost_hasEdgeColor_of_adj hHadj
  rw [quotientHost_hasEdgeColor_iff] at hc
  rcases hc with ⟨e, he, _,
    ⟨_, _, g₁, g₂, hg₁, hg₂, hGadj, _, hu1, hw2⟩ |
    ⟨h1C, h2NC, g, hgV, hcol_g, ⟨hu1, hw2⟩ | ⟨hu1, hw2⟩⟩ |
    ⟨h1NC, h2C, g, hgV, hcol_g, ⟨hu1, hw2⟩ | ⟨hu1, hw2⟩⟩ |
    ⟨_, _, ⟨hu1, _⟩ | ⟨hu1, _⟩⟩⟩
  · left
    have hgu : u.1.1 / 2 = g₁ := by omega
    have hgw : w.1.1 / 2 = g₂ := by omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hgu, ← hpat]; exact hx.1 g₁ hg₁
    · rw [hgw, ← hpat]; exact hx.1 g₂ hg₂
    · rw [hgu, hgw, ← hpat]; exact hx.2.1 g₁ g₂ hg₁ hg₂ hGadj
  · right
    have he' := (mem_canonicalEdges_iff T e).mp he
    have hysrc := hcross_src e.2 e.1 he'.2.2.1 h2NC h1C he'.2.2.2.symm
    obtain ⟨idx, hidx_lt, hy_eq⟩ := List.getElem_of_mem hysrc
    have hidx : idx < 2 * (2 * k * (2 * k)) := by rw [← hw.hsrc_len]; exact hidx_lt
    have hy_getD : e.1 = sources.getD idx 0 := by
      rw [← hy_eq, List.getD_eq_getElem sources 0 hidx_lt]
    have hgu : u.1.1 / 2 = g := by omega
    have htw : w.1.1 / 2 = e.2 := by omega
    refine ⟨by omega, idx, hidx, ?_, by rw [htw]; exact he'.2.2.1,
      by rw [htw]; exact h2NC, by rw [htw, ← hy_getD]; exact he'.2.2.2.symm⟩
    rw [hgu, hcol_g, hy_getD]
    exact forkSource_coreVal hw hspec hidx
  · omega
  · right
    have he' := (mem_canonicalEdges_iff T e).mp he
    have hysrc := hcross_src e.1 e.2 he'.2.1 h1NC h2C he'.2.2.2
    obtain ⟨idx, hidx_lt, hy_eq⟩ := List.getElem_of_mem hysrc
    have hidx : idx < 2 * (2 * k * (2 * k)) := by rw [← hw.hsrc_len]; exact hidx_lt
    have hy_getD : e.2 = sources.getD idx 0 := by
      rw [← hy_eq, List.getD_eq_getElem sources 0 hidx_lt]
    have hgu : u.1.1 / 2 = g := by omega
    have htw : w.1.1 / 2 = e.1 := by omega
    refine ⟨by omega, idx, hidx, ?_, by rw [htw]; exact he'.2.1,
      by rw [htw]; exact h1NC, by rw [htw, ← hy_getD]; exact he'.2.2.2⟩
    rw [hgu, hcol_g, hy_getD]
    exact forkSource_coreVal hw hspec hidx
  · omega
  · omega
  · omega

/-- If an EVEN vertex `u` in `S` has colour `≥ 2 * (2k)^2`, then EVERY neighbour of `u` in `S`
is EVEN (and its colour is adjacent to `col u` in `forkQ k a b`). -/
theorem fork_even_no_odd_nbr_of_ge {T : Graph}
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    {u w : S.verts} (hu_ev : u.1.1 % 2 = 0)
    (hge : 2 * (2 * k * (2 * k)) ≤ lookupCol x.host x.colList (u.1.1 / 2))
    (hadj : S.coe.Adj u w) :
    w.1.1 % 2 = 0 ∧
    (forkQ k a b).toSimpleGraph.Adj
      (lookupCol x.host x.colList (u.1.1 / 2))
      (lookupCol x.host x.colList (w.1.1 / 2)) := by
  rcases fork_even_adj_char hw hspec hcross_src hx hpat hu_ev hadj with
    ⟨hw_ev, _, _, hQadj⟩ | ⟨_, idx, hidx, hcol, _, _, _⟩
  · exact ⟨hw_ev, hQadj⟩
  · have := forkSourceColor_lt hidx; omega

/-- Helper: in any tree `G`, if `p : G.Walk u v` has `p.support ⊆ q.support` for a path `q`
and `p` contains a consecutive even-even edge, then `q` is NOT external. -/
theorem not_isExternalS_of_sub_path_even_edge {T : Graph}
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hS_tree : S.coe.IsTree)
    {u v : S.verts} (q : S.coe.Walk u v) (hq : q.IsPath)
    {aS bS : S.verts} (ha_ev : aS.1.1 % 2 = 0) (hb_ev : bS.1.1 % 2 = 0)
    (hab : S.coe.Adj aS bS) (ha_in : aS ∈ q.support) (hb_in : bS ∈ q.support) :
    ¬IsExternalS q := by
  intro hext
  obtain ⟨ia, hia_eq, hia_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha_in
  obtain ⟨ib, hib_eq, hib_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hb_in
  have hne_i : ia ≠ ib := fun h => S.coe.ne_of_adj hab (by rw [← hia_eq, ← hib_eq, h])
  have hstep : ∀ {i j : ℕ} (hi : i < j) (hj : j ≤ q.length),
      S.coe.Adj (q.getVert i) (q.getVert j) → j = i + 1 := by
    intro i j hij hj hadj_ij
    have h1 := hS_tree.uniquePath_eq_of_isPath
      (SimpleGraph.Walk.IsPath.cons (p := SimpleGraph.Walk.nil) (h := hadj_ij)
        SimpleGraph.Walk.IsPath.nil (by simp [S.coe.ne_of_adj hadj_ij]))
    -- Build the subwalk of `q` from `i` to `j` via `takeUntil`/`dropUntil`!
    have hqi : q.getVert i ∈ q.support := q.getVert_mem_support i
    have ht_len : (q.takeUntil (q.getVert i) hqi).length = i := by
      have hsp := SimpleGraph.Walk.take_spec q hqi
      have hlen_le : (q.takeUntil (q.getVert i) hqi).length ≤ q.length :=
        SimpleGraph.Walk.length_takeUntil_le_length q hqi
      have hgv := congrArg (fun r => r.getVert (q.takeUntil (q.getVert i) hqi).length) hsp
      rw [SimpleGraph.Walk.getVert_append] at hgv
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero] at hgv
      have hgi := SimpleGraph.Walk.getVert_eq_support_getElem q (by omega : i ≤ q.length)
      rw [SimpleGraph.Walk.getVert_eq_support_getElem q hlen_le] at hgv
      exact hq.support_nodup.getElem_inj_iff.mp (hgv.symm.trans hgi)
    have hqj_drop : q.getVert j ∈ (q.dropUntil (q.getVert i) hqi).support := by
      have hsp := SimpleGraph.Walk.take_spec q hqi
      have hgv := congrArg (fun r => r.getVert j) hsp
      rw [SimpleGraph.Walk.getVert_append] at hgv
      rw [ht_len] at hgv
      simp only [show ¬(j < i) by omega, ↓reduceIte] at hgv
      rw [← hgv]; exact SimpleGraph.Walk.getVert_mem_support _ (j - i)
    let sub := (q.dropUntil (q.getVert i) hqi).takeUntil (q.getVert j) hqj_drop
    have hsub_path : sub.IsPath := (hq.dropUntil hqi).takeUntil hqj_drop
    have hsub_eq := hS_tree.uniquePath_eq_of_isPath hsub_path
    have hlen1 : sub.length = 1 := by
      have h := congrArg SimpleGraph.Walk.length (hsub_eq.trans h1.symm)
      simpa using h
    -- Also `sub.length = j - i`!
    have hsp1 := SimpleGraph.Walk.take_spec q hqi
    have hsp2 := SimpleGraph.Walk.take_spec (q.dropUntil (q.getVert i) hqi) hqj_drop
    have htot := congrArg (fun r => r.getVert (i + sub.length)) hsp1
    rw [SimpleGraph.Walk.getVert_append, ht_len] at htot
    simp only [show ¬(i + sub.length < i) by omega, ↓reduceIte,
      show i + sub.length - i = sub.length by omega] at htot
    have htot2 := congrArg (fun r => r.getVert sub.length) hsp2
    rw [SimpleGraph.Walk.getVert_append] at htot2
    simp only [sub, lt_irrefl, ↓reduceIte, Nat.sub_self, SimpleGraph.Walk.getVert_zero] at htot2
    rw [← htot2] at htot
    have hle_sum : i + sub.length ≤ q.length := by
      have h1' := congrArg SimpleGraph.Walk.length hsp1
      have h2' := congrArg SimpleGraph.Walk.length hsp2
      rw [SimpleGraph.Walk.length_append, ht_len] at h1'
      rw [SimpleGraph.Walk.length_append] at h2'
      omega
    have hgj := SimpleGraph.Walk.getVert_eq_support_getElem q hj
    rw [SimpleGraph.Walk.getVert_eq_support_getElem q hle_sum] at htot
    have := hq.support_nodup.getElem_inj_iff.mp (hgj.symm.trans htot)
    omega
  rcases lt_or_gt_of_ne hne_i with hlt | hgt
  · have hj := hstep hlt hib_le (by rwa [hia_eq, hib_eq])
    have he := hext.2 ia (by omega)
    rw [hia_eq, ← hj, hib_eq] at he; omega
  · have hj := hstep hgt hia_le (by rw [hia_eq, hib_eq]; exact hab.symm)
    have he := hext.2 ib (by omega)
    rw [hib_eq, ← hj, hia_eq] at he; omega

/-- **Generic Degree-2 `Q`-Chain Decomposition (`fork_deg2_chain_split`)**:
Given a path `q : Fin (L + 1) → ℕ` (`L ≥ 1`) in `forkQ k a b` whose internal vertices
`q 1, ..., q (L - 1)` all lie in `[2 * (2k)^2, ∞)` and have `forkQ`-neighbourhood
`⊆ {q (i - 1), q (i + 1)}`:
- Each step `i : Fin L` has a unique even-even edge `(u i, v i)` in `S`.
- At each internal step `0 < i < L`, if `v (i - 1) = u i` then `S.coe.degree (u i) = 2`;
  if `v (i - 1) ≠ u i` then `S.coe.degree (v (i - 1)) = 1 ∧ S.coe.degree (u i) = 1`.
- There is AT MOST ONE break `i₀` (`0 < i₀ < L`) with `v (i₀ - 1) ≠ u i₀`.
- Every unbroken range `[l, r]` (`l < r ≤ L`) forms an explicit simple path
  `W : S.coe.Walk (u l) (v (r - 1))` of length `r - l` whose vertices are EVEN with colours
  `q (l + d)` and whose internal vertices have `S.coe.degree = 2`. -/
theorem fork_deg2_chain_split {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    [S.coe.LocallyFinite]
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    {L : ℕ} (hL : 1 ≤ L) (q : Fin (L + 1) → ℕ)
    (hq_mem : ∀ i, q i ∈ (forkQ k a b).vertices)
    (hq_inj : Function.Injective q)
    (hq_adj : ∀ i : Fin L, (forkQ k a b).toSimpleGraph.Adj (q i.castSucc) (q i.succ))
    (hq_ge : ∀ i : Fin (L + 1), 0 < i.1 → i.1 < L → 2 * (2 * k * (2 * k)) ≤ q i)
    (hq_nbr : ∀ (i : Fin (L + 1)) (h0 : 0 < i.1) (h1 : i.1 < L) (q' : ℕ),
      (forkQ k a b).toSimpleGraph.Adj (q i) q' →
      q' = q ⟨i.1 - 1, by omega⟩ ∨ q' = q ⟨i.1 + 1, by omega⟩) :
    ∃ (u v : Fin L → S.verts),
      (∀ i : Fin L, (u i).1.1 % 2 = 0 ∧ (v i).1.1 % 2 = 0 ∧
        lookupCol x.host x.colList ((u i).1.1 / 2) = q i.castSucc ∧
        lookupCol x.host x.colList ((v i).1.1 / 2) = q i.succ ∧
        S.coe.Adj (u i) (v i)) ∧
      (∀ (i : ℕ) (h0 : 0 < i) (h1 : i < L),
        (v ⟨i - 1, by omega⟩ = u ⟨i, h1⟩ → S.coe.degree (u ⟨i, h1⟩) = 2) ∧
        (v ⟨i - 1, by omega⟩ ≠ u ⟨i, h1⟩ →
          S.coe.degree (v ⟨i - 1, by omega⟩) = 1 ∧ S.coe.degree (u ⟨i, h1⟩) = 1)) ∧
      (∀ (i₁ i₂ : ℕ) (h10 : 0 < i₁) (h1L : i₁ < L) (h20 : 0 < i₂) (h2L : i₂ < L),
        v ⟨i₁ - 1, by omega⟩ ≠ u ⟨i₁, h1L⟩ →
        v ⟨i₂ - 1, by omega⟩ ≠ u ⟨i₂, h2L⟩ → i₁ = i₂) ∧
      (∀ (l r : ℕ) (hlr : l < r) (hrL : r ≤ L),
        (∀ j, (hj1 : l < j) → (hj2 : j < r) → v ⟨j - 1, by omega⟩ = u ⟨j, by omega⟩) →
        ∃ W : S.coe.Walk (u ⟨l, by omega⟩) (v ⟨r - 1, by omega⟩),
          W.IsPath ∧ W.length = r - l ∧
          (∀ d (hd : d ≤ r - l), (W.getVert d).1.1 % 2 = 0 ∧
            lookupCol x.host x.colList ((W.getVert d).1.1 / 2) = q ⟨l + d, by omega⟩) ∧
          (∀ d, 0 < d → d < r - l → S.coe.degree (W.getVert d) = 2)) := by
  classical
  let eOf : ∀ i : Fin L, _ := fun i =>
    fork_even_edge_exists_unique hspec hIso hRain (hq_mem i.castSucc) (hq_mem i.succ) (hq_adj i)
  let u : Fin L → S.verts := fun i => (eOf i).choose.1
  let v : Fin L → S.verts := fun i => (eOf i).choose.2
  have huv_sp : ∀ i : Fin L, (u i).1.1 % 2 = 0 ∧ (v i).1.1 % 2 = 0 ∧
      lookupCol x.host x.colList ((u i).1.1 / 2) = q i.castSucc ∧
      lookupCol x.host x.colList ((v i).1.1 / 2) = q i.succ ∧
      S.coe.Adj (u i) (v i) := fun i => (eOf i).choose_spec.1
  have huv_uniq : ∀ (i : Fin L) (aS bS : S.verts),
      aS.1.1 % 2 = 0 → bS.1.1 % 2 = 0 →
      lookupCol x.host x.colList (aS.1.1 / 2) = q i.castSucc →
      lookupCol x.host x.colList (bS.1.1 / 2) = q i.succ →
      S.coe.Adj aS bS → aS = u i ∧ bS = v i := fun i aS bS h1 h2 h3 h4 h5 => by
    have h := (eOf i).choose_spec.2 (aS, bS) ⟨h1, h2, h3, h4, h5⟩
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  -- Degree characterisation at every internal index `0 < i < L`.
  have hdeg_int : ∀ (i : ℕ) (h0 : 0 < i) (h1 : i < L),
      (v ⟨i - 1, by omega⟩ = u ⟨i, h1⟩ → S.coe.degree (u ⟨i, h1⟩) = 2) ∧
      (v ⟨i - 1, by omega⟩ ≠ u ⟨i, h1⟩ →
        S.coe.degree (v ⟨i - 1, by omega⟩) = 1 ∧ S.coe.degree (u ⟨i, h1⟩) = 1) := by
    intro i h0 h1
    have hprev := huv_sp ⟨i - 1, by omega⟩
    have hcurr := huv_sp ⟨i, h1⟩
    have hv_col : lookupCol x.host x.colList ((v ⟨i - 1, by omega⟩).1.1 / 2) =
        q ⟨i, by omega⟩ := by
      have := hprev.2.2.2.1; convert this using 2; ext; dsimp; omega
    have hu_col : lookupCol x.host x.colList ((u ⟨i, h1⟩).1.1 / 2) = q ⟨i, by omega⟩ :=
      hcurr.2.2.1
    -- Any neighbour of `w` with colour `q i` must be either `u (i - 1)` (if `w = v (i - 1)`)
    -- or `v i` (if `w = u i`)!
    have hnbr_cases : ∀ (w y : S.verts), w.1.1 % 2 = 0 →
        lookupCol x.host x.colList (w.1.1 / 2) = q ⟨i, by omega⟩ →
        S.coe.Adj w y →
        (w = v ⟨i - 1, by omega⟩ ∧ y = u ⟨i - 1, by omega⟩) ∨
        (w = u ⟨i, h1⟩ ∧ y = v ⟨i, h1⟩) := by
      intro w y hw_ev hw_col hwy
      have hno := fork_even_no_odd_nbr_of_ge hw hspec hcross_src hx hpat hw_ev
        (by rw [hw_col]; exact hq_ge ⟨i, by omega⟩ h0 h1) hwy
      rw [hw_col] at hno
      rcases hq_nbr ⟨i, by omega⟩ h0 h1 _ hno.2 with hleft | hright
      · left
        have he := huv_uniq ⟨i - 1, by omega⟩ y w hno.1 hw_ev hleft
          (by rw [hw_col]; congr 1; ext; dsimp; omega) hwy.symm
        exact ⟨he.2, he.1⟩
      · right
        have he := huv_uniq ⟨i, h1⟩ w y hw_ev hno.1 hw_col hright hwy
        exact ⟨he.1, he.2⟩
    have hne_uv : u ⟨i - 1, by omega⟩ ≠ v ⟨i, h1⟩ := fun h => by
      have hc1 := hprev.2.2.1; have hc2 := hcurr.2.2.2.1
      rw [h] at hc1
      have hq := hq_inj (hc1.symm.trans hc2)
      have := congrArg Fin.val hq; dsimp at this; omega
    constructor
    · intro heq
      have hset : S.coe.neighborFinset (u ⟨i, h1⟩) =
          {u ⟨i - 1, by omega⟩, v ⟨i, h1⟩} := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hadj
          rcases hnbr_cases _ _ hcurr.1 hu_col hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · rw [← heq]; exact hprev.2.2.2.2.symm
          · exact hcurr.2.2.2.2
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_pair hne_uv]
    · intro hne
      have hset_v : S.coe.neighborFinset (v ⟨i - 1, by omega⟩) = {u ⟨i - 1, by omega⟩} := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hadj
          rcases hnbr_cases _ _ hprev.2.1 hv_col hadj with ⟨_, rfl⟩ | ⟨hbad, _⟩
          · rfl
          · exact absurd hbad hne
        · rintro rfl; exact hprev.2.2.2.2.symm
      have hset_u : S.coe.neighborFinset (u ⟨i, h1⟩) = {v ⟨i, h1⟩} := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hadj
          rcases hnbr_cases _ _ hcurr.1 hu_col hadj with ⟨hbad, _⟩ | ⟨_, rfl⟩
          · exact absurd hbad.symm hne
          · rfl
        · rintro rfl; exact hcurr.2.2.2.2
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset_v, Finset.card_singleton,
        ← SimpleGraph.card_neighborFinset_eq_degree, hset_u, Finset.card_singleton]
      exact ⟨rfl, rfl⟩
  -- Build a simple path on any unbroken segment `[l, r]`.
  have hseg : ∀ (l r : ℕ) (hlr : l < r) (hrL : r ≤ L),
      (∀ j, (hj1 : l < j) → (hj2 : j < r) → v ⟨j - 1, by omega⟩ = u ⟨j, by omega⟩) →
      ∃ W : S.coe.Walk (u ⟨l, by omega⟩) (v ⟨r - 1, by omega⟩),
        W.IsPath ∧ W.length = r - l ∧
        (∀ d (hd : d ≤ r - l), (W.getVert d).1.1 % 2 = 0 ∧
          lookupCol x.host x.colList ((W.getVert d).1.1 / 2) = q ⟨l + d, by omega⟩) ∧
        (∀ d, 0 < d → d < r - l → S.coe.degree (W.getVert d) = 2) := by
    intro l r hlr hrL hunb
    have hgv_concat : ∀ {a b c : S.verts} (P : S.coe.Walk a b) (hbc : S.coe.Adj b c)
        (d : ℕ), d ≤ P.length → (P.concat hbc).getVert d = P.getVert d := by
      intro a b c P hbc d hd
      rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
      split_ifs with hlt
      · rfl
      · have hde : d = P.length := by omega
        subst hde
        rw [Nat.sub_self, SimpleGraph.Walk.getVert_zero, P.getVert_length]
    -- Induction on `len = r - l ≥ 1`!
    suffices hrec : ∀ (len : ℕ) (hlen : 1 ≤ len) (hl : l + len ≤ L),
        (∀ j, (hj1 : l < j) → (hj2 : j < l + len) → v ⟨j - 1, by omega⟩ = u ⟨j, by omega⟩) →
        ∃ W : S.coe.Walk (u ⟨l, by omega⟩) (v ⟨l + len - 1, by omega⟩),
          W.length = len ∧
          (∀ d (hd : d ≤ len), (W.getVert d).1.1 % 2 = 0 ∧
            lookupCol x.host x.colList ((W.getVert d).1.1 / 2) = q ⟨l + d, by omega⟩) ∧
          (∀ d, 0 < d → d < len → S.coe.degree (W.getVert d) = 2) by
      obtain ⟨W, hWlen, hWcol, hWdeg⟩ :=
        hrec (r - l) (by omega) (by omega) (fun j h1 h2 => hunb j h1 (by omega))
      have heq_r : l + (r - l) - 1 = r - 1 := by omega
      let W' : S.coe.Walk (u ⟨l, by omega⟩) (v ⟨r - 1, by omega⟩) :=
        W.copy rfl (by congr 1; ext; exact heq_r)
      have hW'_len : W'.length = r - l := by simpa [W'] using hWlen
      have hW'_col : ∀ d (hd : d ≤ r - l), (W'.getVert d).1.1 % 2 = 0 ∧
          lookupCol x.host x.colList ((W'.getVert d).1.1 / 2) = q ⟨l + d, by omega⟩ := by
        intro d hd; simp only [W', SimpleGraph.Walk.getVert_copy]; exact hWcol d hd
      have hW'_deg : ∀ d, 0 < d → d < r - l → S.coe.degree (W'.getVert d) = 2 := by
        intro d h1 h2
        rw [congrArg (fun z => S.coe.degree z) (SimpleGraph.Walk.getVert_copy W d rfl _)]
        exact hWdeg d h1 h2
      have hW'_path : W'.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_getElem]
        intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
        rw [SimpleGraph.Walk.length_support, hW'_len] at hi₁ hi₂
        have h1 := SimpleGraph.Walk.getVert_eq_support_getElem W' (by omega : i₁ ≤ W'.length)
        have h2 := SimpleGraph.Walk.getVert_eq_support_getElem W' (by omega : i₂ ≤ W'.length)
        have hgv : W'.getVert i₁ = W'.getVert i₂ := by rw [h1, h2]; exact heq
        have hc1 := (hW'_col i₁ (by omega)).2
        have hc2 := (hW'_col i₂ (by omega)).2
        rw [hgv] at hc1
        have hq := hq_inj (hc1.symm.trans hc2)
        have := congrArg Fin.val hq; ext; dsimp at this ⊢; omega
      exact ⟨W', hW'_path, hW'_len, hW'_col, hW'_deg⟩
    intro len
    induction len with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hl hunb'
      by_cases hm0 : m = 0
      · subst hm0
        let W : S.coe.Walk (u ⟨l, by omega⟩) (v ⟨l + 1 - 1, by omega⟩) :=
          SimpleGraph.Walk.cons (by
            have h := (huv_sp ⟨l, by omega⟩).2.2.2.2
            convert h using 2) SimpleGraph.Walk.nil
        refine ⟨W, rfl, fun d hd => ?_, fun d h1 h2 => by omega⟩
        by_cases hd0 : d = 0
        · subst hd0; rw [W.getVert_zero]
          exact ⟨(huv_sp ⟨l, by omega⟩).1, (huv_sp ⟨l, by omega⟩).2.2.1⟩
        · have hd1 : d = 1 := by omega
          subst hd1; simp only [W, SimpleGraph.Walk.getVert_cons_succ,
            SimpleGraph.Walk.getVert_zero]
          refine ⟨(huv_sp ⟨l + 1 - 1, by omega⟩).2.1, ?_⟩
          have hc := (huv_sp ⟨l + 1 - 1, by omega⟩).2.2.2.1
          convert hc using 2; ext; dsimp
      · obtain ⟨W₀, hW₀len, hW₀col, hW₀deg⟩ :=
          ih (by omega) (by omega) (fun j h1 h2 => hunb' j h1 (by omega))
        have hglue : v ⟨l + m - 1, by omega⟩ = u ⟨l + m, by omega⟩ :=
          hunb' (l + m) (by omega) (by omega)
        have hlast_adj : S.coe.Adj (v ⟨l + m - 1, by omega⟩) (v ⟨l + (m + 1) - 1, by omega⟩) := by
          rw [hglue]
          have h := (huv_sp ⟨l + m, by omega⟩).2.2.2.2
          convert h using 2
        let W := W₀.concat hlast_adj
        refine ⟨W, by rw [SimpleGraph.Walk.length_concat, hW₀len], fun d hd => ?_,
          fun d h1 h2 => ?_⟩
        · by_cases hdm : d ≤ m
          · rw [hgv_concat W₀ hlast_adj d (by omega)]
            exact hW₀col d hdm
          · have hde : d = m + 1 := by omega
            subst hde
            have hgl : W.getVert (m + 1) = v ⟨l + (m + 1) - 1, by omega⟩ :=
              (congrArg W.getVert (by rw [SimpleGraph.Walk.length_concat, hW₀len])).trans
                W.getVert_length
            rw [hgl]
            refine ⟨(huv_sp ⟨l + (m + 1) - 1, by omega⟩).2.1, ?_⟩
            have hc := (huv_sp ⟨l + (m + 1) - 1, by omega⟩).2.2.2.1
            convert hc using 2; ext; dsimp; omega
        · by_cases hdm : d < m
          · rw [congrArg (fun z => S.coe.degree z)
              (hgv_concat W₀ hlast_adj d (by omega))]
            exact hW₀deg d h1 hdm
          · have hde : d = m := by omega
            subst d
            have hgv_m : W.getVert m = u ⟨l + m, by omega⟩ :=
              (hgv_concat W₀ hlast_adj m (by omega)).trans
                ((congrArg W₀.getVert hW₀len.symm).trans (W₀.getVert_length.trans hglue))
            rw [congrArg (fun z => S.coe.degree z) hgv_m]
            exact (hdeg_int (l + m) (by omega) (by omega)).1 hglue
  -- Prove at most one break using `tree_path_not_both_leaves`!
  have hS_tree : S.coe.IsTree := by
    obtain ⟨e⟩ := hIso
    exact iso_isTree e hT
  have hS_src : ∃ z : S.verts, 3 ≤ S.coe.degree z := by
    obtain ⟨e⟩ := hIso
    have hN4 : 4 ≤ 2 * k * (2 * k) := by have := hw.hk; nlinarith
    have hs0 : sources.getD 0 0 ∈ T.vertices := by
      rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
      exact hw.hsrc_mem _ (List.getElem_mem _)
    have hdeg3 : 3 ≤ T.induced.degree ⟨sources.getD 0 0, hs0⟩ := by
      have hf := hw.hsrc_fork (sources.getD 0 0) (by
        rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
        exact List.getElem_mem _)
      have h1 := hf.2.2.1
      simp only [IsSource_def] at h1
      exact h1
    refine ⟨e.symm ⟨sources.getD 0 0, hs0⟩, ?_⟩
    have := e.degree_eq (e.symm ⟨sources.getD 0 0, hs0⟩)
    rw [e.apply_symm_apply] at this; omega
  have hone_break : ∀ (i₁ i₂ : ℕ) (h10 : 0 < i₁) (h1L : i₁ < L) (h20 : 0 < i₂) (h2L : i₂ < L),
      v ⟨i₁ - 1, by omega⟩ ≠ u ⟨i₁, h1L⟩ →
      v ⟨i₂ - 1, by omega⟩ ≠ u ⟨i₂, h2L⟩ → i₁ = i₂ := by
    -- First show no two CONSECUTIVE breaks exist, then minimal second break gives a contradiction!
    have hlt_absurd : ∀ (i₁ i₂ : ℕ) (h10 : 0 < i₁) (h12 : i₁ < i₂) (h2L : i₂ < L),
        v ⟨i₁ - 1, by omega⟩ ≠ u ⟨i₁, by omega⟩ →
        v ⟨i₂ - 1, by omega⟩ ≠ u ⟨i₂, h2L⟩ → False := by
      intro i₁ i₂ h10 h12 h2L hb1 hb2
      -- Pick the smallest break `i₂' > i₁` with `i₂' < L`!
      have hex : ∃ j, ∃ (_ : i₁ < j) (_ : j < L),
          v ⟨j - 1, by omega⟩ ≠ u ⟨j, by omega⟩ :=
        ⟨i₂, h12, h2L, hb2⟩
      let i₂' := Nat.find hex
      obtain ⟨hi₂'_1, hi₂'_2, hi₂'_ne⟩ := Nat.find_spec hex
      have hmin : ∀ j, (hj1 : i₁ < j) → (hj2 : j < i₂') →
          v ⟨j - 1, by omega⟩ = u ⟨j, by omega⟩ := by
        intro j hj1 hj2
        by_contra hne
        exact Nat.find_min hex hj2 ⟨hj1, by omega, hne⟩
      obtain ⟨W, hWp, hWl, _, hWd⟩ := hseg i₁ i₂' hi₂'_1 (by omega) hmin
      have hd_u : S.coe.degree (u ⟨i₁, by omega⟩) = 1 :=
        ((hdeg_int i₁ h10 (by omega)).2 hb1).2
      have hd_v : S.coe.degree (v ⟨i₂' - 1, by omega⟩) = 1 :=
        ((hdeg_int i₂' (by omega) hi₂'_2).2 hi₂'_ne).1
      exact tree_path_not_both_leaves hS_tree.1 hS_src W hWp (by omega)
        (fun d h1 h2 => hWd d h1 (by omega)) hd_u hd_v
    intro i₁ i₂ h10 h1L h20 h2L hb1 hb2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd (hlt_absurd i₁ i₂ h10 hlt h2L hb1 hb2) id
    · rfl
    · exact absurd (hlt_absurd i₂ i₁ h20 hgt h1L hb2 hb1) id
  exact ⟨u, v, huv_sp, hdeg_int, hone_break, hseg⟩

/-- **Symmetric Length-`2m` Path Split (`fork_sym_path_split`)**:
Given a degree-`2` `Q`-chain `q : Fin (2 * m + 1) → ℕ` (`m ≥ 1`), if NO non-external `2`-path
of length `> m` in `S` contains any edge `(u i, v i)` of the chain, then the chain breaks
EXACTLY at midpoint `m`, producing two disjoint even-vertex length-`m` rays `R_L` and `R_R`
with `3 ≤ deg (u 0)`, `3 ≤ deg (v (2*m - 1))`, `deg (v (m - 1)) = 1`, `deg (u m) = 1`, and
`v (m - 1) ≠ u m`. -/
theorem fork_sym_path_split {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    [S.coe.LocallyFinite]
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    {m : ℕ} (hm : 1 ≤ m) (q : Fin (2 * m + 1) → ℕ)
    (hq_mem : ∀ i, q i ∈ (forkQ k a b).vertices)
    (hq_inj : Function.Injective q)
    (hq_adj : ∀ i : Fin (2 * m), (forkQ k a b).toSimpleGraph.Adj (q i.castSucc) (q i.succ))
    (hq_ge : ∀ i : Fin (2 * m + 1), 0 < i.1 → i.1 < 2 * m → 2 * (2 * k * (2 * k)) ≤ q i)
    (hq_nbr : ∀ (i : Fin (2 * m + 1)) (h0 : 0 < i.1) (h1 : i.1 < 2 * m) (q' : ℕ),
      (forkQ k a b).toSimpleGraph.Adj (q i) q' →
      q' = q ⟨i.1 - 1, by omega⟩ ∨ q' = q ⟨i.1 + 1, by omega⟩)
    (hno_long : ∀ (u' v' : S.verts) (Q : S.coe.Walk u' v'),
      IsTwoPath S.coe Q.length Q → m < Q.length →
      (∃ z ∈ Q.support, z.1.1 % 2 = 0 ∧
        ∃ i : Fin (2 * m + 1), 0 < i.1 ∧ i.1 < 2 * m ∧
          lookupCol x.host x.colList (z.1.1 / 2) = q i) →
      IsExternalS Q) :
    ∃ (u v : Fin (2 * m) → S.verts),
      (∀ i : Fin (2 * m), (u i).1.1 % 2 = 0 ∧ (v i).1.1 % 2 = 0 ∧
        lookupCol x.host x.colList ((u i).1.1 / 2) = q i.castSucc ∧
        lookupCol x.host x.colList ((v i).1.1 / 2) = q i.succ ∧
        S.coe.Adj (u i) (v i)) ∧
      (v ⟨m - 1, by omega⟩ ≠ u ⟨m, by omega⟩) ∧
      (∀ (j : ℕ) (h0 : 0 < j) (h1 : j < 2 * m), j ≠ m →
        v ⟨j - 1, by omega⟩ = u ⟨j, h1⟩) ∧
      (3 ≤ S.coe.degree (u ⟨0, by omega⟩)) ∧
      (3 ≤ S.coe.degree (v ⟨2 * m - 1, by omega⟩)) ∧
      (S.coe.degree (v ⟨m - 1, by omega⟩) = 1) ∧
      (S.coe.degree (u ⟨m, by omega⟩) = 1) ∧
      (∃ RL : S.coe.Walk (u ⟨0, by omega⟩) (v ⟨m - 1, by omega⟩),
        IsRay S.coe m RL ∧
        ∀ d (hd : d ≤ m), (RL.getVert d).1.1 % 2 = 0 ∧
          lookupCol x.host x.colList ((RL.getVert d).1.1 / 2) = q ⟨d, by omega⟩) ∧
      (∃ RR : S.coe.Walk (v ⟨2 * m - 1, by omega⟩) (u ⟨m, by omega⟩),
        IsRay S.coe m RR ∧
        ∀ d (hd : d ≤ m), (RR.getVert d).1.1 % 2 = 0 ∧
          lookupCol x.host x.colList ((RR.getVert d).1.1 / 2) = q ⟨2 * m - d, by omega⟩) := by
  classical
  obtain ⟨u, v, huv_sp, hdeg_int, hone_break, hseg⟩ :=
    fork_deg2_chain_split hT hw hspec hcross_src hx hpat hIso hRain (by omega)
      q hq_mem hq_inj hq_adj hq_ge hq_nbr
  have hS_tree : S.coe.IsTree := by
    obtain ⟨e⟩ := hIso
    exact iso_isTree e hT
  have hS_src : ∃ z : S.verts, 3 ≤ S.coe.degree z := by
    obtain ⟨e⟩ := hIso
    have hN4 : 4 ≤ 2 * k * (2 * k) := by have := hw.hk; nlinarith
    have hs0 : sources.getD 0 0 ∈ T.vertices := by
      rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
      exact hw.hsrc_mem _ (List.getElem_mem _)
    have hdeg3 : 3 ≤ T.induced.degree ⟨sources.getD 0 0, hs0⟩ := by
      have hf := hw.hsrc_fork (sources.getD 0 0) (by
        rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
        exact List.getElem_mem _)
      have h1 := hf.2.2.1
      simp only [IsSource_def] at h1
      exact h1
    refine ⟨e.symm ⟨sources.getD 0 0, hs0⟩, ?_⟩
    have := e.degree_eq (e.symm ⟨sources.getD 0 0, hs0⟩)
    rw [e.apply_symm_apply] at this; omega
  -- Helper: any unbroken segment `[l, r]` of length `> m` (or length `= m` with a deg-2 endpoint
  -- and at least one internal vertex of `q`) contradicts `hno_long`!
  have hcontra_seg : ∀ (l r : ℕ) (hlr : l < r) (hrL : r ≤ 2 * m),
      (∀ j, (hj1 : l < j) → (hj2 : j < r) → v ⟨j - 1, by omega⟩ = u ⟨j, by omega⟩) →
      (m < r - l ∨ (r - l = m ∧
        (S.coe.degree (u ⟨l, by omega⟩) = 2 ∨ S.coe.degree (v ⟨r - 1, by omega⟩) = 2))) →
      False := by
    intro l r hlr hrL hunb hbig
    obtain ⟨W, hWp, hWl, hWcol, hWd⟩ := hseg l r hlr hrL hunb
    obtain ⟨u', v', Q, hQ2, hlen_le, hsub, _, _, hstrict, _⟩ :=
      tree_extend_twoPath hS_tree hS_src W hWp (by omega) (fun d h1 h2 => hWd d h1 (by omega))
    have hQgt : m < Q.length := by
      rcases hbig with h1 | ⟨h1, h2⟩
      · omega
      · have := hstrict h2; omega
    -- `W` has an internal vertex of `q` (either `d = 1` if `l + 1 < 2 * m`, or `d = 0` if `0 < l`)!
    have hint_mem : ∃ z ∈ Q.support, z.1.1 % 2 = 0 ∧
        ∃ i : Fin (2 * m + 1), 0 < i.1 ∧ i.1 < 2 * m ∧
          lookupCol x.host x.colList (z.1.1 / 2) = q i := by
      by_cases hl0 : 0 < l
      · exact ⟨W.getVert 0, hsub (W.getVert_mem_support 0), (hWcol 0 (by omega)).1,
          ⟨l, by omega⟩, hl0, by dsimp; omega, by simpa using (hWcol 0 (by omega)).2⟩
      · have hlr2 : l + 1 < 2 * m := by
          rcases hbig with h1 | ⟨h1, _⟩ <;> omega
        exact ⟨W.getVert 1, hsub (W.getVert_mem_support 1), (hWcol 1 (by omega)).1,
          ⟨l + 1, by omega⟩, by dsimp; omega, hlr2, (hWcol 1 (by omega)).2⟩
    have hext := hno_long u' v' Q hQ2 hQgt hint_mem
    have h01_adj : S.coe.Adj (W.getVert 0) (W.getVert 1) := W.adj_getVert_succ (by omega)
    exact not_isExternalS_of_sub_path_even_edge hS_tree Q hQ2.1
      (hWcol 0 (by omega)).1 (hWcol 1 (by omega)).1 h01_adj
      (hsub (W.getVert_mem_support 0)) (hsub (W.getVert_mem_support 1)) hext
  -- Step 1: Must break at `m`!
  have hbrk_m : v ⟨m - 1, by omega⟩ ≠ u ⟨m, by omega⟩ := by
    intro hno_m
    by_cases hex : ∃ (j : ℕ) (hj0 : 0 < j) (hjL : j < 2 * m),
        v ⟨j - 1, by omega⟩ ≠ u ⟨j, hjL⟩
    · obtain ⟨j₀, hj0, hjL, hbj⟩ := hex
      have hne_m : j₀ ≠ m := fun h => hbj (by subst h; exact hno_m)
      have hunb_other : ∀ j, (h1 : 0 < j) → (h2 : j < 2 * m) → j ≠ j₀ →
          v ⟨j - 1, by omega⟩ = u ⟨j, h2⟩ := by
        intro j h1 h2 hne
        by_contra hbad
        exact hne (hone_break j j₀ h1 h2 hj0 hjL hbad hbj)
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · exact hcontra_seg j₀ (2 * m) (by omega) le_rfl
          (fun j h1 h2 => hunb_other j (by omega) h2 (by omega)) (Or.inl (by omega))
      · exact hcontra_seg 0 j₀ hj0 (by omega)
          (fun j h1 h2 => hunb_other j h1 (by omega) (by omega)) (Or.inl (by omega))
    · push Not at hex
      exact hcontra_seg 0 (2 * m) (by omega) le_rfl
        (fun j h1 h2 => hex j h1 h2) (Or.inl (by omega))
  -- Step 2: Every `j ≠ m` is unbroken!
  have hunb_ne_m : ∀ (j : ℕ) (h0 : 0 < j) (h1 : j < 2 * m), j ≠ m →
      v ⟨j - 1, by omega⟩ = u ⟨j, h1⟩ := by
    intro j h0 h1 hne
    by_contra hbad
    exact hne (hone_break j m h0 h1 (by omega) (by omega) hbad hbrk_m)
  -- Step 3: Build left half `RL` and right half `RR`, and prove endpoint degrees!
  obtain ⟨RL, hRLp, hRLl, hRLcol, hRLd⟩ :=
    hseg 0 m (by omega) (by omega) (fun j h1 h2 => hunb_ne_m j h1 (by omega) (by omega))
  obtain ⟨RR0, hRR0p, hRR0l, hRR0col, hRR0d⟩ :=
    hseg m (2 * m) (by omega) le_rfl (fun j h1 h2 => hunb_ne_m j (by omega) h2 (by omega))
  have hdeg_vm1 : S.coe.degree (v ⟨m - 1, by omega⟩) = 1 :=
    ((hdeg_int m (by omega) (by omega)).2 hbrk_m).1
  have hdeg_um : S.coe.degree (u ⟨m, by omega⟩) = 1 :=
    ((hdeg_int m (by omega) (by omega)).2 hbrk_m).2
  have hdeg_u0 : 3 ≤ S.coe.degree (u ⟨0, by omega⟩) := by
    have hpos : 1 ≤ S.coe.degree (u ⟨0, by omega⟩) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr
        ⟨v ⟨0, by omega⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr (huv_sp ⟨0, by omega⟩).2.2.2.2⟩
    by_contra hlt3
    by_cases h1 : S.coe.degree (u ⟨0, by omega⟩) = 1
    · exact tree_path_not_both_leaves hS_tree.1 hS_src RL hRLp (by omega)
        (fun d hd1 hd2 => hRLd d hd1 (by omega)) h1 hdeg_vm1
    · exact hcontra_seg 0 m (by omega) (by omega)
        (fun j h1' h2' => hunb_ne_m j h1' (by omega) (by omega))
        (Or.inr ⟨by omega, Or.inl (by omega)⟩)
  have hdeg_v2m : 3 ≤ S.coe.degree (v ⟨2 * m - 1, by omega⟩) := by
    have hpos : 1 ≤ S.coe.degree (v ⟨2 * m - 1, by omega⟩) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u ⟨2 * m - 1, by omega⟩,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (huv_sp ⟨2 * m - 1, by omega⟩).2.2.2.2.symm⟩
    by_contra hlt3
    by_cases h1 : S.coe.degree (v ⟨2 * m - 1, by omega⟩) = 1
    · exact tree_path_not_both_leaves hS_tree.1 hS_src RR0 hRR0p (by omega)
        (fun d hd1 hd2 => hRR0d d hd1 (by omega)) hdeg_um h1
    · exact hcontra_seg m (2 * m) (by omega) le_rfl
        (fun j h1' h2' => hunb_ne_m j (by omega) h2' (by omega))
        (Or.inr ⟨by omega, Or.inr (by omega)⟩)
  have hRL_ray : IsRay S.coe m RL := by
    refine ⟨⟨hRLp, by omega, by omega, by omega, by omega,
      fun d hd1 hd2 => hRLd d hd1 (by omega)⟩, hdeg_u0, hdeg_vm1⟩
  have hRR_ray : IsRay S.coe m RR0.reverse := by
    have hrev_len : RR0.reverse.length = m := by rw [SimpleGraph.Walk.length_reverse]; omega
    refine ⟨⟨hRR0p.reverse, hrev_len, hm, by omega, by omega, fun d hd1 hd2 => ?_⟩,
      hdeg_v2m, hdeg_um⟩
    rw [congrArg (fun z => S.coe.degree z) (SimpleGraph.Walk.getVert_reverse RR0 d)]
    exact hRR0d (RR0.length - d) (by omega) (by omega)
  refine ⟨u, v, huv_sp, hbrk_m, hunb_ne_m, hdeg_u0, hdeg_v2m, hdeg_vm1, hdeg_um,
    ⟨RL, hRL_ray, fun d hd => by simpa using hRLcol d (by omega)⟩,
    ⟨RR0.reverse, hRR_ray, fun d hd => ?_⟩⟩
  rw [SimpleGraph.Walk.getVert_reverse RR0 d]
  have hc := hRR0col (RR0.length - d) (by omega)
  refine ⟨hc.1, ?_⟩
  rw [hc.2]; congr 1; ext; dsimp; omega

end ForkChainSplit

end Papers.arxiv_2301_01696
