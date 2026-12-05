/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Carme Alvarez, Arnau Messegué,
   "The Diameter of Sum Basic Equilibria Games", arXiv:2304.12795,
   https://arxiv.org/abs/2304.12795v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2304_12795.Defs
public import PaperLib.Combinatorics.SimpleGraph.TwoEdgeComponent.Basic
public import PaperLib.Combinatorics.SimpleGraph.TwoEdgeComponent.Branch
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part 1): Local Swap Calculus in Bipartite Equilibria

Formalizes the local swap averaging definitions and Lemma  from Section 2 of
Aida Abiad, Carme Alvarez, and Arnau Messegué, *The Diameter of Sum Basic Equilibria Games*
(`arXiv:2304.12795`):

- Distance-layer neighbor finsets `neighborFinsetIn`, `deltaMinusFinset`, `deltaPlusFinset`, and
  the averaged swap distance quantities `deltaAt`, `deltaAtSum`, `bipartiteSwapCost`,
  `bipartiteSwapTotal`.
- Explicit evaluation of `deltaAt`: `deltaAt_eq`.

## Source correspondence

Corresponds to `main.tex`, Section 2:
Lemma .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12795

open SimpleGraph PaperLib.SimpleGraph Set

section LayerFinsets

variable {V : Type*}

/-- The finset of neighbors of `u` inside a vertex subset `H`. -/
noncomputable def neighborFinsetIn (G : SimpleGraph V) [Fintype V] (H : Set V) (u : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ v ∈ H ∧ G.Adj u v

/-- Membership characterization for `neighborFinsetIn`. -/
@[simp, grind =]
theorem mem_neighborFinsetIn {G : SimpleGraph V} [Fintype V] {H : Set V} {u v : V} :
    v ∈ neighborFinsetIn G H u ↔ v ∈ H ∧ G.Adj u v := by
  classical
  simp only [neighborFinsetIn, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Definitional expansion of `neighborFinsetIn`. -/
theorem neighborFinsetIn_def (G : SimpleGraph V) [Fintype V] (H : Set V) (u : V)
    [DecidablePred fun v ↦ v ∈ H ∧ G.Adj u v] :
    neighborFinsetIn G H u = Finset.univ.filter fun v ↦ v ∈ H ∧ G.Adj u v := by
  ext v
  simp

/-- The finset `δ⁻_w(u)` of neighbors `v ∈ Γ_{1,H}(u)` with `G.dist w v + 1 = G.dist w u`. -/
noncomputable def deltaMinusFinset (G : SimpleGraph V) [Fintype V] (H : Set V) (w u : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ v ∈ H ∧ G.Adj u v ∧ G.dist w v + 1 = G.dist w u

/-- Membership characterization for `deltaMinusFinset`. -/
@[simp, grind =]
theorem mem_deltaMinusFinset {G : SimpleGraph V} [Fintype V] {H : Set V} {w u v : V} :
    v ∈ deltaMinusFinset G H w u ↔ v ∈ H ∧ G.Adj u v ∧ G.dist w v + 1 = G.dist w u := by
  classical
  simp only [deltaMinusFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Definitional expansion of `deltaMinusFinset`. -/
theorem deltaMinusFinset_def (G : SimpleGraph V) [Fintype V] (H : Set V) (w u : V)
    [DecidablePred fun v ↦ v ∈ H ∧ G.Adj u v ∧ G.dist w v + 1 = G.dist w u] :
    deltaMinusFinset G H w u =
      Finset.univ.filter fun v ↦ v ∈ H ∧ G.Adj u v ∧ G.dist w v + 1 = G.dist w u := by
  ext v
  simp

/-- The finset `δ⁺_w(u)` of neighbors `v ∈ Γ_{1,H}(u)` with `G.dist w v = G.dist w u + 1`. -/
noncomputable def deltaPlusFinset (G : SimpleGraph V) [Fintype V] (H : Set V) (w u : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ v ∈ H ∧ G.Adj u v ∧ G.dist w v = G.dist w u + 1

/-- Membership characterization for `deltaPlusFinset`. -/
@[simp, grind =]
theorem mem_deltaPlusFinset {G : SimpleGraph V} [Fintype V] {H : Set V} {w u v : V} :
    v ∈ deltaPlusFinset G H w u ↔ v ∈ H ∧ G.Adj u v ∧ G.dist w v = G.dist w u + 1 := by
  classical
  simp only [deltaPlusFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Definitional expansion of `deltaPlusFinset`. -/
theorem deltaPlusFinset_def (G : SimpleGraph V) [Fintype V] (H : Set V) (w u : V)
    [DecidablePred fun v ↦ v ∈ H ∧ G.Adj u v ∧ G.dist w v = G.dist w u + 1] :
    deltaPlusFinset G H w u =
      Finset.univ.filter fun v ↦ v ∈ H ∧ G.Adj u v ∧ G.dist w v = G.dist w u + 1 := by
  ext v
  simp

/-- `δ⁻_w(u)` and `δ⁺_w(u)` are disjoint. -/
theorem disjoint_deltaMinusFinset_deltaPlusFinset (G : SimpleGraph V) [Fintype V]
    (H : Set V) (w u : V) :
    Disjoint (deltaMinusFinset G H w u) (deltaPlusFinset G H w u) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_deltaMinusFinset] at hv₁
  rw [mem_deltaPlusFinset] at hv₂
  omega

/-- In a connected bipartite graph, `δ⁻_w(u) ∪ δ⁺_w(u) = Γ_{1,H}(u)`. -/
theorem deltaMinusFinset_union_deltaPlusFinset_eq {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    (hbip : G.IsBipartite) (hG : G.Connected) (H : Set V) (w u : V) :
    deltaMinusFinset G H w u ∪ deltaPlusFinset G H w u = neighborFinsetIn G H u := by
  ext v
  simp only [Finset.mem_union, mem_deltaMinusFinset, mem_deltaPlusFinset, mem_neighborFinsetIn]
  constructor
  · rintro (⟨hv, hadj, _⟩ | ⟨hv, hadj, _⟩) <;> exact ⟨hv, hadj⟩
  · rintro ⟨hv, hadj⟩
    rcases IsBipartite.dist_adj_eq_add_one_or_add_one_eq hbip hG w hadj with hplus | hminus
    · exact Or.inr ⟨hv, hadj, hplus⟩
    · exact Or.inl ⟨hv, hadj, hminus.symm⟩

/-- In a connected bipartite graph, `|δ⁻_w(u)| + |δ⁺_w(u)| = |Γ_{1,H}(u)|`. -/
theorem card_deltaMinusFinset_add_card_deltaPlusFinset {G : SimpleGraph V} [Fintype V]
    (hbip : G.IsBipartite) (hG : G.Connected) (H : Set V) (w u : V) :
    (deltaMinusFinset G H w u).card + (deltaPlusFinset G H w u).card =
      (neighborFinsetIn G H u).card := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_deltaMinusFinset_deltaPlusFinset G H w u),
    deltaMinusFinset_union_deltaPlusFinset_eq hbip hG]

/-- Reciprocity of `δ⁻` and `δ⁺` for vertices `u, v ∈ H`. -/
theorem mem_deltaMinusFinset_iff_mem_deltaPlusFinset {G : SimpleGraph V} [Fintype V]
    {H : Set V} {u v : V} (hu : u ∈ H) (hv : v ∈ H) (w : V) :
    v ∈ deltaMinusFinset G H w u ↔ u ∈ deltaPlusFinset G H w v := by
  simp only [mem_deltaMinusFinset, mem_deltaPlusFinset, adj_comm]
  constructor
  · rintro ⟨_, hadj, hdist⟩
    exact ⟨hu, hadj, hdist.symm⟩
  · rintro ⟨_, hadj, hdist⟩
    exact ⟨hv, hadj, hdist.symm⟩

/-- In a nontrivial `2`-edge-connected component `H`, every vertex `u ∈ H` has
`2 ≤ |Γ_{1,H}(u)|`. -/
theorem two_le_card_neighborFinsetIn {G : SimpleGraph V} [Fintype V] {H : Set V}
    (hH : IsTwoEdgeComp G H) (hnt : H.Nontrivial) {u : V} (hu : u ∈ H) :
    2 ≤ (neighborFinsetIn G H u).card := by
  classical
  have hdeg := hH.two_le_degree_induce_of_nontrivial hnt ⟨u, hu⟩
  have hcard : (neighborFinsetIn G H u).card = (G.induce H).degree ⟨u, hu⟩ := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v hv ↦ ⟨v, (mem_neighborFinsetIn.mp hv).1⟩) ?_ ?_ ?_
    · intro v hv
      rw [mem_neighborFinset, induce_adj]
      exact (mem_neighborFinsetIn.mp hv).2
    · intro a _ b _ hab
      exact congrArg Subtype.val hab
    · rintro ⟨v, hvH⟩ hv
      rw [mem_neighborFinset, induce_adj] at hv
      exact ⟨v, mem_neighborFinsetIn.mpr ⟨hvH, hv⟩, rfl⟩
  omega

/-- Averaged distance change at `w` when `u` swaps `s(u, v)` for `s(u, v')` over
`v' ∈ Γ_{1,H}(v) \ {u}`. -/
noncomputable def deltaAt (G : SimpleGraph V) [Fintype V] (H : Set V) (w u v : V) : ℚ := by
  classical
  exact (∑ v' ∈ (neighborFinsetIn G H v).erase u,
      (((swapEdge G u v v').dist u w : ℤ) - (G.dist u w : ℤ) : ℚ)) /
    (((neighborFinsetIn G H v).card : ℚ) - 1)

/-- Definitional expansion of `deltaAt`. -/
theorem deltaAt_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] (H : Set V) (w u v : V) :
    deltaAt G H w u v =
      (∑ v' ∈ (neighborFinsetIn G H v).erase u,
          (((swapEdge G u v v').dist u w : ℤ) - (G.dist u w : ℤ) : ℚ)) /
        (((neighborFinsetIn G H v).card : ℚ) - 1) := by
  dsimp only [deltaAt]; congr 2; ext x; simp

/-- Total `w`-slice swap cost sum `Δ_w = ∑ u ∈ H, ∑ v ∈ Γ_{1,H}(u), Δ_w(u, v)`. -/
noncomputable def deltaAtSum (G : SimpleGraph V) [Fintype V] (H : Set V) (w : V) : ℚ := by
  classical
  exact ∑ u ∈ Finset.univ.filter (· ∈ H), ∑ v ∈ neighborFinsetIn G H u, deltaAt G H w u v

/-- Definitional expansion of `deltaAtSum`. -/
theorem deltaAtSum_def (G : SimpleGraph V) [Fintype V] (H : Set V) (w : V)
    [DecidablePred (· ∈ H)] :
    deltaAtSum G H w =
      ∑ u ∈ Finset.univ.filter (· ∈ H), ∑ v ∈ neighborFinsetIn G H u, deltaAt G H w u v := by
  dsimp only [deltaAtSum]; congr 1; ext x; simp

/-- Averaged total cost difference `S(u, v)` for edge `(u, v)` in `H`. -/
noncomputable def bipartiteSwapCost (G : SimpleGraph V) [Fintype V] (H : Set V) (u v : V) : ℚ := by
  classical
  exact (∑ v' ∈ (neighborFinsetIn G H v).erase u,
      ((totalDist (swapEdge G u v v') u : ℤ) - (totalDist G u : ℤ) : ℚ)) /
    (((neighborFinsetIn G H v).card : ℚ) - 1)

/-- Definitional expansion of `bipartiteSwapCost`. -/
theorem bipartiteSwapCost_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] (H : Set V)
    (u v : V) :
    bipartiteSwapCost G H u v =
      (∑ v' ∈ (neighborFinsetIn G H v).erase u,
          ((totalDist (swapEdge G u v v') u : ℤ) - (totalDist G u : ℤ) : ℚ)) /
        (((neighborFinsetIn G H v).card : ℚ) - 1) := by
  dsimp only [bipartiteSwapCost]; congr 2; ext x; simp

/-- Total averaged swap cost difference `S = ∑ u ∈ H, ∑ v ∈ Γ_{1,H}(u), S(u, v)`. -/
noncomputable def bipartiteSwapTotal (G : SimpleGraph V) [Fintype V] (H : Set V) : ℚ := by
  classical
  exact ∑ u ∈ Finset.univ.filter (· ∈ H),
    ∑ v ∈ neighborFinsetIn G H u, bipartiteSwapCost G H u v

/-- Definitional expansion of `bipartiteSwapTotal`. -/
theorem bipartiteSwapTotal_def (G : SimpleGraph V) [Fintype V] (H : Set V)
    [DecidablePred (· ∈ H)] :
    bipartiteSwapTotal G H =
      ∑ u ∈ Finset.univ.filter (· ∈ H),
        ∑ v ∈ neighborFinsetIn G H u, bipartiteSwapCost G H u v := by
  dsimp only [bipartiteSwapTotal]; congr 1; ext x; simp

/-- Identity `S = ∑ w : V, Δ_w`. -/
theorem bipartiteSwapTotal_eq_sum_deltaAtSum (G : SimpleGraph V) [Fintype V] (H : Set V) :
    bipartiteSwapTotal G H = ∑ w : V, deltaAtSum G H w := by
  classical
  simp only [bipartiteSwapTotal_def, bipartiteSwapCost_def, deltaAtSum_def, deltaAt_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v' _ ↦ ?_
  simp only [totalDist_def, Nat.cast_sum, Int.cast_sum]
  rw [← Finset.sum_sub_distrib]

/-- If `G` is a sum basic equilibrium and `H` is a nontrivial `2`-edge-connected component,
then `0 ≤ bipartiteSwapTotal G H`. -/
theorem IsSumBasicEquilibrium.bipartiteSwapTotal_nonneg {G : SimpleGraph V} [Fintype V]
    (hG : IsSumBasicEquilibrium G) {H : Set V} (hH : IsTwoEdgeComp G H) (hnt : H.Nontrivial) :
    0 ≤ bipartiteSwapTotal G H := by
  classical
  rw [bipartiteSwapTotal_def]
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_
  rw [bipartiteSwapCost_def]
  obtain ⟨hvH, huv⟩ := mem_neighborFinsetIn.mp hv
  have hdeg : 2 ≤ (neighborFinsetIn G H v).card := two_le_card_neighborFinsetIn hH hnt hvH
  have hden : (0 : ℚ) < ((neighborFinsetIn G H v).card : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (neighborFinsetIn G H v).card := by exact_mod_cast hdeg
    linarith
  refine div_nonneg (Finset.sum_nonneg fun v' hv' ↦ ?_) hden.le
  rw [Finset.mem_erase] at hv'
  obtain ⟨hv'u, hv'mem⟩ := hv'
  obtain ⟨_, hvv'⟩ := mem_neighborFinsetIn.mp hv'mem
  have hconn' : (swapEdge G u v v').Connected :=
    connected_swapEdge_of_adj_of_ne hG.connected hvv' hv'u
  have hle := hG.totalDist_le_swapEdge huv hv'u hvv'.ne' hconn'
  have hle' : (totalDist G u : ℤ) ≤ (totalDist (swapEdge G u v v') u : ℤ) := by exact_mod_cast hle
  have hsub : (0 : ℤ) ≤ (totalDist (swapEdge G u v v') u : ℤ) - (totalDist G u : ℤ) := by
    omega
  exact_mod_cast hsub

end LayerFinsets

section BranchDeltaLemmas

variable {V : Type*} {G : SimpleGraph V} {H : Set V}

private lemma deltaMinusFinset_eq_empty_of_mem_branchComponent [Fintype V] (hG : G.Connected)
    (hH : IsTwoEdgeComp G H) {w u : V} (hu : u ∈ H) (hw : w ∈ branchComponent G H u) :
    deltaMinusFinset G H w u = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hvH, huv, hdist⟩ := mem_deltaMinusFinset.mp hv
  have hv_not : v ∉ branchComponent G H u := fun hmem ↦
    huv.ne' (mem_of_mem_branchComponent_of_mem hu hmem hvH)
  have hadd := hH.hasNoExternalBypass.dist_eq_add_of_notMem hG hu hw hv_not
  have huv_dist : G.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
  rw [hadd, huv_dist] at hdist
  omega

private lemma deltaMinusFinset_nonempty_of_notMem_branchComponent [Fintype V] (hG : G.Connected)
    (hH : IsTwoEdgeComp G H) {w u : V} (hu : u ∈ H) (hw : w ∉ branchComponent G H u) :
    (deltaMinusFinset G H w u).Nonempty := by
  obtain ⟨t, htH, hwt⟩ := exists_mem_branchComponent_of_connected hG hH.nonempty w
  have hut : u ≠ t := fun h ↦ hw (h ▸ hwt)
  obtain ⟨p, -, hlen⟩ := hH.connected_induce.exists_path_of_dist ⟨u, hu⟩ ⟨t, htH⟩
  cases p with
  | nil => exact (hut rfl).elim
  | @cons _ v _ huv q =>
    have hvH : v.1 ∈ H := v.2
    have hadj : G.Adj u v.1 := huv
    have hd_uv : G.dist t v.1 + 1 = G.dist t u := by
      have hq_dist : (G.induce H).dist v ⟨t, htH⟩ ≤ q.length := dist_le q
      have hle_ind : (G.induce H).dist v ⟨t, htH⟩ + 1 ≤
          (G.induce H).dist ⟨u, hu⟩ ⟨t, htH⟩ := by
        simp only [Walk.length_cons] at hlen; omega
      have htri : (G.induce H).dist ⟨u, hu⟩ ⟨t, htH⟩ ≤
          (G.induce H).dist ⟨u, hu⟩ v + (G.induce H).dist v ⟨t, htH⟩ :=
        hH.connected_induce.dist_triangle
      have h1 : (G.induce H).dist ⟨u, hu⟩ v = 1 := dist_eq_one_iff_adj.mpr huv
      rw [h1] at htri
      have heq_ind : (G.induce H).dist v ⟨t, htH⟩ + 1 =
          (G.induce H).dist ⟨u, hu⟩ ⟨t, htH⟩ := by
        omega
      rwa [hH.dist_induce_eq v ⟨t, htH⟩, hH.dist_induce_eq ⟨u, hu⟩ ⟨t, htH⟩,
        SimpleGraph.dist_comm (u := v.1) (v := t),
        SimpleGraph.dist_comm (u := u) (v := t)] at heq_ind
    have hwt_v := hH.hasNoExternalBypass.dist_eq_add_of_mem hG htH hwt hvH
    have hwt_u := hH.hasNoExternalBypass.dist_eq_add_of_mem hG htH hwt hu
    refine ⟨v.1, mem_deltaMinusFinset.mpr ⟨hvH, hadj, ?_⟩⟩
    omega

private lemma walk_notMem_of_dist_lt {a b u : V} {p : G.Walk a b} (hlen : p.length = G.dist a b)
    (hlt : G.dist a b < G.dist u b) : u ∉ p.support := by
  classical
  intro hu
  have h1 : G.dist u b ≤ (p.dropUntil u hu).length := dist_le _
  have h2 : (p.takeUntil u hu).length + (p.dropUntil u hu).length = p.length := by
    rw [← Walk.length_append, p.take_spec hu]
  omega

private lemma swapEdge_walk_to_orig_of_notMem {u v v' : V} :
    ∀ {a b : V} (q : (swapEdge G u v v').Walk a b), s(u, v') ∉ q.edges →
      ∃ p : G.Walk a b, p.length = q.length ∧ s(u, v) ∉ p.edges
  | a, _, .nil, _ => ⟨.nil, rfl, by simp⟩
  | a, _, .cons (v := y) hadj r, hmem => by
    rw [Walk.edges_cons, List.mem_cons, not_or] at hmem
    have hadj' : G.Adj a y ∧ s(a, y) ≠ s(u, v) := by
      rcases (swapEdge_adj.mp hadj).2 with h | heq
      · exact h
      · exact (hmem.1 heq.symm).elim
    obtain ⟨p, hp_len, hp_edges⟩ := swapEdge_walk_to_orig_of_notMem r hmem.2
    refine ⟨Walk.cons hadj'.1 p, by simp [hp_len], ?_⟩
    rw [Walk.edges_cons, List.mem_cons]
    rintro (he | he)
    · exact hadj'.2 he.symm
    · exact hp_edges he

private lemma isPath_swapEdge_walk_to_orig_or {u v v' w : V}
    {q : (swapEdge G u v v').Walk u w} (hq : q.IsPath) :
    (∃ p : G.Walk u w, p.length = q.length ∧ s(u, v) ∉ p.edges) ∨
      (∃ p : G.Walk v' w, 1 + p.length = q.length) := by
  classical
  by_cases hmem : s(u, v') ∈ q.edges
  · cases q with
    | nil => simp at hmem
    | @cons _ y _ huy r =>
      have hu_notMem_r : u ∉ r.support := by
        have hnd := hq.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hr_edges : s(u, v') ∉ r.edges := fun he ↦
        hu_notMem_r (r.fst_mem_support_of_mem_edges he)
      have hyeq : y = v' := by
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with he | he
        · rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2.symm
          · exact (huy.ne h1).elim
        · exact (hr_edges he).elim
      subst y
      obtain ⟨p, hp_len, _⟩ := swapEdge_walk_to_orig_of_notMem r hr_edges
      exact Or.inr ⟨p, by simp only [Walk.length_cons]; omega⟩
  · exact Or.inl (swapEdge_walk_to_orig_of_notMem q hmem)

private lemma swapEdge_dist_diff_of_notMem_deltaMinus [Fintype V] [DecidableEq V]
    (hbip : G.IsBipartite) (hG : G.Connected) {u v v' w : V} (hv : v ∈ H) (huv : G.Adj u v)
    (hv' : v' ∈ (neighborFinsetIn G H v).erase u)
    (hnot : v ∉ deltaMinusFinset G H w u) :
    (((swapEdge G u v v').dist u w : ℤ) - (G.dist u w : ℤ)) = 0 := by
  rw [Finset.mem_erase, mem_neighborFinsetIn] at hv'
  obtain ⟨hv'u, _, hvv'⟩ := hv'
  let G' := swapEdge G u v v'
  have hconn' : G'.Connected := connected_swapEdge_of_adj_of_ne hG hvv' hv'u
  have hwv : G.dist w v = G.dist w u + 1 := by
    rcases IsBipartite.dist_adj_eq_add_one_or_add_one_eq hbip hG w huv with hplus | hminus
    · exact hplus
    · exact (hnot (mem_deltaMinusFinset.mpr ⟨hv, huv, hminus.symm⟩)).elim
  have hle₁ : G'.dist u w ≤ G.dist u w := by
    obtain ⟨p, hp, hlen⟩ := hG.exists_path_of_dist u w
    have hp_avoid : s(u, v) ∉ p.edges := by
      intro hmem
      cases p with
      | nil => simp at hmem
      | @cons _ y _ huy q =>
        have hu_notMem_q : u ∉ q.support := by
          have hnd := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hq_edges : s(u, v) ∉ q.edges := fun he ↦
          hu_notMem_q (q.fst_mem_support_of_mem_edges he)
        have hyeq : y = v := by
          rw [Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with he | he
          · rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.symm
            · exact (huy.ne h1).elim
          · exact (hq_edges he).elim
        subst y
        have hq_dist : G.dist v w ≤ q.length := dist_le q
        rw [SimpleGraph.dist_comm (u := v) (v := w), hwv,
          SimpleGraph.dist_comm (u := w) (v := u)] at hq_dist
        simp only [Walk.length_cons] at hlen
        omega
    exact (dist_le (walkToSwapEdge p hp_avoid)).trans_eq
      ((length_walkToSwapEdge p hp_avoid).trans hlen)
  have hle₂ : G.dist u w ≤ G'.dist u w := by
    obtain ⟨q, hq, hlen⟩ := hconn'.exists_path_of_dist u w
    rcases isPath_swapEdge_walk_to_orig_or hq with ⟨p, hp_len, _⟩ | ⟨p, hp_len⟩
    · exact (dist_le p).trans_eq (hp_len.trans hlen)
    · have htri : G.dist w v ≤ G.dist w v' + G.dist v' v := hG.dist_triangle
      have hv'v : G.dist v' v = 1 := dist_eq_one_iff_adj.mpr hvv'.symm
      have hp_dist : G.dist v' w ≤ p.length := dist_le p
      rw [SimpleGraph.dist_comm (G := G) (u := v') (v := w)] at hp_dist
      rw [SimpleGraph.dist_comm (G := G) (u := u) (v := w)]
      omega
  dsimp only [G'] at hle₁ hle₂
  omega

private lemma swapEdge_dist_diff_of_mem_deltaMinus [Fintype V] [DecidableEq V]
    (hbip : G.IsBipartite) (hG : G.Connected) (hH : IsTwoEdgeComp G H) {u v v' w : V}
    (hu : u ∈ H) (huv : G.Adj u v) (hv' : v' ∈ (neighborFinsetIn G H v).erase u)
    (hmem : v ∈ deltaMinusFinset G H w u) :
    (((swapEdge G u v v').dist u w : ℤ) - (G.dist u w : ℤ)) =
      if v' ∈ deltaMinusFinset G H w v then (-1 : ℤ)
      else if (deltaMinusFinset G H w u).card = 1 then 1 else 0 := by
  rw [Finset.mem_erase, mem_neighborFinsetIn] at hv'
  obtain ⟨hv'u, hv'H, hvv'⟩ := hv'
  obtain ⟨_, _, hwv⟩ := mem_deltaMinusFinset.mp hmem
  let G' := swapEdge G u v v'
  have hconn' : G'.Connected := connected_swapEdge_of_adj_of_ne hG hvv' hv'u
  have huv'_adj : G'.Adj u v' := ⟨hv'u.symm, Or.inr rfl⟩
  have hv'v_adj : G'.Adj v' v := by
    refine ⟨hvv'.ne', Or.inl ⟨hvv'.symm, fun heq ↦ ?_⟩⟩
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hv'u h
    · exact hvv'.ne' h
  split_ifs with hv'm hcard1
  · obtain ⟨_, _, hwv'⟩ := mem_deltaMinusFinset.mp hv'm
    have hle₁ : G'.dist u w ≤ G.dist u w - 1 := by
      obtain ⟨p, _, hlen⟩ := hG.exists_path_of_dist v' w
      have hu_not : u ∉ p.support := walk_notMem_of_dist_lt hlen (by
        rw [SimpleGraph.dist_comm (G := G) (u := v') (v := w),
          SimpleGraph.dist_comm (G := G) (u := u) (v := w)]; omega)
      have hp_avoid : s(u, v) ∉ p.edges := fun he ↦ hu_not (p.fst_mem_support_of_mem_edges he)
      have hd : G'.dist u w ≤ (Walk.cons huv'_adj (walkToSwapEdge p hp_avoid)).length := dist_le _
      simp only [Walk.length_cons, length_walkToSwapEdge] at hd
      rw [SimpleGraph.dist_comm (G := G) (u := v') (v := w)] at hlen
      rw [SimpleGraph.dist_comm (G := G) (u := u) (v := w)]
      omega
    have hle₂ : G.dist u w - 1 ≤ G'.dist u w := by
      obtain ⟨q, hq, hlen⟩ := hconn'.exists_path_of_dist u w
      rcases isPath_swapEdge_walk_to_orig_or hq with ⟨p, hp_len, _⟩ | ⟨p, hp_len⟩
      · have := dist_le p; omega
      · have hvp := dist_le p
        rw [SimpleGraph.dist_comm (G := G) (u := v') (v := w)] at hvp
        rw [SimpleGraph.dist_comm (G := G) (u := u) (v := w)]
        omega
    dsimp only [G'] at hle₁ hle₂
    rw [SimpleGraph.dist_comm (G := G) (u := u) (v := w)] at hle₁ hle₂ ⊢
    omega
  · have hwv'_plus : G.dist w v' = G.dist w v + 1 := by
      rcases IsBipartite.dist_adj_eq_add_one_or_add_one_eq hbip hG w hvv' with hplus | hminus
      · exact hplus
      · exact (hv'm (mem_deltaMinusFinset.mpr ⟨hv'H, hvv', hminus.symm⟩)).elim
    have hle₁ : G'.dist u w ≤ G.dist u w + 1 := by
      obtain ⟨p, _, hlen⟩ := hG.exists_path_of_dist v w
      have hu_not : u ∉ p.support := walk_notMem_of_dist_lt hlen (by
        rw [SimpleGraph.dist_comm (G := G) (u := v) (v := w),
          SimpleGraph.dist_comm (G := G) (u := u) (v := w)]; omega)
      have hp_avoid : s(u, v) ∉ p.edges := fun he ↦ hu_not (p.fst_mem_support_of_mem_edges he)
      have hd : G'.dist u w ≤
          (Walk.cons huv'_adj (Walk.cons hv'v_adj (walkToSwapEdge p hp_avoid))).length := dist_le _
      simp only [Walk.length_cons, length_walkToSwapEdge] at hd
      rw [SimpleGraph.dist_comm (G := G) (u := v) (v := w)] at hlen
      rw [SimpleGraph.dist_comm (G := G) (u := u) (v := w)]
      omega
    have hle₂ : G.dist u w + 1 ≤ G'.dist u w := by
      by_contra! hlt
      obtain ⟨q, hq, hlen⟩ := hconn'.exists_path_of_dist u w
      rcases isPath_swapEdge_walk_to_orig_or hq with ⟨p, hp_len, hp_avoid⟩ | ⟨p, hp_len⟩
      · cases p with
        | nil =>
          rw [dist_self] at hwv
          omega
        | @cons _ z _ huz r =>
          have hzw : G.dist z w + 1 ≤ G.dist u w := by
            have := dist_le r
            simp only [Walk.length_cons] at hp_len
            omega
          have hzv : z ≠ v := fun heq ↦ by
            subst heq
            exact hp_avoid (by simp [Walk.edges_cons])
          have hwz : G.dist w z + 1 = G.dist w u := by
            have htri : G.dist u w ≤ G.dist u z + G.dist z w := hG.dist_triangle
            rw [dist_eq_one_iff_adj.mpr huz] at htri
            rw [SimpleGraph.dist_comm (G := G) (u := w) (v := z),
              SimpleGraph.dist_comm (G := G) (u := w) (v := u)]
            omega
          by_cases hzH : z ∈ H
          · have hz_mem : z ∈ deltaMinusFinset G H w u :=
              mem_deltaMinusFinset.mpr ⟨hzH, huz, hwz⟩
            have hsub := Finset.card_le_one.mp hcard1.le
            exact hzv (hsub z hz_mem v hmem)
          · have hw_not : w ∉ branchComponent G H u := fun hw_mem ↦ by
              have hmt := deltaMinusFinset_eq_empty_of_mem_branchComponent hG hH hu hw_mem
              rw [hmt] at hmem
              simp at hmem
            have hz_branch : z ∈ branchComponent G H u := by
              refine mem_branchComponent_iff.mpr ⟨Walk.cons huz Walk.nil, fun y hy ↦ ?_⟩
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hy
              rcases hy with rfl | rfl
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem _ hzH
            have hadd := hH.hasNoExternalBypass.dist_eq_add_of_notMem hG hu hz_branch hw_not
            rw [dist_eq_one_iff_adj.mpr huz.symm, SimpleGraph.dist_comm (G := G) (u := z) (v := w),
              SimpleGraph.dist_comm (G := G) (u := u) (v := w)] at hadd
            omega
      · have hvp := dist_le p
        rw [SimpleGraph.dist_comm (G := G) (u := v') (v := w)] at hvp
        rw [SimpleGraph.dist_comm (G := G) (u := u) (v := w)] at hlt
        omega
    dsimp only [G'] at hle₁ hle₂
    omega
  · have hwv'_plus : G.dist w v' = G.dist w v + 1 := by
      rcases IsBipartite.dist_adj_eq_add_one_or_add_one_eq hbip hG w hvv' with hplus | hminus
      · exact hplus
      · exact (hv'm (mem_deltaMinusFinset.mpr ⟨hv'H, hvv', hminus.symm⟩)).elim
    have hgt1 : 1 < (deltaMinusFinset G H w u).card := by
      have hpos : 0 < (deltaMinusFinset G H w u).card := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
    obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ : ∃ v₁ ∈ deltaMinusFinset G H w u, v₁ ≠ v := by
      by_cases ha_eq : a = v
      · exact ⟨b, hb, fun h ↦ hab (ha_eq.trans h.symm)⟩
      · exact ⟨a, ha, ha_eq⟩
    obtain ⟨_, huv₁, hwv₁⟩ := mem_deltaMinusFinset.mp hv₁_mem
    have hle₁ : G'.dist u w ≤ G.dist u w := by
      obtain ⟨p, _, hlen⟩ := hG.exists_path_of_dist v₁ w
      have hu_not : u ∉ p.support := walk_notMem_of_dist_lt hlen (by
        rw [SimpleGraph.dist_comm (G := G) (u := v₁) (v := w),
          SimpleGraph.dist_comm (G := G) (u := u) (v := w)]; omega)
      have hp_avoid : s(u, v) ∉ p.edges := fun he ↦ hu_not (p.fst_mem_support_of_mem_edges he)
      have huv₁' : G'.Adj u v₁ := by
        refine ⟨huv₁.ne, Or.inl ⟨huv₁, fun heq ↦ ?_⟩⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hv₁_ne h2
        · exact huv₁.ne h2.symm
      have hd : G'.dist u w ≤ (Walk.cons huv₁' (walkToSwapEdge p hp_avoid)).length := dist_le _
      simp only [Walk.length_cons, length_walkToSwapEdge] at hd
      rw [SimpleGraph.dist_comm (G := G) (u := v₁) (v := w)] at hlen
      rw [SimpleGraph.dist_comm (G := G) (u := u) (v := w)]
      omega
    have hle₂ : G.dist u w ≤ G'.dist u w := by
      obtain ⟨q, hq, hlen⟩ := hconn'.exists_path_of_dist u w
      rcases isPath_swapEdge_walk_to_orig_or hq with ⟨p, hp_len, _⟩ | ⟨p, hp_len⟩
      · exact (dist_le p).trans_eq (hp_len.trans hlen)
      · have hvp := dist_le p
        rw [SimpleGraph.dist_comm (G := G) (u := v') (v := w)] at hvp
        rw [SimpleGraph.dist_comm (G := G) (u := u) (v := w)]
        omega
    dsimp only [G'] at hle₁ hle₂
    omega

/-- **Lemma.** Explicit formula for `Δ_w(u, v)` (`u, v ∈ H`,
`v ∈ Γ_{1,H}(u)`). In the first branch (`|δ⁻_w(u)| = 1` and `v ∈ δ⁻_w(u)`), `v = u_w⁻`. -/
theorem deltaAt_eq [Fintype V] {G : SimpleGraph V} (hbip : G.IsBipartite) (hG : G.Connected)
    {H : Set V} (hH : IsTwoEdgeComp G H) {u v : V} (hu : u ∈ H) (hv : v ∈ H)
    (huv : G.Adj u v) (w : V) :
    ((deltaMinusFinset G H w u).card = 1 → v ∈ deltaMinusFinset G H w u →
        deltaAt G H w u v =
          ((-(deltaMinusFinset G H w v).card : ℚ) + ((deltaPlusFinset G H w v).card : ℚ) - 1) /
            (((neighborFinsetIn G H v).card : ℚ) - 1)) ∧
      (1 < (deltaMinusFinset G H w u).card → v ∈ deltaMinusFinset G H w u →
        deltaAt G H w u v =
          (-(deltaMinusFinset G H w v).card : ℚ) /
            (((neighborFinsetIn G H v).card : ℚ) - 1)) ∧
      (v ∉ deltaMinusFinset G H w u → deltaAt G H w u v = 0) := by
  classical
  rw [deltaAt_def]
  refine ⟨fun hcard1 hmem ↦ ?_, fun hgt1 hmem ↦ ?_, fun hnot ↦ ?_⟩
  · have hu_plus : u ∈ deltaPlusFinset G H w v :=
      (mem_deltaMinusFinset_iff_mem_deltaPlusFinset hu hv w).mp hmem
    have hdisj : Disjoint (deltaMinusFinset G H w v) ((deltaPlusFinset G H w v).erase u) :=
      Finset.disjoint_of_subset_right (Finset.erase_subset u _)
        (disjoint_deltaMinusFinset_deltaPlusFinset G H w v)
    have hunion : (neighborFinsetIn G H v).erase u =
        deltaMinusFinset G H w v ∪ (deltaPlusFinset G H w v).erase u := by
      rw [← deltaMinusFinset_union_deltaPlusFinset_eq hbip hG, Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem]
      exact Finset.disjoint_right.mp (disjoint_deltaMinusFinset_deltaPlusFinset G H w v) hu_plus
    have hcard_plus : 1 ≤ (deltaPlusFinset G H w v).card := Finset.card_pos.mpr ⟨u, hu_plus⟩
    have hcongr :
        (∑ v' ∈ (neighborFinsetIn G H v).erase u,
            (((swapEdge G u v v').dist u w : ℤ) - (G.dist u w : ℤ) : ℚ)) =
          ∑ v' ∈ (neighborFinsetIn G H v).erase u,
            (if v' ∈ deltaMinusFinset G H w v then (-1 : ℚ) else 1) := by
      refine Finset.sum_congr rfl fun v' hv' ↦ ?_
      have hd := swapEdge_dist_diff_of_mem_deltaMinus hbip hG hH hu huv hv' hmem
      simp only [hcard1, ↓reduceIte] at hd
      split_ifs with hv'm
      · simp only [hv'm, ↓reduceIte] at hd; exact_mod_cast hd
      · simp only [hv'm, ↓reduceIte] at hd; exact_mod_cast hd
    rw [hcongr, hunion, Finset.sum_union hdisj]
    have h1 : (∑ v' ∈ deltaMinusFinset G H w v,
        (if v' ∈ deltaMinusFinset G H w v then (-1 : ℚ) else 1)) =
        -(deltaMinusFinset G H w v).card := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℚ)) fun v' hv' ↦ by simp [hv'],
        Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have h2 : (∑ v' ∈ (deltaPlusFinset G H w v).erase u,
        (if v' ∈ deltaMinusFinset G H w v then (-1 : ℚ) else 1)) =
        ((deltaPlusFinset G H w v).card : ℚ) - 1 := by
      have hnot' : ∀ v' ∈ (deltaPlusFinset G H w v).erase u, v' ∉ deltaMinusFinset G H w v :=
        fun v' hv' ↦ Finset.disjoint_right.mp hdisj hv'
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℚ)) fun v' hv' ↦ by simp [hnot' v' hv'],
        Finset.sum_const, Finset.card_erase_of_mem hu_plus, nsmul_eq_mul, mul_one,
        Nat.cast_sub hcard_plus, Nat.cast_one]
    rw [h1, h2]
    congr 1
    ring
  · have hu_plus : u ∈ deltaPlusFinset G H w v :=
      (mem_deltaMinusFinset_iff_mem_deltaPlusFinset hu hv w).mp hmem
    have hdisj : Disjoint (deltaMinusFinset G H w v) ((deltaPlusFinset G H w v).erase u) :=
      Finset.disjoint_of_subset_right (Finset.erase_subset u _)
        (disjoint_deltaMinusFinset_deltaPlusFinset G H w v)
    have hunion : (neighborFinsetIn G H v).erase u =
        deltaMinusFinset G H w v ∪ (deltaPlusFinset G H w v).erase u := by
      rw [← deltaMinusFinset_union_deltaPlusFinset_eq hbip hG, Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem]
      exact Finset.disjoint_right.mp (disjoint_deltaMinusFinset_deltaPlusFinset G H w v) hu_plus
    have hcard_ne : (deltaMinusFinset G H w u).card ≠ 1 := by omega
    have hcongr :
        (∑ v' ∈ (neighborFinsetIn G H v).erase u,
            (((swapEdge G u v v').dist u w : ℤ) - (G.dist u w : ℤ) : ℚ)) =
          ∑ v' ∈ (neighborFinsetIn G H v).erase u,
            (if v' ∈ deltaMinusFinset G H w v then (-1 : ℚ) else 0) := by
      refine Finset.sum_congr rfl fun v' hv' ↦ ?_
      have hd := swapEdge_dist_diff_of_mem_deltaMinus hbip hG hH hu huv hv' hmem
      simp only [hcard_ne, ↓reduceIte] at hd
      split_ifs with hv'm
      · simp only [hv'm, ↓reduceIte] at hd; exact_mod_cast hd
      · simp only [hv'm, ↓reduceIte] at hd; exact_mod_cast hd
    rw [hcongr, hunion, Finset.sum_union hdisj]
    have h1 : (∑ v' ∈ deltaMinusFinset G H w v,
        (if v' ∈ deltaMinusFinset G H w v then (-1 : ℚ) else 0)) =
        -(deltaMinusFinset G H w v).card := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℚ)) fun v' hv' ↦ by simp [hv'],
        Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have h2 : (∑ v' ∈ (deltaPlusFinset G H w v).erase u,
        (if v' ∈ deltaMinusFinset G H w v then (-1 : ℚ) else 0)) = 0 := by
      have hnot' : ∀ v' ∈ (deltaPlusFinset G H w v).erase u, v' ∉ deltaMinusFinset G H w v :=
        fun v' hv' ↦ Finset.disjoint_right.mp hdisj hv'
      rw [Finset.sum_congr rfl (g := fun _ ↦ (0 : ℚ)) fun v' hv' ↦ by simp [hnot' v' hv'],
        Finset.sum_const, nsmul_zero]
    rw [h1, h2, add_zero]
  · have hzero : (∑ v' ∈ (neighborFinsetIn G H v).erase u,
        (((swapEdge G u v v').dist u w : ℤ) - (G.dist u w : ℤ) : ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun v' hv' ↦ ?_
      have hd := swapEdge_dist_diff_of_notMem_deltaMinus hbip hG hv huv hv' hnot
      exact_mod_cast hd
    rw [hzero, zero_div]

end BranchDeltaLemmas

end Papers.arxiv_2304_12795
