module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Hurley, François Pirot, "Uniformly
   Random Colourings of Sparse Graphs", arXiv:2303.15367 (v1), https://arxiv.org/abs/2303.15367,
   DOI: https://doi.org/10.1145/3564246.3585242. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2303_15367.BernoulliDomination
public import Papers.arxiv_2303_15367.CouponCollector
public import Papers.arxiv_2303_15367.Defs
public import Papers.arxiv_2303_15367.ListConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# High-Girth Local Recolouring, Looseness, and Thawing

This module formalizes Theorem 2.8 (`thm:girth-thawed`) of Hurley and Pirot, *Uniformly Random
Colourings of Sparse Graphs* (`arXiv:2303.15367v1`), under standard Lean axioms. For every `ε > 0`,
sufficiently large `k`, and `Δ ≤ (1 - ε) k ln k`, every large `n`-vertex graph `G` of maximum
degree at most `Δ` and girth at least `ln ln n` is `k`-colourable and, with probability at least
`1 - 1 / n` under `uniformKColoringMeasure G k`, every vertex is simultaneously `⌈(ln n)^2⌉`-loose
and `1`-thawed.

## Main declarations

- `cliqueFree_three_of_four_le_egirth`: girth at least `4` implies triangle-freeness.
- `bfsLayer`, `mem_bfsLayer`, `isIndepSet_bfsLayer`, `existsUnique_parent_bfsLayer`: BFS layers
  at distance `i` from a vertex `v` and their tree-like structure below half the girth.
- `sameCluster_of_agree_outside_isIndepSet`: recolouring an independent set stays in the same
  `1`-cluster.
- `high_girth_loose_and_thawed_prob`: quantitative finite-`n` form of Theorem 2.8 giving
  `k`-colourability and probability at least `1 - 1 / n` that every vertex is `⌈(ln n)^2⌉`-loose
  and `1`-thawed.
- `high_girth_loose_and_thawed_whp`: asymptotic `w.h.p.` (`Filter.Tendsto ... (nhds 1)`) form of
  Theorem 2.8 for sequences of graphs with `|V_m| → ∞`.

## Source correspondence

Corresponds to `HuPi23.tex` (`arXiv:2303.15367v1`):
- Section 2.1.2 (`thm:girth-thawed`, L427-435), Section 3.3 (proof sketch, L867-877), and
  Appendix (full proof, L1462-1556): `high_girth_loose_and_thawed_prob`,
  `high_girth_loose_and_thawed_whp`.

## Formalization notes

The non-regular case is handled directly without modifying the graph by embedding each
vertex's children into `Fin (Δ - 1)` with inactive `none` padding and using the `⌈2f/3⌉` boosted
percolation bound `percolation_root_bound_two_thirds` (yielding `⌈(ln n)^2⌉`-looseness with
constant `1`).
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph Finset Filter
open scoped ProbabilityTheory BigOperators Topology

namespace Papers.arxiv_2303_15367

/-! ### Girth and BFS Tree Structure -/

section GirthBFSTree

variable {V : Type*}

/-- Every graph with extended girth at least `4` is triangle-free. -/
theorem cliqueFree_three_of_four_le_egirth {G : SimpleGraph V}
    (hg : (4 : ℕ∞) ≤ G.egirth) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hs_eq⟩ := Finset.card_eq_three.mp hs.2
  subst hs_eq
  have hab : G.Adj a b := hs.1 (by simp) (by simp) hab_ne
  have hbc : G.Adj b c := hs.1 (by simp) (by simp) hbc_ne
  have hca : G.Adj c a := hs.1 (by simp) (by simp) hac_ne.symm
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  have hpath : (SimpleGraph.Walk.cons hbc (.cons hca .nil)).IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    exact ⟨⟨Walk.IsPath.nil, by simp [hac_ne.symm]⟩, by simp [hbc_ne, hab_ne.symm]⟩
  have hnot_mem : s(a, b) ∉ (SimpleGraph.Walk.cons hbc (.cons hca .nil)).edges := by
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff, not_or]
    exact ⟨⟨fun h ↦ hab_ne h.1, fun h ↦ hac_ne h.1⟩,
      ⟨fun h ↦ hac_ne h.1, fun h ↦ hbc_ne h.2⟩⟩
  have hcyc : w.IsCycle := (Walk.cons_isCycle_iff _ hab).mpr ⟨hpath, hnot_mem⟩
  have hle : G.egirth ≤ (3 : ℕ∞) := by simpa [w] using hcyc.egirth_le_length
  have h43 : (4 : ℕ∞) ≤ 3 := hg.trans hle
  norm_num at h43

/-- The `i`-th BFS layer from `v` in `G`: vertices at extended graph distance exactly `i`. -/
def bfsLayer (G : SimpleGraph V) (v : V) (i : ℕ) : Set V :=
  {w | G.edist v w = (i : ℕ∞)}

/-- Definitional expansion of `bfsLayer`. -/
lemma bfsLayer_def (G : SimpleGraph V) (v : V) (i : ℕ) :
    bfsLayer G v i = {w | G.edist v w = (i : ℕ∞)} := by rfl

/-- Membership characterization of `bfsLayer`. -/
@[simp]
lemma mem_bfsLayer {G : SimpleGraph V} {v : V} {i : ℕ} {w : V} :
    w ∈ bfsLayer G v i ↔ G.edist v w = (i : ℕ∞) := by rfl

private lemma edist_le_length_of_mem_support {G : SimpleGraph V} {v x z : V}
    (p : G.Walk v x) (hz : z ∈ p.support) : G.edist v z ≤ (p.length : ℕ∞) := by
  classical
  have hlen := congrArg Walk.length (p.take_spec hz)
  rw [Walk.length_append] at hlen
  have hle : (p.takeUntil z hz).length ≤ p.length := by omega
  exact (G.edist_le (p.takeUntil z hz)).trans (by exact_mod_cast hle)

private lemma edist_lt_length_of_mem_support_ne {G : SimpleGraph V} {v x z : V}
    (p : G.Walk v x) (hz : z ∈ p.support) (hne : z ≠ x) : G.edist v z < (p.length : ℕ∞) := by
  classical
  have hdrop_pos : 0 < (p.dropUntil z hz).length := by
    cases h : p.dropUntil z hz with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  have hlen := congrArg Walk.length (p.take_spec hz)
  rw [Walk.length_append] at hlen
  exact lt_of_le_of_lt (G.edist_le (p.takeUntil z hz))
    (by exact_mod_cast (show (p.takeUntil z hz).length < p.length by omega))

private lemma exists_prev_layer_neighbor {G : SimpleGraph V} {v w : V} {i : ℕ}
    (hw : w ∈ bfsLayer G v (i + 1)) : ∃ u : V, u ∈ bfsLayer G v i ∧ G.Adj u w := by
  rw [mem_bfsLayer] at hw
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_eq_coe hw
  cases hrev : p.reverse with
  | nil =>
    have h0 : p.reverse.length = 0 := by rw [hrev]; rfl
    rw [Walk.length_reverse] at h0; omega
  | @cons _ u _ hwu q' =>
    have hq_len : q'.reverse.length = i := by
      have hlen : p.reverse.length = q'.length + 1 := by rw [hrev]; rfl
      rw [Walk.length_reverse] at hlen ⊢; omega
    have hu_le : G.edist v u ≤ (i : ℕ∞) := hq_len ▸ G.edist_le q'.reverse
    have hu_ge : ((i + 1 : ℕ) : ℕ∞) ≤ G.edist v u + 1 := by
      calc ((i + 1 : ℕ) : ℕ∞) = G.edist v w := hw.symm
        _ ≤ G.edist v u + G.edist u w := G.edist_triangle
        _ = G.edist v u + 1 := by rw [G.edist_eq_one_iff_adj.mpr hwu.symm]
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top i) hu_le)
    rw [← hm] at hu_le hu_ge
    have h1 : m ≤ i := by exact_mod_cast hu_le
    have h2 : i + 1 ≤ m + 1 := by exact_mod_cast hu_ge
    exact ⟨u, by rw [mem_bfsLayer, ← hm]; exact_mod_cast (show m = i by omega), hwu.symm⟩

/-- If `G` has extended girth at least `2 * g + 2`, then every BFS layer `bfsLayer G v i` with
`i ≤ g` is an independent set. -/
theorem isIndepSet_bfsLayer {G : SimpleGraph V} {g i : ℕ} (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth)
    (hi : i ≤ g) (v : V) : G.IsIndepSet (bfsLayer G v i) := by
  classical
  intro x hx y hy _ hxy
  rw [mem_bfsLayer] at hx hy
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_eq_coe hx
  obtain ⟨q, hq⟩ := G.exists_walk_of_edist_eq_coe hy
  let r : G.Walk x y := (p.reverse.append q).bypass
  have hr_len : r.length ≤ 2 * i := by
    calc r.length ≤ (p.reverse.append q).length := Walk.length_bypass_le_length _
      _ = p.length + q.length := by simp [Walk.length_append]
      _ = 2 * i := by omega
  have hnot_edge : s(y, x) ∉ r.edges := by
    intro hmem
    have hmem' := Walk.edges_bypass_subset_edges _ hmem
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at hmem'
    rcases hmem' with hp_edge | hq_edge
    · have hlt := edist_lt_length_of_mem_support_ne p
        (Walk.fst_mem_support_of_mem_edges p hp_edge) (G.ne_of_adj hxy).symm
      rw [hp, hy] at hlt; exact lt_irrefl _ hlt
    · have hlt := edist_lt_length_of_mem_support_ne q
        (Walk.snd_mem_support_of_mem_edges q hq_edge) (G.ne_of_adj hxy)
      rw [hq, hx] at hlt; exact lt_irrefl _ hlt
  have hcyc : (Walk.cons hxy.symm r).IsCycle :=
    (Walk.cons_isCycle_iff r hxy.symm).mpr ⟨Walk.bypass_isPath _, hnot_edge⟩
  have hle : G.egirth ≤ ((r.length + 1 : ℕ) : ℕ∞) := by
    simpa [Walk.length_cons] using hcyc.egirth_le_length
  exact not_lt.mpr (hg.trans hle) (by exact_mod_cast (show r.length + 1 < 2 * g + 2 by omega))

/-- If `G` has extended girth at least `2 * g + 2` and `i + 1 ≤ g`, then every vertex in
`bfsLayer G v (i + 1)` has a unique neighbour (parent) in `bfsLayer G v i`. -/
theorem existsUnique_parent_bfsLayer {G : SimpleGraph V} {g i : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hi : i + 1 ≤ g) {v w : V}
    (hw : w ∈ bfsLayer G v (i + 1)) : ∃! u : V, u ∈ bfsLayer G v i ∧ G.Adj u w := by
  classical
  obtain ⟨u, hu_lay, huw⟩ := exists_prev_layer_neighbor hw
  refine ⟨u, ⟨hu_lay, huw⟩, fun u₂ ⟨hu₂_lay, hu₂w⟩ ↦ ?_⟩
  by_contra hne
  rw [mem_bfsLayer] at hw hu_lay hu₂_lay
  obtain ⟨p₁, hp₁⟩ := G.exists_walk_of_edist_eq_coe hu_lay
  obtain ⟨p₂, hp₂⟩ := G.exists_walk_of_edist_eq_coe hu₂_lay
  let r : G.Walk u u₂ := (p₁.reverse.append p₂).bypass
  have hr_len : r.length ≤ 2 * i := by
    calc r.length ≤ (p₁.reverse.append p₂).length := Walk.length_bypass_le_length _
      _ = p₁.length + p₂.length := by simp [Walk.length_append]
      _ = 2 * i := by omega
  have hw_not_supp : w ∉ r.support := by
    intro hws
    have hws' := Walk.support_bypass_subset_support _ hws
    rw [Walk.support_append, List.mem_append] at hws'
    have hlt_enat : (i : ℕ∞) < ((i + 1 : ℕ) : ℕ∞) := by exact_mod_cast (show i < i + 1 by omega)
    rcases hws' with hw1 | hw2
    · rw [Walk.support_reverse, List.mem_reverse] at hw1
      have hle := edist_le_length_of_mem_support p₁ hw1
      rw [hp₁, hw] at hle; exact not_le.mpr hlt_enat hle
    · have hle := edist_le_length_of_mem_support p₂ (List.mem_of_mem_tail hw2)
      rw [hp₂, hw] at hle; exact not_le.mpr hlt_enat hle
  let q : G.Walk w u₂ := Walk.cons huw.symm r
  have hq_path : q.IsPath :=
    (Walk.cons_isPath_iff huw.symm r).mpr ⟨Walk.bypass_isPath _, hw_not_supp⟩
  have hnot_edge : s(u₂, w) ∉ q.edges := by
    simp only [q, Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
    exact ⟨⟨fun h ↦ (G.ne_of_adj hu₂w) h.1, fun h ↦ hne h.1⟩,
      fun hed ↦ hw_not_supp (Walk.snd_mem_support_of_mem_edges r hed)⟩
  have hcyc : (Walk.cons hu₂w q).IsCycle := (Walk.cons_isCycle_iff q hu₂w).mpr ⟨hq_path, hnot_edge⟩
  have hlen_cyc : (Walk.cons hu₂w q).length = r.length + 2 := by simp [q]
  have hle : G.egirth ≤ ((r.length + 2 : ℕ) : ℕ∞) := hlen_cyc ▸ hcyc.egirth_le_length
  exact not_lt.mpr (hg.trans hle) (by exact_mod_cast (show r.length + 2 < 2 * g + 2 by omega))

private lemma adj_mem_bfsLayer_pred_or_succ {G : SimpleGraph V} {g i : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hi1 : 1 ≤ i) (hig : i ≤ g) {v u y : V}
    (hu : u ∈ bfsLayer G v i) (huy : G.Adj u y) :
    y ∈ bfsLayer G v (i - 1) ∨ y ∈ bfsLayer G v (i + 1) := by
  rw [mem_bfsLayer] at hu
  have hle : G.edist v y ≤ ((i + 1 : ℕ) : ℕ∞) := by
    calc G.edist v y ≤ G.edist v u + G.edist u y := G.edist_triangle
      _ = (i : ℕ∞) + 1 := by rw [hu, G.edist_eq_one_iff_adj.mpr huy]
      _ = ((i + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hge : (i : ℕ∞) ≤ G.edist v y + 1 := by
    calc (i : ℕ∞) = G.edist v u := hu.symm
      _ ≤ G.edist v y + G.edist y u := G.edist_triangle
      _ = G.edist v y + 1 := by rw [G.edist_eq_one_iff_adj.mpr huy.symm]
  have hne : G.edist v y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (i + 1)) hle
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hm] at hle hge
  have hm_le : m ≤ i + 1 := by exact_mod_cast hle
  have hm_ge : i ≤ m + 1 := by exact_mod_cast hge
  rcases show m = i - 1 ∨ m = i ∨ m = i + 1 by omega with rfl | rfl | rfl
  · exact Or.inl hm.symm
  · exact ((isIndepSet_bfsLayer hg hig v) hu hm.symm (G.ne_of_adj huy) huy).elim
  · exact Or.inr hm.symm

private noncomputable def bfsLayerFinset [Fintype V] (G : SimpleGraph V) (v : V) (i : ℕ) :
    Finset V := by classical exact Finset.univ.filter fun w : V ↦ w ∈ bfsLayer G v i

private lemma mem_bfsLayerFinset [Fintype V] {G : SimpleGraph V} {v : V} {i : ℕ} {w : V} :
    w ∈ bfsLayerFinset G v i ↔ w ∈ bfsLayer G v i := by classical simp [bfsLayerFinset]

private noncomputable def bfsChildren [Fintype V] (G : SimpleGraph V) (v : V) (i : ℕ) (u : V) :
    Finset V := by classical exact univ.filter fun w ↦ G.Adj u w ∧ w ∈ bfsLayer G v (i + 1)

private lemma mem_bfsChildren [Fintype V] {G : SimpleGraph V} {v : V} {i : ℕ} {u w : V} :
    w ∈ bfsChildren G v i u ↔ G.Adj u w ∧ w ∈ bfsLayer G v (i + 1) := by
  classical simp [bfsChildren]

private lemma card_bfsChildren_le_pred_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {g i : ℕ} (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hi1 : 1 ≤ i) (hig : i ≤ g)
    {v u : V} (hu : u ∈ bfsLayer G v i) : (bfsChildren G v i u).card + 1 ≤ G.degree u := by
  classical
  obtain ⟨p, ⟨hp_lay, hpu⟩, _⟩ := existsUnique_parent_bfsLayer hg (by omega : (i - 1) + 1 ≤ g)
    (show u ∈ bfsLayer G v ((i - 1) + 1) by rwa [Nat.sub_add_cancel hi1])
  have hp_not : p ∉ bfsChildren G v i u := fun h ↦ by
    rw [mem_bfsChildren, mem_bfsLayer] at h; rw [mem_bfsLayer] at hp_lay
    have : i - 1 = i + 1 := by exact_mod_cast hp_lay.symm.trans h.2
    omega
  have hsub : insert p (bfsChildren G v i u) ⊆ G.neighborFinset u := fun w hw ↦ by
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hpu.symm
    · exact (mem_bfsChildren.mp hw').1
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  simpa [Finset.card_insert_of_notMem hp_not] using Finset.card_le_card hsub

private noncomputable def bfsBall [Fintype V] (G : SimpleGraph V) (v : V) (g : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun w : V ↦ G.edist v w ≤ (g : ℕ∞)

private lemma mem_bfsBall [Fintype V] {G : SimpleGraph V} {v : V} {g : ℕ} {w : V} :
    w ∈ bfsBall G v g ↔ G.edist v w ≤ (g : ℕ∞) := by classical simp [bfsBall]

private lemma card_bfsLayerFinset_le_pow [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hdeg : ∀ u : V, G.degree u ≤ Δ) (v : V) :
    ∀ i : ℕ, (bfsLayerFinset G v i).card ≤ Δ ^ i := by
  classical
  intro i; induction i with
  | zero =>
    have hsub : bfsLayerFinset G v 0 ⊆ {v} := fun w hw ↦ by
      rw [mem_bfsLayerFinset, mem_bfsLayer] at hw
      exact Finset.mem_singleton.mpr (G.edist_eq_zero_iff.mp hw).symm
    simpa using Finset.card_le_card hsub
  | succ i ih =>
    have hsub : bfsLayerFinset G v (i + 1) ⊆
        (bfsLayerFinset G v i).biUnion (fun u ↦ G.neighborFinset u) := fun w hw ↦ by
      obtain ⟨u, hu_lay, huw⟩ := exists_prev_layer_neighbor (mem_bfsLayerFinset.mp hw)
      exact Finset.mem_biUnion.mpr
        ⟨u, mem_bfsLayerFinset.mpr hu_lay, (SimpleGraph.mem_neighborFinset G u w).mpr huw⟩
    calc (bfsLayerFinset G v (i + 1)).card
        ≤ ((bfsLayerFinset G v i).biUnion (fun u ↦ G.neighborFinset u)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ bfsLayerFinset G v i, (G.neighborFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ bfsLayerFinset G v i, Δ := Finset.sum_le_sum fun u _ ↦ by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
      _ = (bfsLayerFinset G v i).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Δ ^ i * Δ := Nat.mul_le_mul_right Δ ih
      _ = Δ ^ (i + 1) := by rw [pow_succ]

private lemma sum_pow_le_two_mul_pow {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ∀ g : ℕ, ∑ i ∈ Finset.range (g + 1), Δ ^ i ≤ 2 * Δ ^ g
  | 0 => by simp
  | g + 1 => by
    rw [Finset.sum_range_succ]
    have h1 := sum_pow_le_two_mul_pow hΔ g
    have h2 : 2 * Δ ^ g ≤ Δ ^ (g + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hΔ
    omega

private lemma card_bfsBall_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (hdeg : ∀ u : V, G.degree u ≤ Δ) (v : V) (g : ℕ) :
    (bfsBall G v g).card ≤ 2 * Δ ^ g := by
  classical
  have hsub : bfsBall G v g ⊆ (Finset.range (g + 1)).biUnion (bfsLayerFinset G v) := fun w hw ↦ by
    rw [mem_bfsBall] at hw
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top g) hw)
    have hm_le : m ≤ g := by rw [← hm] at hw; exact_mod_cast hw
    exact mem_biUnion.mpr ⟨m, mem_range.mpr (by omega), mem_bfsLayerFinset.mpr hm.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun i _ ↦ card_bfsLayerFinset_le_pow G hdeg v i).trans
      (sum_pow_le_two_mul_pow hΔ g)))

end GirthBFSTree

/-! ### Deterministic Layer-by-Layer Recolouring -/

section LayerRecoloring

variable {V : Type*}

private lemma sameCluster_refl [Fintype V] {G : SimpleGraph V} {k t : ℕ} (τ : G.Coloring (Fin k)) :
    SameCluster G k t τ τ := sameCluster_iff.mpr (SimpleGraph.Reachable.refl τ)

private lemma sameCluster_trans [Fintype V] {G : SimpleGraph V} {k t : ℕ}
    {τ₁ τ₂ τ₃ : G.Coloring (Fin k)} (h₁ : SameCluster G k t τ₁ τ₂)
    (h₂ : SameCluster G k t τ₂ τ₃) : SameCluster G k t τ₁ τ₃ :=
  sameCluster_iff.mpr ((sameCluster_iff.mp h₁).trans (sameCluster_iff.mp h₂))

/-- If two proper `k`-colourings agree outside an independent set `I`, then they lie in the same
`1`-cluster of `distanceColoringGraph G k 1` (recolouring `I` one vertex at a time). -/
theorem sameCluster_of_agree_outside_isIndepSet [Fintype V] (G : SimpleGraph V) {k : ℕ}
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {τ₁ τ₂ : G.Coloring (Fin k)}
    (hagree : ∀ w : V, w ∉ I → τ₁ w = τ₂ w) : SameCluster G k 1 τ₁ τ₂ := by
  classical
  induction I using Finset.induction_on generalizing τ₁ with
  | empty =>
    have heq : τ₁ = τ₂ := DFunLike.ext τ₁ τ₂ fun w ↦ hagree w (Finset.notMem_empty w)
    subst heq; exact sameCluster_refl τ₁
  | @insert u S huS ih =>
    have hvalid : ∀ w : V, G.Adj u w → τ₁ w ≠ τ₂ u := fun w huw ↦ by
      have hw_not : w ∉ insert u S := fun hw ↦
        hI (Finset.mem_coe.mpr (Finset.mem_insert_self u S)) (Finset.mem_coe.mpr hw)
          (G.ne_of_adj huw) huw
      rw [hagree w hw_not]; exact (τ₂.valid huw).symm
    let τ₁' : G.Coloring (Fin k) := τ₁.recolorVertex u (τ₂ u) hvalid
    have hstep : SameCluster G k 1 τ₁ τ₁' := by
      rw [sameCluster_iff, distanceColoringGraph_one_eq]; dsimp only [τ₁']
      by_cases heq : τ₂ u = τ₁ u
      · rw [SimpleGraph.Coloring.recolorVertex_eq_self τ₁ u hvalid heq]
      · exact (τ₁.recolorVertex_adj_of_ne u hvalid heq).reachable
    have hS_indep : G.IsIndepSet (S : Set V) :=
      hI.mono fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hw))
    have hagree' : ∀ w : V, w ∉ S → τ₁' w = τ₂ w := fun w hw ↦ by
      by_cases hwu : w = u
      · subst hwu; exact τ₁.recolorVertex_self w (τ₂ w) hvalid
      · rw [τ₁.recolorVertex_of_ne u (τ₂ u) hvalid hwu]
        exact hagree w (fun h ↦ (Finset.mem_insert.mp h).elim hwu hw)
    exact sameCluster_trans hstep (ih hS_indep hagree')

private noncomputable def bfsParent {G : SimpleGraph V} {g i : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hi1 : 1 ≤ i) (hig : i ≤ g) {v u : V}
    (hu : u ∈ bfsLayer G v i) : V :=
  (existsUnique_parent_bfsLayer hg (by omega : (i - 1) + 1 ≤ g)
    (show u ∈ bfsLayer G v ((i - 1) + 1) by rwa [Nat.sub_add_cancel hi1])).choose

private lemma bfsParent_spec {G : SimpleGraph V} {g i : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hi1 : 1 ≤ i) (hig : i ≤ g) {v u : V}
    (hu : u ∈ bfsLayer G v i) :
    bfsParent hg hi1 hig hu ∈ bfsLayer G v (i - 1) ∧ G.Adj (bfsParent hg hi1 hig hu) u :=
  (existsUnique_parent_bfsLayer hg (by omega : (i - 1) + 1 ≤ g)
    (show u ∈ bfsLayer G v ((i - 1) + 1) by rwa [Nat.sub_add_cancel hi1])).choose_spec.1

private lemma eq_bfsParent {G : SimpleGraph V} {g i : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hi1 : 1 ≤ i) (hig : i ≤ g) {v u p : V}
    (hu : u ∈ bfsLayer G v i) (hp : p ∈ bfsLayer G v (i - 1)) (hpu : G.Adj p u) :
    p = bfsParent hg hi1 hig hu :=
  (existsUnique_parent_bfsLayer hg (by omega : (i - 1) + 1 ≤ g)
    (show u ∈ bfsLayer G v ((i - 1) + 1) by rwa [Nat.sub_add_cancel hi1])).choose_spec.2 p ⟨hp, hpu⟩

private def availAfterChildren {k : ℕ} (pCol : Fin k) {C : Finset V} (f : C → Fin k) :
    Finset (Fin k) := Finset.univ \ insert pCol (Finset.univ.image f)

private lemma mem_availAfterChildren {k : ℕ} {pCol : Fin k} {C : Finset V} {f : C → Fin k}
    {c : Fin k} : c ∈ availAfterChildren pCol f ↔ c ≠ pCol ∧ ∀ w : C, f w ≠ c := by
  simp [availAfterChildren]

private lemma piFinset_availColorsK_nonempty [Finite V] {G : SimpleGraph V} {k : ℕ}
    (σ : G.Coloring (Fin k)) (C : Finset V) [DecidableEq V] :
    (Fintype.piFinset fun w : C ↦ availColorsK G k σ w.1).Nonempty :=
  ⟨fun w ↦ σ w.1, Fintype.mem_piFinset.mpr fun _ ↦
    mem_availColorsK.mpr fun _ hzw ↦ (σ.valid hzw).symm⟩

private noncomputable def bestChildrenChoice [Fintype V] {G : SimpleGraph V} {k g d : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hd1 : 1 ≤ d) (hdg : d < g)
    (v : V) (σ : G.Coloring (Fin k)) (u : V) (hu : u ∈ bfsLayer G v d) :
    bfsChildren G v d u → Fin k := by
  classical
  exact (Finset.exists_max_image
    (Fintype.piFinset fun w : bfsChildren G v d u ↦ availColorsK G k σ w.1)
    (fun f ↦ (availAfterChildren (σ (bfsParent hg hd1 (le_of_lt hdg) hu)) f).card)
    (piFinset_availColorsK_nonempty σ _)).choose

private lemma bestChildrenChoice_spec [Fintype V] {G : SimpleGraph V} {k g d : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hd1 : 1 ≤ d) (hdg : d < g)
    (v : V) (σ : G.Coloring (Fin k)) (u : V) (hu : u ∈ bfsLayer G v d) :
    (∀ w, bestChildrenChoice hg hd1 hdg v σ u hu w ∈ availColorsK G k σ w.1) ∧
    ∀ f : bfsChildren G v d u → Fin k, (∀ w, f w ∈ availColorsK G k σ w.1) →
      (availAfterChildren (σ (bfsParent hg hd1 (le_of_lt hdg) hu)) f).card ≤
        (availAfterChildren (σ (bfsParent hg hd1 (le_of_lt hdg) hu))
          (bestChildrenChoice hg hd1 hdg v σ u hu)).card := by
  classical
  have hspec := (Finset.exists_max_image
    (Fintype.piFinset fun w : bfsChildren G v d u ↦ availColorsK G k σ w.1)
    (fun f ↦ (availAfterChildren (σ (bfsParent hg hd1 (le_of_lt hdg) hu)) f).card)
    (piFinset_availColorsK_nonempty σ _)).choose_spec
  exact ⟨Fintype.mem_piFinset.mp hspec.1, fun f hf ↦ hspec.2 f (Fintype.mem_piFinset.mpr hf)⟩

private noncomputable def layerStepFun [Fintype V] {G : SimpleGraph V} {k g d : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hd1 : 1 ≤ d) (hdg : d < g)
    (v : V) (σ : G.Coloring (Fin k)) (w : V) : Fin k := by
  classical
  exact if hw : w ∈ bfsLayer G v (d + 1) then
    let u := bfsParent hg (by omega : 1 ≤ d + 1) (by omega : d + 1 ≤ g) hw
    have hu_spec := bfsParent_spec hg (by omega : 1 ≤ d + 1) (by omega : d + 1 ≤ g) hw
    have hu_lay : u ∈ bfsLayer G v d := by simpa using hu_spec.1
    bestChildrenChoice hg hd1 hdg v σ u hu_lay ⟨w, mem_bfsChildren.mpr ⟨hu_spec.2, hw⟩⟩
  else σ w

private lemma layerStepFun_mem_availColorsK [Fintype V] {G : SimpleGraph V} {k g d : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hd1 : 1 ≤ d) (hdg : d < g)
    (v : V) (σ : G.Coloring (Fin k)) {w : V} (hw : w ∈ bfsLayer G v (d + 1)) :
    layerStepFun hg hd1 hdg v σ w ∈ availColorsK G k σ w := by
  classical
  simp only [layerStepFun, hw, ↓reduceDIte]
  exact (bestChildrenChoice_spec hg hd1 hdg v σ _ _).1 _

private noncomputable def layerStep [Fintype V] {G : SimpleGraph V} {k g d : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hd1 : 1 ≤ d) (hdg : d < g)
    (v : V) (σ : G.Coloring (Fin k)) : G.Coloring (Fin k) :=
  SimpleGraph.Coloring.mk (layerStepFun hg hd1 hdg v σ) fun {x y} hxy ↦ by
    classical
    by_cases hx : x ∈ bfsLayer G v (d + 1) <;> by_cases hy : y ∈ bfsLayer G v (d + 1)
    · exact ((isIndepSet_bfsLayer hg (by omega : d + 1 ≤ g) v) hx hy (G.ne_of_adj hxy) hxy).elim
    · have hmem := layerStepFun_mem_availColorsK hg hd1 hdg v σ hx
      rw [show layerStepFun hg hd1 hdg v σ y = σ y by simp [layerStepFun, hy]]
      exact (mem_availColorsK.mp hmem y hxy).symm
    · have hmem := layerStepFun_mem_availColorsK hg hd1 hdg v σ hy
      rw [show layerStepFun hg hd1 hdg v σ x = σ x by simp [layerStepFun, hx]]
      exact mem_availColorsK.mp hmem x hxy.symm
    · simp only [layerStepFun, hx, hy, ↓reduceDIte]; exact σ.valid hxy

private lemma layerStep_eq_of_notMem [Fintype V] {G : SimpleGraph V} {k g d : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hd1 : 1 ≤ d) (hdg : d < g)
    (v : V) (σ : G.Coloring (Fin k)) {w : V} (hw : w ∉ bfsLayer G v (d + 1)) :
    layerStep hg hd1 hdg v σ w = σ w := by
  classical
  change layerStepFun hg hd1 hdg v σ w = σ w
  simp [layerStepFun, hw]

private lemma layerStep_sameCluster [Fintype V] {G : SimpleGraph V} {k g d : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hd1 : 1 ≤ d) (hdg : d < g)
    (v : V) (σ : G.Coloring (Fin k)) :
    SameCluster G k 1 σ (layerStep hg hd1 hdg v σ) := by
  have hI : G.IsIndepSet (bfsLayerFinset G v (d + 1) : Set V) :=
    (isIndepSet_bfsLayer hg (by omega : d + 1 ≤ g) v).mono fun w hw ↦
      mem_bfsLayerFinset.mp (Finset.mem_coe.mp hw)
  exact sameCluster_of_agree_outside_isIndepSet G hI fun w hw ↦
    (layerStep_eq_of_notMem hg hd1 hdg v σ fun h ↦ hw (mem_bfsLayerFinset.mpr h)).symm

private lemma layerStep_availCountK_ge [Fintype V] {G : SimpleGraph V} {k g d : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hd1 : 1 ≤ d) (hdg : d < g)
    (v : V) (σ : G.Coloring (Fin k)) {u : V} (hu : u ∈ bfsLayer G v d)
    (f : bfsChildren G v d u → Fin k) (hf : ∀ w, f w ∈ availColorsK G k σ w.1) :
    (availAfterChildren (σ (bfsParent hg hd1 (le_of_lt hdg) hu)) f).card ≤
      availCountK G k (layerStep hg hd1 hdg v σ) u := by
  classical
  refine ((bestChildrenChoice_spec hg hd1 hdg v σ u hu).2 f hf).trans ?_
  rw [availCountK_def]
  refine Finset.card_le_card fun c hc ↦ ?_
  rw [mem_availAfterChildren] at hc
  rw [mem_availColorsK]
  intro y huy
  rcases adj_mem_bfsLayer_pred_or_succ hg hd1 (le_of_lt hdg) hu huy with hy_pred | hy_succ
  · have hy_eq := eq_bfsParent hg hd1 (le_of_lt hdg) hu hy_pred huy.symm
    have hy_not : y ∉ bfsLayer G v (d + 1) := by
      rw [mem_bfsLayer] at hy_pred ⊢; intro hcontra
      have hnat : d - 1 = d + 1 := by exact_mod_cast hy_pred.symm.trans hcontra
      omega
    rw [layerStep_eq_of_notMem hg hd1 hdg v σ hy_not, hy_eq]; exact hc.1.symm
  · have hy_ch : y ∈ bfsChildren G v d u := mem_bfsChildren.mpr ⟨huy, hy_succ⟩
    have hd1' : 1 ≤ d + 1 := by omega
    have hdg' : d + 1 ≤ g := by omega
    have hpar_eq := eq_bfsParent hg hd1' hdg' hy_succ (by simpa using hu) huy
    change layerStepFun hg hd1 hdg v σ y ≠ c
    simp only [layerStepFun, hy_succ, ↓reduceDIte]
    have hbest_eq :
        bestChildrenChoice hg hd1 hdg v σ (bfsParent hg hd1' hdg' hy_succ)
          (by simpa using (bfsParent_spec hg hd1' hdg' hy_succ).1)
          ⟨y, mem_bfsChildren.mpr ⟨(bfsParent_spec hg hd1' hdg' hy_succ).2, hy_succ⟩⟩ =
        bestChildrenChoice hg hd1 hdg v σ u hu ⟨y, hy_ch⟩ := by
      congr 1
      · exact hpar_eq.symm
      · exact proof_irrel_heq _ _
      · exact (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hpar_eq])).mpr rfl
    rw [hbest_eq]; exact hc.2 ⟨y, hy_ch⟩

private lemma layerStep_many_short_children [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {Δ k g d : ℕ} (hε0 : 0 < ε) (hgood :
      ∀ (L : Fin Δ → Finset (Fin k)), (∀ i : Fin Δ, (L i).Nonempty) →
        (Nat.card {i : Fin Δ | ((L i).card : ℝ) ≤ 5 / ε} : ℝ) ≤ ε * (k : ℝ) / 5 →
        ∃ φ : Fin Δ → Fin k, (∀ i : Fin Δ, φ i ∈ L i) ∧
          (Δ : ℝ) ^ (ε / 2) ≤ ((Finset.univ \ Finset.univ.image φ).card : ℝ))
    (hΔ_pow : 5 / ε < (Δ : ℝ) ^ (ε / 2)) (hk_big : 5 / ε < (k : ℝ))
    (hdeg : ∀ w : V, G.degree w ≤ Δ)
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hd1 : 1 ≤ d) (hdg : d < g)
    (v : V) (σ : G.Coloring (Fin k)) {u : V} (hu : u ∈ bfsLayer G v d)
    (hshort_u : (availCountK G k (layerStep hg hd1 hdg v σ) u : ℝ) ≤ 5 / ε) :
    Nat.floor (ε * (k : ℝ) / 5) ≤
      ((bfsChildren G v d u).filter fun w ↦ (availCountK G k σ w : ℝ) ≤ 5 / ε).card := by
  classical
  set s := Nat.floor (ε * (k : ℝ) / 5)
  by_contra hlt; push Not at hlt
  let C := bfsChildren G v d u
  have hm_lt : C.card + 1 ≤ Δ :=
    (card_bfsChildren_le_pred_degree hg hd1 (le_of_lt hdg) hu).trans (hdeg u)
  have hΔpos : 0 < Δ := by omega
  have hkpos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, Nat.cast_zero] at hk_big; linarith [div_pos (by norm_num : (0 : ℝ) < 5) hε0]
  let e : Fin C.card ≃ C := C.equivFin.symm
  let pCol : Fin k := σ (bfsParent hg hd1 (le_of_lt hdg) hu)
  let L : Fin Δ → Finset (Fin k) := fun j ↦
    if j.1 = 0 then {pCol}
    else if hj : j.1 - 1 < C.card then availColorsK G k σ (e ⟨j.1 - 1, hj⟩).1
    else Finset.univ
  have hL_ne : ∀ j : Fin Δ, (L j).Nonempty := fun j ↦ by
    dsimp only [L]; split_ifs with h0 hj
    · exact Finset.singleton_nonempty pCol
    · exact ⟨σ (e ⟨j.1 - 1, hj⟩).1, mem_availColorsK.mpr fun _ hzw ↦ (σ.valid hzw).symm⟩
    · exact ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
  let S_L : Finset (Fin Δ) := Finset.univ.filter fun j : Fin Δ ↦ ((L j).card : ℝ) ≤ 5 / ε
  let S_C : Finset V := C.filter fun w ↦ (availCountK G k σ w : ℝ) ≤ 5 / ε
  have hSC_lt : S_C.card < s := hlt
  have hpos_lt : ∀ j ∈ S_L.erase ⟨0, hΔpos⟩, j.1 - 1 < C.card := fun j hj ↦ by
    have hne0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    have hj_short : ((L j).card : ℝ) ≤ 5 / ε := (mem_filter.mp (Finset.mem_erase.mp hj).2).2
    by_contra hge
    have hcard : (L j).card = k := by
      rw [show L j = Finset.univ by simp [L, hne0, hge], Finset.card_univ, Fintype.card_fin]
    rw [hcard] at hj_short; linarith
  have herase_le : (S_L.erase ⟨0, hΔpos⟩).card ≤ S_C.card := by
    refine Finset.card_le_card_of_injOn
      (fun j : Fin Δ ↦ if hj : j.1 - 1 < C.card then (e ⟨j.1 - 1, hj⟩).1 else u) ?_ ?_
    · intro j hj
      have hj' : j ∈ S_L.erase ⟨0, hΔpos⟩ := Finset.mem_coe.mp hj
      have hltC := hpos_lt j hj'
      have hne0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj').1 (Fin.ext h0)
      have hLj : L j = availColorsK G k σ (e ⟨j.1 - 1, hltC⟩).1 := by simp [L, hne0, hltC]
      simp only [hltC, ↓reduceDIte, Finset.mem_coe, S_C, mem_filter]
      exact ⟨(e ⟨j.1 - 1, hltC⟩).2,
        by rw [availCountK_def, ← hLj]; exact (mem_filter.mp (Finset.mem_erase.mp hj').2).2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁' : j₁ ∈ S_L.erase ⟨0, hΔpos⟩ := Finset.mem_coe.mp hj₁
      have hj₂' : j₂ ∈ S_L.erase ⟨0, hΔpos⟩ := Finset.mem_coe.mp hj₂
      have hne₁ : j₁.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj₁').1 (Fin.ext h0)
      have hne₂ : j₂.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj₂').1 (Fin.ext h0)
      simp only [hpos_lt j₁ hj₁', hpos_lt j₂ hj₂', ↓reduceDIte] at heq
      have hsub : j₁.1 - 1 = j₂.1 - 1 := congrArg Fin.val (e.injective (Subtype.ext heq))
      exact Fin.ext (by omega)
  have hshort_card : Nat.card {j : Fin Δ | ((L j).card : ℝ) ≤ 5 / ε} ≤ S_C.card + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : S_L ⊆ insert ⟨0, hΔpos⟩ (S_L.erase ⟨0, hΔpos⟩) := fun j hj ↦ by
      by_cases h0 : j = ⟨0, hΔpos⟩
      · exact Finset.mem_insert.mpr (Or.inl h0)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h0, hj⟩))
    exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans
      (Nat.add_le_add_right herase_le 1)
  have hshort_real : (Nat.card {j : Fin Δ | ((L j).card : ℝ) ≤ 5 / ε} : ℝ) ≤ ε * (k : ℝ) / 5 := by
    have hle_s : Nat.card {j : Fin Δ | ((L j).card : ℝ) ≤ 5 / ε} ≤ s := by omega
    exact (by exact_mod_cast hle_s : (_ : ℝ) ≤ (s : ℝ)).trans (Nat.floor_le (by positivity))
  obtain ⟨φ, hφ_mem, hφ_card⟩ := hgood L hL_ne hshort_real
  have hφ0 : φ ⟨0, hΔpos⟩ = pCol := by simpa [L] using hφ_mem ⟨0, hΔpos⟩
  let f : C → Fin k := fun w ↦ φ ⟨(e.symm w).1 + 1, by have := (e.symm w).isLt; omega⟩
  have hf_mem : ∀ w : C, f w ∈ availColorsK G k σ w.1 := fun w ↦ by
    have hlt' : (e.symm w).1 < C.card := (e.symm w).isLt
    have h1 := hφ_mem ⟨(e.symm w).1 + 1, by omega⟩
    dsimp only [L] at h1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hlt',
      ↓reduceDIte] at h1
    have hfin : (⟨(e.symm w).1, hlt'⟩ : Fin C.card) = e.symm w := Fin.eta _ _
    rw [hfin, Equiv.apply_symm_apply] at h1
    exact h1
  have hsub_av : Finset.univ \ Finset.univ.image φ ⊆ availAfterChildren pCol f := fun c hc ↦ by
    rw [Finset.mem_sdiff, Finset.mem_image] at hc; rw [mem_availAfterChildren]
    exact ⟨fun heq ↦ hc.2 ⟨⟨0, hΔpos⟩, mem_univ _, hφ0.trans heq.symm⟩,
      fun w heq ↦ hc.2 ⟨⟨(e.symm w).1 + 1, by have := (e.symm w).isLt; omega⟩, mem_univ _, heq⟩⟩
  have hcard_le : ((Finset.univ \ Finset.univ.image φ).card : ℝ) ≤
      (availCountK G k (layerStep hg hd1 hdg v σ) u : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_av).trans
      (layerStep_availCountK_ge hg hd1 hdg v σ hu f hf_mem)
  linarith

private noncomputable def iterRecolor [Fintype V] {G : SimpleGraph V} {k g : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (v : V) (σ₀ : G.Coloring (Fin k)) :
    ℕ → G.Coloring (Fin k)
  | 0 => σ₀
  | j + 1 =>
    if hj : j + 1 < g then
      layerStep hg (by omega : 1 ≤ g - (j + 1)) (by omega : g - (j + 1) < g) v
        (iterRecolor hg v σ₀ j)
    else iterRecolor hg v σ₀ j

private lemma iterRecolor_sameCluster [Fintype V] {G : SimpleGraph V} {k g : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (v : V) (σ₀ : G.Coloring (Fin k)) :
    ∀ j : ℕ, SameCluster G k 1 σ₀ (iterRecolor hg v σ₀ j)
  | 0 => sameCluster_refl σ₀
  | j + 1 => by
    simp only [iterRecolor]; split_ifs with hj
    · exact sameCluster_trans (iterRecolor_sameCluster hg v σ₀ j) (layerStep_sameCluster hg _ _ v _)
    · exact iterRecolor_sameCluster hg v σ₀ j

private lemma iterRecolor_eq_outside_bfsBall [Fintype V] {G : SimpleGraph V} {k g : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (v : V) (σ₀ : G.Coloring (Fin k)) :
    ∀ j : ℕ, ∀ w : V, w ∉ bfsBall G v g → iterRecolor hg v σ₀ j w = σ₀ w
  | 0, _, _ => rfl
  | j + 1, w, hw => by
    simp only [iterRecolor]; split_ifs with hj
    · have hw_not : w ∉ bfsLayer G v (g - (j + 1) + 1) := fun hmem ↦ by
        rw [mem_bfsLayer] at hmem; apply hw; rw [mem_bfsBall, hmem]
        exact_mod_cast (show g - (j + 1) + 1 ≤ g by omega)
      rw [layerStep_eq_of_notMem hg _ _ v _ hw_not]
      exact iterRecolor_eq_outside_bfsBall hg v σ₀ j w hw
    · exact iterRecolor_eq_outside_bfsBall hg v σ₀ j w hw

private lemma isLoose_and_isThawed_of_iterRecolor [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k Δ g : ℕ} (hΔ : 2 ≤ Δ) (hg2 : 2 ≤ g)
    (hdeg : ∀ u : V, G.degree u ≤ Δ) (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth)
    (v : V) (σ₀ : G.Coloring (Fin k))
    (hge : ∀ r : V, G.Adj v r → 2 ≤ availCountK G k (iterRecolor hg v σ₀ (g - 1)) r) :
    IsLoose G k (3 * Δ ^ g) v σ₀ ∧ IsThawed G k 1 v σ₀ := by
  classical
  have h4 : (4 : ℕ∞) ≤ ((2 * g + 2 : ℕ) : ℕ∞) := by exact_mod_cast (show 4 ≤ 2 * g + 2 by omega)
  have htf : G.CliqueFree 3 := cliqueFree_three_of_four_le_egirth (h4.trans hg)
  let τ := iterRecolor hg v σ₀ (g - 1)
  obtain ⟨hloose_τ, hthawed_τ⟩ :=
    isLoose_and_isThawed_of_forall_neighbor_availCountK_ge_two G htf v τ hge
  have hsc : SameCluster G k 1 σ₀ τ := iterRecolor_sameCluster hg v σ₀ (g - 1)
  have hdist0 : hammingDist (σ₀ : V → Fin k) (τ : V → Fin k) ≤ (bfsBall G v g).card := by
    rw [hammingDist]
    refine Finset.card_le_card fun w hw ↦ by_contra fun hnot ↦
      (mem_filter.mp hw).2 (iterRecolor_eq_outside_bfsBall hg v σ₀ (g - 1) w hnot).symm
  have hball := card_bfsBall_le G hΔ hdeg v g
  have hdeg_le_pow : G.degree v + 1 ≤ Δ ^ g :=
    (Nat.add_le_add_right (hdeg v) 1).trans
      ((show Δ + 1 ≤ Δ ^ 2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) hg2))
  refine ⟨isLoose_iff.mpr fun j ↦ ?_, isThawed_iff.mpr fun j ↦ ?_⟩
  · obtain ⟨σ, hd, hσ⟩ := isLoose_iff.mp hloose_τ j
    have := hammingDist_triangle (σ₀ : V → Fin k) (τ : V → Fin k) (σ : V → Fin k)
    exact ⟨σ, by omega, hσ⟩
  · obtain ⟨σ, hsc', hσ⟩ := isThawed_iff.mp hthawed_τ j
    exact ⟨σ, sameCluster_trans hsc hsc', hσ⟩

end LayerRecoloring

/-! ### Tree Padding and Percolation Reduction -/

section TreePercolationReduction

variable {V : Type*}

private noncomputable def childMap [Fintype V] (G : SimpleGraph V) (v : V) (D m : ℕ) (u : V) :
    Fin D → Option V := by
  classical
  let C := bfsChildren G v m u
  exact fun c ↦ if hc : c.1 < C.card then some (C.equivFin.symm ⟨c.1, hc⟩).1 else none

private lemma childMap_mem_bfsChildren [Fintype V] {G : SimpleGraph V} {v : V} {D m : ℕ}
    {u w : V} {c : Fin D} (h : childMap G v D m u c = some w) : w ∈ bfsChildren G v m u := by
  classical
  simp only [childMap] at h; split_ifs at h with hc
  cases h; exact ((bfsChildren G v m u).equivFin.symm ⟨c.1, hc⟩).2

private lemma childMap_inj [Fintype V] {G : SimpleGraph V} {v : V} {D m : ℕ} {u w : V}
    {c₁ c₂ : Fin D} (h₁ : childMap G v D m u c₁ = some w)
    (h₂ : childMap G v D m u c₂ = some w) : c₁ = c₂ := by
  classical
  simp only [childMap] at h₁ h₂
  split_ifs at h₁ with hc₁; split_ifs at h₂ with hc₂
  have hval : ((bfsChildren G v m u).equivFin.symm ⟨c₁.1, hc₁⟩ : bfsChildren G v m u) =
      (bfsChildren G v m u).equivFin.symm ⟨c₂.1, hc₂⟩ :=
    Subtype.ext (Option.some.inj (h₁.trans h₂.symm))
  have hfin := ((bfsChildren G v m u).equivFin.symm).injective hval
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

private lemma exists_childMap_eq_some [Fintype V] {G : SimpleGraph V} {v : V} {D m : ℕ} {u w : V}
    (hcard : (bfsChildren G v m u).card ≤ D) (hw : w ∈ bfsChildren G v m u) :
    ∃ c : Fin D, childMap G v D m u c = some w := by
  classical
  let idx := (bfsChildren G v m u).equivFin ⟨w, hw⟩
  exact ⟨⟨idx.1, lt_of_lt_of_le idx.isLt hcard⟩, by simp [childMap, idx.isLt, idx]⟩

private noncomputable def treeNode [Fintype V] (G : SimpleGraph V) (v : V) (D : ℕ) :
    ℕ → (j : ℕ) → Option V → (Fin j → Fin D) → Option V
  | _, 0, cur, _ => cur
  | _, _ + 1, none, _ => none
  | m, j + 1, some u, p => treeNode G v D (m + 1) j (childMap G v D m u (p 0)) (Fin.tail p)

private lemma treeNode_none [Fintype V] (G : SimpleGraph V) (v : V) (D : ℕ) :
    ∀ (m j : ℕ) (p : Fin j → Fin D), treeNode G v D m j none p = none
  | _, 0, _ => rfl
  | _, _ + 1, _ => rfl

private lemma treeNode_mem_bfsLayer [Fintype V] {G : SimpleGraph V} {v : V} {D : ℕ} :
    ∀ {j m : ℕ} {u w : V} {p : Fin j → Fin D},
      u ∈ bfsLayer G v m → treeNode G v D m j (some u) p = some w → w ∈ bfsLayer G v (m + j)
  | 0, _, _, _, _, hu, h => by simp only [treeNode, Option.some.injEq] at h; simpa [h] using hu
  | j + 1, m, u, _, p, _, h => by
    simp only [treeNode] at h
    cases hc : childMap G v D m u (p 0) with
    | none => rw [hc, treeNode_none] at h; cases h
    | some u' =>
      rw [hc] at h
      have hu' := (mem_bfsChildren.mp (childMap_mem_bfsChildren hc)).2
      simpa only [show (m + 1) + j = m + (j + 1) by omega] using treeNode_mem_bfsLayer hu' h

private lemma treeNode_unique_path [Fintype V] {G : SimpleGraph V} {g : ℕ}
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) {v : V} {D : ℕ} :
    ∀ {j m : ℕ} {u₁ u₂ w : V} {p₁ p₂ : Fin j → Fin D},
      m + j ≤ g → u₁ ∈ bfsLayer G v m → u₂ ∈ bfsLayer G v m →
      treeNode G v D m j (some u₁) p₁ = some w →
      treeNode G v D m j (some u₂) p₂ = some w →
      u₁ = u₂ ∧ p₁ = p₂
  | 0, _, _, _, _, _, _, _, _, _, h₁, h₂ => by
    simp only [treeNode, Option.some.injEq] at h₁ h₂
    exact ⟨h₁.trans h₂.symm, funext fun i ↦ Fin.elim0 i⟩
  | j + 1, m, u₁, u₂, _, p₁, p₂, hmg, hu₁, hu₂, h₁, h₂ => by
    simp only [treeNode] at h₁ h₂
    cases hc₁ : childMap G v D m u₁ (p₁ 0) with
    | none => rw [hc₁, treeNode_none] at h₁; cases h₁
    | some x₁ =>
      cases hc₂ : childMap G v D m u₂ (p₂ 0) with
      | none => rw [hc₂, treeNode_none] at h₂; cases h₂
      | some x₂ =>
        rw [hc₁] at h₁; rw [hc₂] at h₂
        have hx₁ := mem_bfsChildren.mp (childMap_mem_bfsChildren hc₁)
        have hx₂ := mem_bfsChildren.mp (childMap_mem_bfsChildren hc₂)
        obtain ⟨rfl, htail⟩ :=
          treeNode_unique_path hg (by omega : (m + 1) + j ≤ g) hx₁.2 hx₂.2 h₁ h₂
        have hu_eq : u₁ = u₂ := by
          obtain ⟨_, _, huniq⟩ := existsUnique_parent_bfsLayer hg (by omega : m + 1 ≤ g) hx₁.2
          exact (huniq u₁ ⟨hu₁, hx₁.1⟩).trans (huniq u₂ ⟨hu₂, hx₂.1⟩).symm
        subst hu_eq
        exact ⟨rfl, funext fun i ↦ Fin.cases (childMap_inj hc₁ hc₂) (fun i' ↦ congrFun htail i') i⟩

private noncomputable def leafShortInd [Fintype V] (G : SimpleGraph V) (k : ℕ) (ε : ℝ)
    (v : V) (D f : ℕ) (r : V) (p : Fin f → Fin D) (σ : V → Fin k) : ℝ :=
  match treeNode G v D 1 f (some r) p with
  | none => 0
  | some w => if (availCountK G k σ w : ℝ) ≤ 5 / ε then 1 else 0

private lemma upwardActive_of_iterRecolor_short [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε : ℝ} {Δ k g : ℕ} (hε0 : 0 < ε) (hΔ2 : 2 ≤ Δ)
    (hgood :
      ∀ (L : Fin Δ → Finset (Fin k)), (∀ i : Fin Δ, (L i).Nonempty) →
        (Nat.card {i : Fin Δ | ((L i).card : ℝ) ≤ 5 / ε} : ℝ) ≤ ε * (k : ℝ) / 5 →
        ∃ φ : Fin Δ → Fin k, (∀ i : Fin Δ, φ i ∈ L i) ∧
          (Δ : ℝ) ^ (ε / 2) ≤ ((Finset.univ \ Finset.univ.image φ).card : ℝ))
    (hΔ_pow : 5 / ε < (Δ : ℝ) ^ (ε / 2)) (hk_big : 5 / ε < (k : ℝ))
    (hdeg : ∀ w : V, G.degree w ≤ Δ)
    (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (v : V) (σ₀ : G.Coloring (Fin k)) :
    ∀ (j : ℕ), j < g → ∀ u : V, u ∈ bfsLayer G v (g - j) →
      (availCountK G k (iterRecolor hg v σ₀ j) u : ℝ) ≤ 5 / ε →
      upwardActive (Δ - 1) (Nat.floor (ε * (k : ℝ) / 5)) j
        (fun p ↦ match treeNode G v (Δ - 1) (g - j) j (some u) p with
          | none => false
          | some w => decide ((availCountK G k σ₀ w : ℝ) ≤ 5 / ε)) = true
  | 0, _, _, _, hshort => by
    simp only [upwardActive_zero, treeNode, iterRecolor] at hshort ⊢; exact decide_eq_true hshort
  | j + 1, hjg, u, hu, hshort => by
    classical
    rw [show iterRecolor hg v σ₀ (j + 1) =
      layerStep hg (by omega : 1 ≤ g - (j + 1)) (by omega : g - (j + 1) < g) v
        (iterRecolor hg v σ₀ j) by simp [iterRecolor, hjg]] at hshort
    have hmany := layerStep_many_short_children hε0 hgood hΔ_pow hk_big hdeg hg
      (by omega : 1 ≤ g - (j + 1)) (by omega : g - (j + 1) < g) v (iterRecolor hg v σ₀ j) hu hshort
    have hch_card : (bfsChildren G v (g - (j + 1)) u).card ≤ Δ - 1 := by
      have := card_bfsChildren_le_pred_degree hg (by omega : 1 ≤ g - (j + 1))
        (by omega : g - (j + 1) ≤ g) hu
      have := hdeg u; omega
    rw [upwardActive_succ, decide_eq_true_eq]
    let S := (bfsChildren G v (g - (j + 1)) u).filter
      fun w ↦ (availCountK G k (iterRecolor hg v σ₀ j) w : ℝ) ≤ 5 / ε
    refine hmany.trans ?_
    have hmap : ∀ w ∈ S, ∃ c : Fin (Δ - 1), childMap G v (Δ - 1) (g - (j + 1)) u c = some w :=
      fun w hw ↦ exists_childMap_eq_some hch_card (mem_filter.mp hw).1
    refine Finset.card_le_card_of_injOn
      (fun w ↦ if hw : w ∈ S then (hmap w hw).choose else ⟨0, by omega⟩) ?_ ?_
    · intro w hw
      have hwS : w ∈ S := Finset.mem_coe.mp hw
      simp only [hwS, ↓reduceDIte, Finset.mem_coe, mem_filter, mem_univ, true_and]
      set c := (hmap w hwS).choose
      have hc : childMap G v (Δ - 1) (g - (j + 1)) u c = some w := (hmap w hwS).choose_spec
      have hw_lay : w ∈ bfsLayer G v (g - j) := by
        simpa [show g - (j + 1) + 1 = g - j by omega] using
          (mem_bfsChildren.mp (mem_filter.mp hwS).1).2
      have hih := upwardActive_of_iterRecolor_short hε0 hΔ2 hgood hΔ_pow hk_big hdeg hg v σ₀ j
        (by omega) w hw_lay (mem_filter.mp hwS).2
      have hfun_eq :
          (fun p ↦ match treeNode G v (Δ - 1) (g - (j + 1)) (j + 1) (some u) (Fin.cons c p) with
            | none => false
            | some x => decide ((availCountK G k σ₀ x : ℝ) ≤ 5 / ε)) =
          (fun p ↦ match treeNode G v (Δ - 1) (g - j) j (some w) p with
            | none => false
            | some x => decide ((availCountK G k σ₀ x : ℝ) ≤ 5 / ε)) := by
        funext p; simp only [treeNode, Fin.cons_zero, Fin.tail_cons, hc,
          show g - (j + 1) + 1 = g - j by omega]
      rwa [hfun_eq]
    · intro w₁ hw₁ w₂ hw₂ heq
      have hw₁S : w₁ ∈ S := Finset.mem_coe.mp hw₁; have hw₂S : w₂ ∈ S := Finset.mem_coe.mp hw₂
      simp only [hw₁S, hw₂S, ↓reduceDIte] at heq
      have h1 := (hmap w₁ hw₁S).choose_spec; rw [heq] at h1
      exact Option.some.inj (h1.symm.trans (hmap w₂ hw₂S).choose_spec)

private lemma leafShortInd_bernoulliDominated [Fintype V] {G : SimpleGraph V} {k g D : ℕ}
    {ε p : ℝ} (hp : 0 ≤ p) (hg : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth) (hg2 : 2 ≤ g)
    (v r : V) (hr : r ∈ bfsLayer G v 1)
    (hdom : IsBernoulliDominated (uniformKColoringMeasure G k)
      (fun (w : bfsLayer G v g) (σ : V → Fin k) ↦
        if (availCountK G k σ w.1 : ℝ) ≤ 5 / ε then (1 : ℝ) else 0) p) :
    IsBernoulliDominated (uniformKColoringMeasure G k)
      (leafShortInd G k ε v D (g - 1) r) p := by
  classical
  rw [isBernoulliDominated_iff] at hdom ⊢; intro J
  by_cases hnone : ∃ a ∈ J, treeNode G v D 1 (g - 1) (some r) a = none
  · obtain ⟨a₀, ha₀, hnone₀⟩ := hnone
    have hzero : (∏ a ∈ J, leafShortInd G k ε v D (g - 1) r a) = fun _ ↦ 0 := by
      ext σ; rw [Finset.prod_apply]
      exact Finset.prod_eq_zero ha₀ (by simp [leafShortInd, hnone₀])
    rw [hzero, integral_zero]; exact pow_nonneg hp J.card
  · push Not at hnone
    have hmem_lay : ∀ a : J, ∃ w : bfsLayer G v g,
        treeNode G v D 1 (g - 1) (some r) a.1 = some w.1 := fun a ↦ by
      cases hval : treeNode G v D 1 (g - 1) (some r) a.1 with
      | none => exact (hnone a.1 a.2 hval).elim
      | some w =>
        have hw := treeNode_mem_bfsLayer hr hval
        rw [show 1 + (g - 1) = g by omega] at hw; exact ⟨⟨w, hw⟩, rfl⟩
    let φ : J → bfsLayer G v g := fun a ↦ (hmem_lay a).choose
    have hφ_spec : ∀ a : J, treeNode G v D 1 (g - 1) (some r) a.1 = some (φ a).1 :=
      fun a ↦ (hmem_lay a).choose_spec
    have hφ_inj : Function.Injective φ := fun a₁ a₂ heq ↦ by
      have h1 := hφ_spec a₁; rw [heq] at h1
      exact Subtype.ext
        (treeNode_unique_path hg (by omega : 1 + (g - 1) ≤ g) hr hr h1 (hφ_spec a₂)).2
    let J' : Finset (bfsLayer G v g) := Finset.univ.image φ
    have hJ'_card : J'.card = J.card := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe]
    have hprod_eq : (∏ a ∈ J, leafShortInd G k ε v D (g - 1) r a) =
        ∏ w ∈ J', fun σ : V → Fin k ↦
          if (availCountK G k σ w.1 : ℝ) ≤ 5 / ε then (1 : ℝ) else 0 := by
      ext σ; simp only [Finset.prod_apply, J']
      rw [Finset.prod_image (fun x _ y _ h ↦ hφ_inj h), ← Finset.prod_coe_sort J]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      dsimp only [leafShortInd]; rw [hφ_spec a]
    rw [hprod_eq, ← hJ'_card]; exact hdom J'

end TreePercolationReduction

/-! ### Analytic Parameter Thresholds and Theorem 2.8 (`thm:girth-thawed`) -/

section AnalyticAndMainTheorem

private lemma lower_bound_of_le_mul_log_aux {Δ k M α : ℝ} (hΔ : 1 ≤ Δ) (hk : 1 < k)
    (hM : 1 ≤ M) (hα1 : α < 1) (hΔk : Δ ≤ k * Real.log k)
    (hbig : (2 * M ^ (1 + (1 - α) / 2) / (1 - α)) ^ (2 / (1 - α)) < Δ) : M * Δ ^ α ≤ k := by
  by_contra hlt; push Not at hlt
  have hΔpos : 0 < Δ := by linarith
  have hMpos : 0 < M := by linarith
  have hMΔ : M * Δ ^ α ≤ M * Δ :=
    mul_le_mul_of_nonneg_left (by simpa using Real.rpow_le_rpow_of_exponent_le hΔ hα1.le) hMpos.le
  have hlog_pow : Real.log (M * Δ) ≤ (M * Δ) ^ ((1 - α) / 2) / ((1 - α) / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (mul_pos hMpos hΔpos) ((1 - α) / 2))
    rw [Real.log_rpow (mul_pos hMpos hΔpos)] at h1
    exact (le_div_iff₀' (by linarith)).mpr (by linarith)
  have h2 : Δ ≤ (2 * M ^ (1 + (1 - α) / 2) / (1 - α)) * Δ ^ (α + (1 - α) / 2) := by
    refine (hΔk.trans <| (mul_le_mul hlt.le (Real.log_le_log (by linarith) (hlt.le.trans hMΔ))
      (Real.log_pos hk).le (mul_nonneg hMpos.le (Real.rpow_nonneg hΔpos.le _))).trans <|
      mul_le_mul_of_nonneg_left hlog_pow
        (mul_nonneg hMpos.le (Real.rpow_nonneg hΔpos.le _))).trans_eq ?_
    rw [Real.mul_rpow hMpos.le hΔpos.le,
      show M ^ (1 + (1 - α) / 2) = M * M ^ ((1 - α) / 2) by
        rw [Real.rpow_add hMpos, Real.rpow_one], Real.rpow_add hΔpos]
    field_simp [(show 1 - α ≠ 0 by linarith)]
  have h3 : Δ ^ ((1 - α) / 2) ≤ 2 * M ^ (1 + (1 - α) / 2) / (1 - α) := by
    have : Δ ^ ((1 - α) / 2) * Δ ^ (α + (1 - α) / 2) = Δ := by
      rw [← Real.rpow_add hΔpos, show (1 - α) / 2 + (α + (1 - α) / 2) = 1 by ring, Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hΔpos (α + (1 - α) / 2)]
  have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hΔpos.le _) h3 (by positivity : 0 ≤ 2 / (1 - α))
  rw [← Real.rpow_mul hΔpos.le,
    show (1 - α) / 2 * (2 / (1 - α)) = 1 by field_simp [(show 1 - α ≠ 0 by linarith)],
    Real.rpow_one] at h4
  exact absurd h4 (not_le.mpr hbig)

private lemma log_three_le_two : Real.log 3 ≤ 2 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsq : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
  rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) (by rw [hsq]; nlinarith)

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private lemma three_mul_log_le_rpow_four_fifths {x : ℝ} (hx : (200 : ℝ) ≤ x) :
    3 * Real.log x ≤ x ^ (4 / 5 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have hlog : Real.log x ≤ (5 / 2 : ℝ) * x ^ (2 / 5 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (2 / 5))
    rw [Real.log_rpow hxpos] at h1; linarith
  have hx25 : (8 : ℝ) ≤ x ^ (2 / 5 : ℝ) := by
    have hsq : ((8 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) = (8 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hle200 : (8 : ℝ) ^ (5 / 2 : ℝ) ≤ 200 := by
      have : ((8 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) ≤ (200 : ℝ) ^ (2 : ℕ) := by rw [hsq]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) (5 / 2)]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) (hle200.trans hx)
      (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rwa [← Real.rpow_mul (by norm_num), show (5 / 2 : ℝ) * (2 / 5) = 1 by norm_num,
      Real.rpow_one] at hpow
  have hmul : x ^ (2 / 5 : ℝ) * x ^ (2 / 5 : ℝ) = x ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_add hxpos]; congr 1; norm_num
  nlinarith [Real.rpow_pos_of_pos hxpos (2 / 5)]

private lemma high_girth_depth_bounds {Δ s n : ℕ} (hΔpos : (0 : ℝ) < (Δ : ℝ))
    (hs_pos : (0 : ℝ) < (s : ℝ)) (hlog_s_ge : (4 / 5 : ℝ) * Real.log (Δ : ℝ) ≤ Real.log (s : ℝ))
    (hlog_s_ge4 : (4 : ℝ) ≤ Real.log (s : ℝ)) (hlog_Δ_nn : 0 ≤ Real.log (Δ : ℝ))
    (hn3 : 3 ≤ n) (hll_ge30 : (30 : ℝ) ≤ Real.log (Real.log (n : ℝ)))
    (hlogn_ten : 3 * (Δ : ℝ) ^ (10 : ℕ) ≤ Real.log (n : ℝ))
    (hlogn_eig : (27 * (Δ : ℝ) ^ (2 : ℕ)) ^ (8 : ℕ) ≤ Real.log (n : ℝ)) :
    let f := max 9 (Nat.ceil ((3 / 2 : ℝ) * Real.log (3 * Real.log (n : ℝ)) / Real.log (s : ℝ)))
    let g := f + 1
    ((2 * g + 2 : ℕ) : ℝ) ≤ Real.log (Real.log (n : ℝ)) ∧
    3 * Δ ^ g ≤ Nat.ceil ((Real.log (n : ℝ)) ^ 2) ∧
    Real.exp (-((s : ℝ) ^ ((2 * f + 2) / 3))) ≤ 1 / (n : ℝ) ^ 3 := by
  intro f g
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_gt1 : (1 : ℝ) < Real.log (n : ℝ) := by
    have hlog3 : (0 : ℝ) < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num)
      (one_le_log_three.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn3)))
    have h1 : Real.exp 30 ≤ Real.log (n : ℝ) := by
      rw [← Real.exp_log hlog3]; exact Real.exp_le_exp.mpr hll_ge30
    linarith [Real.add_one_le_exp (30 : ℝ)]
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog3log_pos : 0 < Real.log (3 * Real.log (n : ℝ)) := Real.log_pos (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rcases max_cases 9
        (Nat.ceil ((3 / 2 : ℝ) * Real.log (3 * Real.log (n : ℝ)) / Real.log (s : ℝ))) with
      ⟨hf_eq, _⟩ | ⟨hf_eq, _⟩
    · have : 2 * g + 2 = 22 := by dsimp [g]; omega
      rw [this]; push_cast; linarith
    · have hf_lt :
          (f : ℝ) < (3 / 2 : ℝ) * Real.log (3 * Real.log (n : ℝ)) / Real.log (s : ℝ) + 1 := by
        dsimp only [f]; rw [hf_eq]; exact Nat.ceil_lt_add_one (by positivity)
      have hdiv_le : (3 / 2 : ℝ) * Real.log (3 * Real.log (n : ℝ)) / Real.log (s : ℝ) ≤
          (3 / 8 : ℝ) * Real.log (3 * Real.log (n : ℝ)) := by
        have h1 := div_le_div_of_nonneg_left
          (by positivity : 0 ≤ (3 / 2 : ℝ) * Real.log (3 * Real.log (n : ℝ)))
          (by norm_num : (0 : ℝ) < 4) hlog_s_ge4
        linarith [show (3 / 2 : ℝ) * Real.log (3 * Real.log (n : ℝ)) / 4 =
          (3 / 8 : ℝ) * Real.log (3 * Real.log (n : ℝ)) by ring]
      have hlog_mul : Real.log (3 * Real.log (n : ℝ)) ≤ 2 + Real.log (Real.log (n : ℝ)) := by
        rw [Real.log_mul (by norm_num) hlogn_pos.ne']; linarith [log_three_le_two]
      have hcast : ((2 * g + 2 : ℕ) : ℝ) = 2 * (f : ℝ) + 4 := by dsimp [g]; push_cast; ring
      rw [hcast]; linarith
  · have hreal : (3 : ℝ) * (Δ : ℝ) ^ g ≤ (Real.log (n : ℝ)) ^ 2 := by
      rcases max_cases 9
          (Nat.ceil ((3 / 2 : ℝ) * Real.log (3 * Real.log (n : ℝ)) / Real.log (s : ℝ))) with
        ⟨hf_eq, _⟩ | ⟨hf_eq, _⟩
      · have hg10 : g = 10 := by dsimp [g]; omega
        rw [hg10]; nlinarith
      · have hg_le : (g : ℝ) ≤
            (3 / 2 : ℝ) * Real.log (3 * Real.log (n : ℝ)) / Real.log (s : ℝ) + 2 := by
          have hf_lt : (f : ℝ) <
              (3 / 2 : ℝ) * Real.log (3 * Real.log (n : ℝ)) / Real.log (s : ℝ) + 1 := by
            dsimp only [f]; rw [hf_eq]; exact Nat.ceil_lt_add_one (by positivity)
          dsimp [g]; push_cast; linarith
        have hratio : (3 / 2 : ℝ) * Real.log (Δ : ℝ) / Real.log (s : ℝ) ≤ 15 / 8 := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log (s : ℝ))]; linarith
        have hΔg_le : (Δ : ℝ) ^ g ≤ (Δ : ℝ) ^ (2 : ℕ) * (3 * Real.log (n : ℝ)) ^ (15 / 8 : ℝ) := by
          have h1 : (Δ : ℝ) ^ g = Real.exp ((g : ℝ) * Real.log (Δ : ℝ)) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log hΔpos, Real.rpow_natCast]
          have h2 : (g : ℝ) * Real.log (Δ : ℝ) ≤
              (2 : ℝ) * Real.log (Δ : ℝ) + (15 / 8 : ℝ) * Real.log (3 * Real.log (n : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_right hg_le hlog_Δ_nn
            have hterm : (3 / 2 : ℝ) * Real.log (3 * Real.log (n : ℝ)) / Real.log (s : ℝ) *
                Real.log (Δ : ℝ) = ((3 / 2 : ℝ) * Real.log (Δ : ℝ) / Real.log (s : ℝ)) *
                  Real.log (3 * Real.log (n : ℝ)) := by ring
            have hle' := mul_le_mul_of_nonneg_right hratio hlog3log_pos.le
            linarith
          rw [h1]; refine (Real.exp_le_exp.mpr h2).trans_eq ?_
          rw [Real.exp_add, mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hΔpos,
            mul_comm (15 / 8 : ℝ), Real.exp_mul,
            Real.exp_log (by positivity : 0 < 3 * Real.log (n : ℝ))]
          norm_cast
        have h3pow : (3 : ℝ) ^ (15 / 8 : ℝ) ≤ 9 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (15 / 8 : ℝ) ≤ 2)).trans_eq
            (by norm_num)
        have hroot : 27 * (Δ : ℝ) ^ (2 : ℕ) ≤ (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) := by
          have hpow := Real.rpow_le_rpow (by positivity) hlogn_eig (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
          simpa [show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num] using hpow
        have hmul_log : (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) * (Real.log (n : ℝ)) ^ (15 / 8 : ℝ) =
            (Real.log (n : ℝ)) ^ 2 := by
          rw [← Real.rpow_add hlogn_pos, show (1 / 8 : ℝ) + 15 / 8 = (2 : ℕ) by norm_num,
            Real.rpow_natCast]
        calc (3 : ℝ) * (Δ : ℝ) ^ g
            ≤ 3 * ((Δ : ℝ) ^ (2 : ℕ) * (3 * Real.log (n : ℝ)) ^ (15 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left hΔg_le (by norm_num)
          _ = 3 * (Δ : ℝ) ^ (2 : ℕ) * ((3 : ℝ) ^ (15 / 8 : ℝ) *
                (Real.log (n : ℝ)) ^ (15 / 8 : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) hlogn_pos.le]; ring
          _ ≤ 3 * (Δ : ℝ) ^ (2 : ℕ) * (9 * (Real.log (n : ℝ)) ^ (15 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h3pow (Real.rpow_nonneg hlogn_pos.le _)) (by positivity)
          _ = (27 * (Δ : ℝ) ^ (2 : ℕ)) * (Real.log (n : ℝ)) ^ (15 / 8 : ℝ) := by ring
          _ ≤ (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) * (Real.log (n : ℝ)) ^ (15 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hlogn_pos.le _)
          _ = (Real.log (n : ℝ)) ^ 2 := hmul_log
    have hcast : ((3 * Δ ^ g : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by push_cast; exact hreal
    exact_mod_cast hcast.trans (Nat.le_ceil _)
  · have h23 : (2 / 3 : ℝ) * (f : ℝ) ≤ (((2 * f + 2) / 3 : ℕ) : ℝ) := by
      have : (2 : ℝ) * (f : ℝ) ≤ 3 * (((2 * f + 2) / 3 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * f ≤ 3 * ((2 * f + 2) / 3) by omega)
      linarith
    have hf_ge : (3 / 2 : ℝ) * Real.log (3 * Real.log (n : ℝ)) / Real.log (s : ℝ) ≤ (f : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 9 _)
    have hlog_ge : Real.log (3 * Real.log (n : ℝ)) ≤
        (((2 * f + 2) / 3 : ℕ) : ℝ) * Real.log (s : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hf_ge (by linarith : 0 ≤ Real.log (s : ℝ))
      rw [div_mul_cancel₀ _ (by linarith : Real.log (s : ℝ) ≠ 0)] at hmul
      exact (by linarith : Real.log (3 * Real.log (n : ℝ)) ≤
        (2 / 3 : ℝ) * (f : ℝ) * Real.log (s : ℝ)).trans
        (mul_le_mul_of_nonneg_right h23 (by linarith))
    have hs_pow_ge : 3 * Real.log (n : ℝ) ≤ (s : ℝ) ^ ((2 * f + 2) / 3) := by
      have h1 := Real.exp_le_exp.mpr hlog_ge
      rwa [Real.exp_log (by positivity : 0 < 3 * Real.log (n : ℝ)),
        mul_comm (((2 * f + 2) / 3 : ℕ) : ℝ), Real.exp_mul, Real.exp_log hs_pos,
        Real.rpow_natCast] at h1
    refine (Real.exp_le_exp.mpr (by linarith : -((s : ℝ) ^ ((2 * f + 2) / 3)) ≤
      -(3 * Real.log (n : ℝ)))).trans_eq ?_
    rw [show -(3 * Real.log (n : ℝ)) = Real.log (n : ℝ) * (-3 : ℝ) by ring, Real.exp_mul,
      Real.exp_log hn_pos, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
      Real.rpow_natCast, one_div]

private lemma colorable_of_deg_add_one_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v : V, G.degree v + 1 ≤ k) : G.Colorable k := by
  obtain ⟨c, hc_mem, hc_adj⟩ := isListColorable_of_deg_lt_card
    (by simpa [Finset.card_range] using hdeg : ∀ v : V, G.degree v + 1 ≤ (Finset.range k).card)
  exact ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨c v, Finset.mem_range.mp (hc_mem v)⟩)
    fun huw heq ↦ hc_adj huw (congrArg Fin.val heq)⟩

private lemma availCountK_ge_k_sub_deg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (σ : V → Fin k) (v : V) :
    k - G.degree v ≤ availCountK G k σ v := by
  classical
  rw [availCountK_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : Finset.univ \ (G.neighborFinset v).image σ ⊆ availColorsK G k σ v := fun x hx ↦ by
    rw [Finset.mem_sdiff, Finset.mem_image] at hx; rw [mem_availColorsK]
    exact fun u huv heq ↦ hx.2 ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr huv, heq⟩
  calc k - (G.neighborFinset v).card
      ≤ (Finset.univ : Finset (Fin k)).card - ((G.neighborFinset v).image σ).card := by
        rw [Finset.card_univ, Fintype.card_fin]; exact Nat.sub_le_sub_left Finset.card_image_le k
    _ ≤ (Finset.univ \ (G.neighborFinset v).image σ).card := Finset.le_card_sdiff _ _
    _ ≤ (availColorsK G k σ v).card := Finset.card_le_card hsub

private lemma high_girth_small_deg_case {k Δ : ℕ} (hΔk : Δ + 2 ≤ k) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → (∀ u : V, G.degree u ≤ Δ) →
      ((Nat.ceil (Real.log (Real.log (Fintype.card V : ℝ))) : ℕ) : ℕ∞) ≤ G.egirth →
      G.Colorable k ∧
        1 - 1 / (Fintype.card V : ℝ) ≤
          (uniformKColoringMeasure G k).real
            {σ | ∃ τ : G.Coloring (Fin k), (τ : V → Fin k) = σ ∧
              ∀ v : V, IsLoose G k (Nat.ceil ((Real.log (Fintype.card V : ℝ)) ^ 2)) v τ ∧
                IsThawed G k 1 v τ} := by
  classical
  refine ⟨max 3 (max (Nat.ceil (Real.exp (Real.exp 4))) (Nat.ceil (Real.exp ((Δ : ℝ) + 1)))),
    fun {V} _ G _ hn hdeg hgirth ↦ ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hn3, hne4, hneΔ⟩ := hn
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) :=
    one_le_log_three.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
  have hlogn_ge_Δ : (Δ : ℝ) + 1 ≤ Real.log (Fintype.card V : ℝ) := by
    rw [← Real.log_exp ((Δ : ℝ) + 1)]
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast hneΔ))
  have h4_le_ll : (4 : ℝ) ≤ Real.log (Real.log (Fintype.card V : ℝ)) := by
    have h2 : Real.exp 4 ≤ Real.log (Fintype.card V : ℝ) := by
      rw [← Real.log_exp (Real.exp 4)]
      exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast hne4))
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) h2
  have h4_le_ceil : 4 ≤ Nat.ceil (Real.log (Real.log (Fintype.card V : ℝ))) := by
    exact_mod_cast h4_le_ll.trans (Nat.le_ceil _)
  have htf : G.CliqueFree 3 :=
    cliqueFree_three_of_four_le_egirth ((by exact_mod_cast h4_le_ceil : (4 : ℕ∞) ≤ _).trans hgirth)
  have hcol : G.Colorable k := colorable_of_deg_add_one_le G fun u ↦ by have := hdeg u; omega
  have hGpos : (0 : ℝ) < ((kColoringSet G k).card : ℝ) := by
    exact_mod_cast (kColoringSet_nonempty_iff.mpr hcol).card_pos
  have hΔ_le_ceil : Δ + 1 ≤ Nat.ceil ((Real.log (Fintype.card V : ℝ)) ^ 2) := by
    exact_mod_cast (by push_cast; nlinarith : ((Δ + 1 : ℕ) : ℝ) ≤ _).trans (Nat.le_ceil _)
  have hall : (kColoringSet G k).filter
      (fun σ ↦ ∃ τ : G.Coloring (Fin k), (τ : V → Fin k) = σ ∧
        ∀ v : V, IsLoose G k (Nat.ceil ((Real.log (Fintype.card V : ℝ)) ^ 2)) v τ ∧
          IsThawed G k 1 v τ) = kColoringSet G k := by
    rw [Finset.filter_eq_self]; intro σ hσ
    let τ : G.Coloring (Fin k) := (coloringEquivKColoringSet G k).symm ⟨σ, hσ⟩
    refine ⟨τ, funext fun w ↦ coloringEquivKColoringSet_symm_apply G k ⟨σ, hσ⟩ w, fun v ↦ ?_⟩
    have hge : ∀ u : V, G.Adj v u → 2 ≤ availCountK G k τ u := fun u _ ↦ by
      have := availCountK_ge_k_sub_deg G k τ u; have := hdeg u; omega
    obtain ⟨hloose, hthawed⟩ :=
      isLoose_and_isThawed_of_forall_neighbor_availCountK_ge_two G htf v τ hge
    exact ⟨hloose.mono ((Nat.add_le_add_right (hdeg v) 1).trans hΔ_le_ceil), hthawed⟩
  refine ⟨hcol, ?_⟩
  rw [uniformKColoringMeasure_real_setOf, hall, div_self hGpos.ne']
  linarith [show (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) by positivity]

private lemma high_girth_large_deg_single {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Δ k : ℕ}
    (hΔ3 : 3 ≤ Δ) (hΔ_exp5 : Real.exp 5 ≤ (Δ : ℝ)) (h5_lt_pow : 5 / ε < (Δ : ℝ) ^ (ε / 2))
    (hk_big : 5 / ε < (k : ℝ))
    (hs_ge_rpow : (Δ : ℝ) ^ (4 / 5 : ℝ) ≤ (Nat.floor (ε * (k : ℝ) / 5) : ℝ))
    (hs_logD : 3 * Real.log ((Δ - 1 : ℕ) : ℝ) ≤ (Nat.floor (ε * (k : ℝ) / 5) : ℝ))
    (hsp : 7 * ((5 / ε) / (Δ : ℝ) ^ (ε / 2)) * ((Δ - 1 : ℕ) : ℝ) ≤
      (Nat.floor (ε * (k : ℝ) / 5) : ℝ))
    (hshort_col : (Δ : ℝ) * (Nat.ceil (5 / ε) : ℝ) / (Δ : ℝ) ^ (ε / 2) ≤ ε * (k : ℝ) / 5)
    (hcc_col : (Δ : ℝ) ^ (ε / 2) ≤ (1 - ε / 5) * (k : ℝ) *
      Real.exp (-(1 + 1 / (Nat.ceil (5 / ε) : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))))
    (hgood : ∀ (L : Fin Δ → Finset (Fin k)), (∀ i : Fin Δ, (L i).Nonempty) →
      (Nat.card {i : Fin Δ | ((L i).card : ℝ) ≤ 5 / ε} : ℝ) ≤ ε * (k : ℝ) / 5 →
      ∃ φ : Fin Δ → Fin k, (∀ i : Fin Δ, φ i ∈ L i) ∧
        (Δ : ℝ) ^ (ε / 2) ≤ ((Finset.univ \ Finset.univ.image φ).card : ℝ))
    (hdom_G : G.CliqueFree 3 → ∀ {p : ℝ}, 0 ≤ p → ∀ {I : Set V}, G.IsIndepSet I →
      IsBernoulliDominated (uniformKColoringMeasure G k)
        (fun (w : I) (σ : V → Fin k) ↦
          if (availCountK G k σ w.1 : ℝ) ≤ p * (Δ : ℝ) ^ (ε / 2) then (1 : ℝ) else 0) p)
    (hn : max (max 16 Δ) (max (Nat.ceil (Real.exp (Real.exp 30)))
      (max (Nat.ceil (Real.exp (3 * (Δ : ℝ) ^ (10 : ℕ))))
        (Nat.ceil (Real.exp ((27 * (Δ : ℝ) ^ (2 : ℕ)) ^ (8 : ℕ)))))) ≤ Fintype.card V)
    (hdeg : ∀ u : V, G.degree u ≤ Δ)
    (hgirth : ((Nat.ceil (Real.log (Real.log (Fintype.card V : ℝ))) : ℕ) : ℕ∞) ≤ G.egirth) :
    G.Colorable k ∧
      1 - 1 / (Fintype.card V : ℝ) ≤
        (uniformKColoringMeasure G k).real
          {σ | ∃ τ : G.Coloring (Fin k), (τ : V → Fin k) = σ ∧
            ∀ v : V, IsLoose G k (Nat.ceil ((Real.log (Fintype.card V : ℝ)) ^ 2)) v τ ∧
              IsThawed G k 1 v τ} := by
  classical
  set n := Fintype.card V
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  let s : ℕ := Nat.floor (ε * (k : ℝ) / 5); let p : ℝ := (5 / ε) / (Δ : ℝ) ^ (ε / 2)
  let D : ℕ := Δ - 1
  have hp0 : 0 < p := div_pos (by positivity) (Real.rpow_pos_of_pos hΔpos _)
  have hp1 : p < 1 := (div_lt_one (Real.rpow_pos_of_pos hΔpos _)).mpr h5_lt_pow
  have hlog_Δ_ge5 : (5 : ℝ) ≤ Real.log (Δ : ℝ) := by
    rw [← Real.log_exp 5]; exact Real.log_le_log (Real.exp_pos 5) hΔ_exp5
  have hlog_s_ge : (4 / 5 : ℝ) * Real.log (Δ : ℝ) ≤ Real.log (s : ℝ) := by
    simpa [Real.log_rpow hΔpos] using Real.log_le_log (Real.rpow_pos_of_pos hΔpos _) hs_ge_rpow
  have hlog_s_ge4 : (4 : ℝ) ≤ Real.log (s : ℝ) := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hΔpos _) hs_ge_rpow
  have hs4 : 4 ≤ s := by
    have hexp := Real.exp_le_exp.mpr hlog_s_ge4; rw [Real.exp_log hs_pos] at hexp
    exact_mod_cast (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ (s : ℝ))
  have hn16 : 16 ≤ n := ((le_max_left 16 Δ).trans (le_max_left _ _)).trans hn
  have hnΔ : Δ ≤ n := ((le_max_right 16 Δ).trans (le_max_left _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hll_ge30 : (30 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    rw [← Real.log_exp 30]; refine Real.log_le_log (Real.exp_pos 30) ?_
    rw [← Real.log_exp (Real.exp 30)]
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast
      (((le_max_left _ _).trans (le_max_right _ _)).trans hn)))
  have hlogn_ten : 3 * (Δ : ℝ) ^ (10 : ℕ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp (3 * (Δ : ℝ) ^ (10 : ℕ))]
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn))
  have hlogn_eig : (27 * (Δ : ℝ) ^ (2 : ℕ)) ^ (8 : ℕ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp ((27 * (Δ : ℝ) ^ (2 : ℕ)) ^ (8 : ℕ))]
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn))
  let f : ℕ := max 9 (Nat.ceil ((3 / 2 : ℝ) * Real.log (3 * Real.log (n : ℝ)) / Real.log (s : ℝ)))
  let g : ℕ := f + 1; have hf9 : 9 ≤ f := le_max_left _ _; have hg2 : 2 ≤ g := by omega
  obtain ⟨h2g2_le_ll, hloose_bound, hperc_tail⟩ := high_girth_depth_bounds hΔpos hs_pos
    hlog_s_ge hlog_s_ge4 (by linarith) (by omega : 3 ≤ n) hll_ge30 hlogn_ten hlogn_eig
  have hg_girth : ((2 * g + 2 : ℕ) : ℕ∞) ≤ G.egirth :=
    (by exact_mod_cast (show 2 * g + 2 ≤ Nat.ceil (Real.log (Real.log (n : ℝ))) by
      exact_mod_cast h2g2_le_ll.trans (Nat.le_ceil _)) : ((2 * g + 2 : ℕ) : ℕ∞) ≤ _).trans hgirth
  have htf : G.CliqueFree 3 := cliqueFree_three_of_four_le_egirth
    ((by exact_mod_cast (show 4 ≤ 2 * g + 2 by omega) : (4 : ℕ∞) ≤ _).trans hg_girth)
  have hcol : G.Colorable k :=
    (main_simp_card_ge hε0 hε1 (by omega) hshort_col hcc_col G htf hdeg).1
  have : IsProbabilityMeasure (uniformKColoringMeasure G k) :=
    isProbabilityMeasure_uniformKColoringMeasure hcol
  let P := uniformKColoringMeasure G k
  let Good : Set (V → Fin k) :=
    {σ | ∃ τ : G.Coloring (Fin k), (τ : V → Fin k) = σ ∧
      ∀ v : V, IsLoose G k (Nat.ceil ((Real.log (n : ℝ)) ^ 2)) v τ ∧ IsThawed G k 1 v τ}
  let BadV : V → Set (V → Fin k) := fun v ↦
    ⋃ r ∈ G.neighborFinset v,
      {σ : V → Fin k | upwardActive D s f
        (fun u ↦ decide (leafShortInd G k ε v D f r u σ = 1)) = true}
  let Bad : Set (V → Fin k) := ⋃ v ∈ (Finset.univ : Finset V), BadV v
  have hBadV_le : ∀ v : V, P.real (BadV v) ≤ (Δ : ℝ) / (n : ℝ) ^ 3 := fun v ↦ by
    have hdom_g := hdom_G htf hp0.le (isIndepSet_bfsLayer hg_girth le_rfl v)
    rw [div_mul_cancel₀ (5 / ε) (Real.rpow_pos_of_pos hΔpos _).ne'] at hdom_g
    calc P.real (BadV v)
        ≤ ∑ r ∈ G.neighborFinset v, P.real {σ | upwardActive D s f
              (fun u ↦ decide (leafShortInd G k ε v D f r u σ = 1)) = true} :=
          measureReal_biUnion_finset_le (G.neighborFinset v) _
      _ ≤ ∑ _r ∈ G.neighborFinset v, (1 / (n : ℝ) ^ 3) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_lay : r ∈ bfsLayer G v 1 := by
            rw [mem_bfsLayer, Nat.cast_one, G.edist_eq_one_iff_adj]
            exact (SimpleGraph.mem_neighborFinset G v r).mp hr
          have hleaf_dom :=
            leafShortInd_bernoulliDominated (D := D) hp0.le hg_girth hg2 v r hr_lay hdom_g
          have hleaf_01 : ∀ u σ, leafShortInd G k ε v D f r u σ = 0 ∨
              leafShortInd G k ε v D f r u σ = 1 := fun u σ ↦ by
            dsimp only [leafShortInd]
            cases treeNode G v D 1 f (some r) u with
            | none => exact Or.inl rfl
            | some w => dsimp only; split_ifs <;> simp
          exact (percolation_root_bound_two_thirds hp0 hp1 (by omega : 2 ≤ D) hf9 hsp hs_logD hs4
            (leafShortInd G k ε v D f r) (fun _ ↦ (measurable_of_finite _).aemeasurable)
            hleaf_01 hleaf_dom).trans hperc_tail
      _ = (G.degree v : ℝ) * (1 / (n : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ (Δ : ℝ) * (1 / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg v) (by positivity)
      _ = (Δ : ℝ) / (n : ℝ) ^ 3 := by ring
  have hBad_le : P.real Bad ≤ 1 / (n : ℝ) :=
    calc P.real Bad ≤ ∑ v ∈ (Finset.univ : Finset V), P.real (BadV v) :=
          measureReal_biUnion_finset_le Finset.univ BadV
      _ ≤ ∑ _v ∈ (Finset.univ : Finset V), ((Δ : ℝ) / (n : ℝ) ^ 3) :=
          Finset.sum_le_sum fun v _ ↦ hBadV_le v
      _ = (n : ℝ) * ((Δ : ℝ) / (n : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ (n : ℝ) * ((n : ℝ) / (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast hnΔ) (by positivity)) hn_pos.le
      _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hcover : (kColoringSet G k : Set (V → Fin k)) ⊆ Good ∪ Bad := fun σ hσ ↦ by
    by_cases hbad : σ ∈ Bad
    · exact Or.inr hbad
    · left
      let τ : G.Coloring (Fin k) := (coloringEquivKColoringSet G k).symm ⟨σ, hσ⟩
      have hτ_coe : (τ : V → Fin k) = σ :=
        funext fun w ↦ coloringEquivKColoringSet_symm_apply G k ⟨σ, hσ⟩ w
      refine ⟨τ, hτ_coe, fun v ↦ ?_⟩
      have hge_r : ∀ r : V, G.Adj v r →
          2 ≤ availCountK G k (iterRecolor hg_girth v τ (g - 1)) r := fun r hvr ↦ by
        by_contra hlt2; push Not at hlt2
        have hshort_r : (availCountK G k (iterRecolor hg_girth v τ (g - 1)) r : ℝ) ≤ 5 / ε := by
          have hlt5 : (2 : ℝ) ≤ 5 / ε := by rw [le_div_iff₀ hε0]; linarith
          have hle2 : (availCountK G k (iterRecolor hg_girth v τ (g - 1)) r : ℝ) ≤ 2 := by
            exact_mod_cast (show availCountK G k (iterRecolor hg_girth v τ (g - 1)) r ≤ 2 by omega)
          linarith
        have hr_lay : r ∈ bfsLayer G v (g - (g - 1)) := by
          rw [show g - (g - 1) = 1 by omega, mem_bfsLayer, Nat.cast_one, G.edist_eq_one_iff_adj]
          exact hvr
        have hact := upwardActive_of_iterRecolor_short hε0 (by omega : 2 ≤ Δ) hgood h5_lt_pow
          hk_big hdeg hg_girth v τ (g - 1) (by omega) r hr_lay hshort_r
        have hfun_eq :
            (fun u : Fin f → Fin D ↦ match treeNode G v D (g - (g - 1)) f (some r) u with
              | none => false | some w => decide ((availCountK G k τ w : ℝ) ≤ 5 / ε)) =
            (fun u ↦ decide (leafShortInd G k ε v D f r u σ = 1)) := by
          funext u; rw [show g - (g - 1) = 1 by omega, hτ_coe]; dsimp only [leafShortInd]
          have hopt : ∀ x : Option V,
              (match x with
                | none => false
                | some w => decide ((availCountK G k σ w : ℝ) ≤ 5 / ε)) =
              decide ((match x with
                | none => (0 : ℝ)
                | some w => if (availCountK G k σ w : ℝ) ≤ 5 / ε then 1 else 0) = 1) := by
            rintro (_ | w); · simp
            · by_cases hle : (availCountK G k σ w : ℝ) ≤ 5 / ε <;> simp [hle]
          exact hopt (treeNode G v D 1 f (some r) u)
        change upwardActive D s f
          (fun u : Fin f → Fin D ↦ match treeNode G v D (g - (g - 1)) f (some r) u with
            | none => false | some w => decide ((availCountK G k τ w : ℝ) ≤ 5 / ε)) = true at hact
        rw [hfun_eq] at hact
        exact hbad (Set.mem_biUnion (Finset.mem_univ v)
          (Set.mem_biUnion ((SimpleGraph.mem_neighborFinset G v r).mpr hvr) hact))
      obtain ⟨hloose, hthawed⟩ :=
        isLoose_and_isThawed_of_iterRecolor (by omega : 2 ≤ Δ) hg2 hdeg hg_girth v τ hge_r
      exact ⟨hloose.mono hloose_bound, hthawed⟩
  have h1_le : (1 : ℝ) ≤ P.real Good + P.real Bad := by
    have hsupp : P.real (kColoringSet G k : Set (V → Fin k)) = 1 := by
      dsimp only [P]
      rw [uniformKColoringMeasure_def, measureReal_def,
        uniformOn_self (kColoringSet G k).finite_toSet
          (Finset.coe_nonempty.mpr (kColoringSet_nonempty_iff.mpr hcol))]
      simp
    calc (1 : ℝ) = P.real (kColoringSet G k : Set (V → Fin k)) := hsupp.symm
      _ ≤ P.real (Good ∪ Bad) := measureReal_mono hcover (measure_ne_top P _)
      _ ≤ P.real Good + P.real Bad := measureReal_union_le Good Bad
  exact ⟨hcol, by linarith⟩

/-- **Theorem 2.8 (quantitative finite-`n` form, `thm:girth-thawed`, HuPi23.tex:427-435,
1462-1556)**: for every `ε > 0`, there exists `k₀` such that for all `k ≥ k₀` and
`Δ ≤ (1 - ε) k ln k`, there exists `N₀` such that every finite graph `G` on `n ≥ N₀` vertices with
maximum degree at most `Δ` and extended girth at least `⌈ln ln n⌉` is `k`-colourable and, under
`uniformKColoringMeasure G k`, with probability at least `1 - 1 / n` every vertex is simultaneously
`⌈(ln n)^2⌉`-loose and `1`-thawed. -/
theorem high_girth_loose_and_thawed_prob (ε : ℝ) (hε0 : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ Δ : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → (∀ u : V, G.degree u ≤ Δ) →
        ((Nat.ceil (Real.log (Real.log (Fintype.card V : ℝ))) : ℕ) : ℕ∞) ≤ G.egirth →
        G.Colorable k ∧
          1 - 1 / (Fintype.card V : ℝ) ≤
            (uniformKColoringMeasure G k).real
              {σ | ∃ τ : G.Coloring (Fin k), (τ : V → Fin k) = σ ∧
                ∀ v : V, IsLoose G k (Nat.ceil ((Real.log (Fintype.card V : ℝ)) ^ 2)) v τ ∧
                  IsThawed G k 1 v τ} := by
  by_cases hε1 : ε < 1
  · obtain ⟨Δ_col, _, hthr_col⟩ := exists_threshold_main_simp ε hε0 hε1
    obtain ⟨Δ_good, hgood_all⟩ := exists_good_coloring_fin_of_few_short_lists ε hε0 hε1
    obtain ⟨Δ_dom, hdom_all⟩ := ind_set_short_lists_bernoulliDominated ε hε0 hε1
    let M₁ : ℝ := max 1 ((5 / ε) * (35 / ε + 1))
    let M₂ : ℝ := max 1 (10 / ε)
    let r₁ : ℝ := (2 * M₁ ^ (1 + (ε / 2) / 2) / (ε / 2)) ^ (2 / (ε / 2))
    let r₂ : ℝ := (2 * M₂ ^ (1 + (1 - 4 / 5 : ℝ) / 2) / (1 - 4 / 5 : ℝ)) ^
      (2 / (1 - 4 / 5 : ℝ))
    let Δ_thr : ℕ := max (max (max Δ_col Δ_good) (max Δ_dom 200))
      (max (max (Nat.ceil (Real.exp 5)) (Nat.ceil ((5 / ε + 1) ^ (2 / ε)) + 1))
        (max (Nat.ceil r₁ + 1) (Nat.ceil r₂ + 1)))
    refine ⟨max 3 (Δ_thr + 1), fun k hk Δ hΔk ↦ ?_⟩
    by_cases hsmall : Δ + 2 ≤ k
    · exact high_girth_small_deg_case hsmall
    · have hΔ_ge : Δ_thr ≤ Δ := by omega
      have hΔ_col : Δ_col ≤ Δ :=
        (((le_max_left Δ_col Δ_good).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hΔ_ge
      have hΔ_good : Δ_good ≤ Δ :=
        (((le_max_right Δ_col Δ_good).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hΔ_ge
      have hΔ_dom : Δ_dom ≤ Δ :=
        (((le_max_left Δ_dom 200).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hΔ_ge
      have hΔ200 : 200 ≤ Δ :=
        (((le_max_right Δ_dom 200).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hΔ_ge
      have hΔ_exp5 : Real.exp 5 ≤ (Δ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hΔ_ge)
      have hΔ_pow_gt : (5 / ε + 1) ^ (2 / ε) < (Δ : ℝ) := by
        have h2 : (Nat.ceil ((5 / ε + 1) ^ (2 / ε)) : ℝ) + 1 ≤ (Δ : ℝ) := by
          exact_mod_cast (((le_max_right _ _).trans (le_max_left _ _)).trans
            (le_max_right _ _)).trans hΔ_ge
        linarith [Nat.le_ceil ((5 / ε + 1) ^ (2 / ε))]
      have hΔ_r₁ : r₁ < (Δ : ℝ) := by
        have h2 : (Nat.ceil r₁ : ℝ) + 1 ≤ (Δ : ℝ) := by
          exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans hΔ_ge
        linarith [Nat.le_ceil r₁]
      have hΔ_r₂ : r₂ < (Δ : ℝ) := by
        have h2 : (Nat.ceil r₂ : ℝ) + 1 ≤ (Δ : ℝ) := by
          exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans hΔ_ge
        linarith [Nat.le_ceil r₂]
      obtain ⟨hk2, hk_ge_pow, hshort_col, _, hcc_col⟩ := hthr_col Δ hΔ_col k hΔk
      have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
      have hΔge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (show 1 ≤ Δ by omega)
      have hkgt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
      have hΔ_klogk : (Δ : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) :=
        hΔk.trans (by nlinarith [Real.log_pos hkgt1])
      have h5_lt_pow : 5 / ε < (Δ : ℝ) ^ (ε / 2) := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hΔ_pow_gt.le
          (by positivity : (0 : ℝ) ≤ ε / 2)
        rw [← Real.rpow_mul (by positivity), show 2 / ε * (ε / 2) = 1 by field_simp [hε0.ne'],
          Real.rpow_one] at hpow; linarith
      have hs_ge_rpow : (Δ : ℝ) ^ (4 / 5 : ℝ) ≤ (Nat.floor (ε * (k : ℝ) / 5) : ℝ) := by
        have hk_m2 := lower_bound_of_le_mul_log_aux hΔge1 hkgt1 (le_max_left _ _) (by norm_num)
          hΔ_klogk hΔ_r₂
        have h10 : (10 / ε) * (Δ : ℝ) ^ (4 / 5 : ℝ) ≤ (k : ℝ) :=
          (mul_le_mul_of_nonneg_right (le_max_right 1 (10 / ε))
            (Real.rpow_nonneg hΔpos.le _)).trans hk_m2
        have h2 : 2 * (Δ : ℝ) ^ (4 / 5 : ℝ) ≤ ε * (k : ℝ) / 5 := by
          have := mul_le_mul_of_nonneg_left h10 (by positivity : (0 : ℝ) ≤ ε / 5)
          have hsimp : ε / 5 * ((10 / ε) * (Δ : ℝ) ^ (4 / 5 : ℝ)) = 2 * (Δ : ℝ) ^ (4 / 5 : ℝ) := by
            field_simp [hε0.ne']; ring
          linarith [show ε / 5 * (k : ℝ) = ε * (k : ℝ) / 5 by ring]
        linarith [Nat.sub_one_lt_floor (ε * (k : ℝ) / 5),
          Real.one_le_rpow hΔge1 (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      have hs_logD : 3 * Real.log ((Δ - 1 : ℕ) : ℝ) ≤ (Nat.floor (ε * (k : ℝ) / 5) : ℝ) := by
        have hlog_le : Real.log ((Δ - 1 : ℕ) : ℝ) ≤ Real.log (Δ : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < Δ - 1 by omega))
            (by exact_mod_cast (show Δ - 1 ≤ Δ by omega))
        linarith [three_mul_log_le_rpow_four_fifths (by exact_mod_cast hΔ200 : (200 : ℝ) ≤ Δ)]
      have hsp : 7 * ((5 / ε) / (Δ : ℝ) ^ (ε / 2)) * ((Δ - 1 : ℕ) : ℝ) ≤
          (Nat.floor (ε * (k : ℝ) / 5) : ℝ) := by
        have h1 : M₁ * (Δ : ℝ) ^ (1 - ε / 2) ≤ (k : ℝ) :=
          lower_bound_of_le_mul_log_aux hΔge1 hkgt1 (le_max_left _ _) (by linarith) hΔ_klogk
            (by simpa only [show 1 - (1 - ε / 2) = ε / 2 by ring] using hΔ_r₁)
        have h2 : (35 / ε + 1) * (Δ : ℝ) ^ (1 - ε / 2) ≤ ε * (k : ℝ) / 5 := by
          have h4 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
            (le_max_right 1 ((5 / ε) * (35 / ε + 1))) (Real.rpow_nonneg hΔpos.le _)).trans h1)
            (by positivity : (0 : ℝ) ≤ ε / 5)
          have hsimp : ε / 5 * ((5 / ε) * (35 / ε + 1) * (Δ : ℝ) ^ (1 - ε / 2)) =
              (35 / ε + 1) * (Δ : ℝ) ^ (1 - ε / 2) := by field_simp [hε0.ne']
          linarith [show ε / 5 * (k : ℝ) = ε * (k : ℝ) / 5 by ring]
        have h7pD : 7 * ((5 / ε) / (Δ : ℝ) ^ (ε / 2)) * ((Δ - 1 : ℕ) : ℝ) ≤
            (35 / ε) * (Δ : ℝ) ^ (1 - ε / 2) :=
          calc 7 * ((5 / ε) / (Δ : ℝ) ^ (ε / 2)) * ((Δ - 1 : ℕ) : ℝ)
              ≤ 7 * ((5 / ε) / (Δ : ℝ) ^ (ε / 2)) * (Δ : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast (show Δ - 1 ≤ Δ by omega))
                  (by positivity)
            _ = (35 / ε) * ((Δ : ℝ) / (Δ : ℝ) ^ (ε / 2)) := by ring
            _ = (35 / ε) * (Δ : ℝ) ^ (1 - ε / 2) := by rw [Real.rpow_sub hΔpos, Real.rpow_one]
        linarith [Nat.sub_one_lt_floor (ε * (k : ℝ) / 5),
          Real.one_le_rpow hΔge1 (by linarith : (0 : ℝ) ≤ 1 - ε / 2)]
      refine ⟨_, fun {V} _ G _ hn hdeg hgirth ↦
        high_girth_large_deg_single G hε0 hε1 (by omega) hΔ_exp5 h5_lt_pow
          (h5_lt_pow.trans_le hk_ge_pow) hs_ge_rpow hs_logD hsp hshort_col hcc_col
          (hgood_all Δ hΔ_good k hΔk)
          (fun htf {_} hp {_} hI ↦ hdom_all Δ hΔ_dom k hΔk G htf hdeg hp hI) hn hdeg hgirth⟩
  · refine ⟨3, fun k hk Δ hΔk ↦ ?_⟩
    have hkgt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    have hΔle0 : (Δ : ℝ) ≤ 0 := hΔk.trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg k)) (Real.log_pos hkgt1).le)
    have hΔ0 : Δ = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hΔle0)
    exact high_girth_small_deg_case (by omega)

/-- **Theorem 2.8 (asymptotic w.h.p. form, `thm:girth-thawed`, HuPi23.tex:427-435)**:
for every `ε > 0`, there exists `k₀` such that for all `k ≥ k₀` and `Δ ≤ (1 - ε) k ln k`, along
any sequence of finite graphs `(G_m)` with `|V_m| → ∞`, maximum degree at most `Δ`, and extended
girth at least `⌈ln ln |V_m|⌉`, `G_m` is eventually `k`-colourable and the probability under
`uniformKColoringMeasure (G_m) k` that every vertex is simultaneously `⌈(ln |V_m|)^2⌉`-loose and
`1`-thawed tends to `1` as `m → ∞`. -/
theorem high_girth_loose_and_thawed_whp (ε : ℝ) (hε0 : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ Δ : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      ∀ (V : ℕ → Type*) [∀ m, Fintype (V m)]
        (G : ∀ m, SimpleGraph (V m)) [∀ m, DecidableRel (G m).Adj],
        Filter.Tendsto (fun m ↦ Fintype.card (V m)) Filter.atTop Filter.atTop →
        (∀ m (u : V m), (G m).degree u ≤ Δ) →
        (∀ m, ((Nat.ceil (Real.log (Real.log (Fintype.card (V m) : ℝ))) : ℕ) : ℕ∞) ≤
          (G m).egirth) →
        (∀ᶠ m in Filter.atTop, (G m).Colorable k) ∧
          Filter.Tendsto (fun m ↦ (uniformKColoringMeasure (G m) k).real
              {σ | ∃ τ : (G m).Coloring (Fin k), (τ : V m → Fin k) = σ ∧
                ∀ v : V m,
                  IsLoose (G m) k (Nat.ceil ((Real.log (Fintype.card (V m) : ℝ)) ^ 2)) v τ ∧
                  IsThawed (G m) k 1 v τ}) Filter.atTop (𝓝 1) := by
  obtain ⟨k₀, hprob⟩ := high_girth_loose_and_thawed_prob ε hε0
  refine ⟨k₀, fun k hk Δ hΔk V _ G _ hcard hdeg hgirth ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hprob k hk Δ hΔk
  have hev : ∀ᶠ m in Filter.atTop, N₀ ≤ Fintype.card (V m) := hcard.eventually_ge_atTop N₀
  refine ⟨hev.mono fun m hm ↦ (hN₀ (G m) hm (hdeg m) (hgirth m)).1, ?_⟩
  have hlower : Filter.Tendsto (fun m ↦ 1 - 1 / (Fintype.card (V m) : ℝ)) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hcard))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
    (hev.mono fun m hm ↦ (hN₀ (G m) hm (hdeg m) (hgirth m)).2) (hev.mono fun m hm ↦ ?_)
  have : IsProbabilityMeasure (uniformKColoringMeasure (G m) k) :=
    isProbabilityMeasure_uniformKColoringMeasure (hN₀ (G m) hm (hdeg m) (hgirth m)).1
  exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)

end AnalyticAndMainTheorem

end Papers.arxiv_2303_15367
