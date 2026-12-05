module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Tobias Friedrich, Martin Schirneck, "Improved Approximate Distance
   Oracles: Bypassing the Thorup-Zwick Bound in Dense Graphs", arXiv:2307.11677,
   https://arxiv.org/abs/2307.11677. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11677.HopPathLemma
public import Papers.arxiv_2307_11677.PivotSampling

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-Exact Distance Oracles (Section 4, Theorem 1, Corollary 2, Lemma 6)

This module formalizes Section 4 of Bilò, Chechik, Choudhary, Cohen, Friedrich, and Schirneck,
*"Improved Approximate Distance Oracles: Bypassing the Thorup-Zwick Bound in Dense Graphs"*
(`arXiv:2307.11677`):

* `NearExactOracle`: the complete preprocessed data structure storing connected-component IDs,
  `K`-closest vicinities `K[v]` as truncated shortest-path trees, the pivot set `B`, closest
  pivots `p(v)`, and all vertex-to-pivot distances and first-edge pointers.
* `NearExactOracle.wordSpace`: value-coupled machine-word count of all stored tables.
* `NearExactOracle.queryDist` and `NearExactOracle.queryWork`: Algorithm 1 (`alg:query_DO`) and
  its exact operation count (`≤ 6 * K ^ h`).
* `lemma_correctness_weighted` (Lemma 6, `lem:correctness-weighted`) and its sharpened path-weight
  footnote form.
* `reconstructSptWalk`, `expandAuxWalk`, `reconstructPivotWalk`, and
  `NearExactOracle.exists_reported_walk`: path-reporting reconstruction (`main.tex:662-693`)
  returning an actual `G.Walk s t` whose weight equals the reported distance estimate.
* `theorem_distance_oracle_explicit` and `theorem_distance_oracle` (Theorem 1,
  `thm:distance_oracle`): explicit finite and asymptotic existence of the path-reporting
  `(1 + ε, 2W)`-stretch distance oracle in `O((n² / K) log n)` space and `O(K ^ ⌈1 / ε⌉)` query
  time.
* `corollary_distance_oracle` (Corollary 2, `cor:distance_oracle`): stretch `(1 + 1/t, 2W)`,
  space `Õ(n ^ (2 - c/t))`, and query time `O(n ^ c)` for `t ≥ 1` and `0 < c ≤ t / 2`.
-/

public section

namespace Papers.arxiv_2307_11677

open SimpleGraph

section OracleStructure

variable {V : Type*} [Fintype V]

/-- The preprocessed data structure for the near-exact path-reporting distance oracle of Section 4
(`arXiv:2307.11677`, `main.tex:462-498, 673-681`). Every field directly corresponds to stored
tables whose total entry count is measured by `NearExactOracle.wordSpace`. -/
structure NearExactOracle (G : SimpleGraph V) (w : Sym2 V → ℝ) (K : ℕ) where
  /-- Connected-component identifier for each vertex (`O(n)` words). -/
  compId : V → ℕ
  /-- Component IDs faithfully decide reachability in `G`. -/
  compId_eq_iff : ∀ u v : V, compId u = compId v ↔ G.Reachable u v
  /-- The `K`-closest vicinity `K[v]` for each vertex `v`. -/
  vicinity : V → Finset V
  /-- Every `vicinity v` satisfies `IsKClosest G w K v`. -/
  vicinity_spec : ∀ v : V, IsKClosest G w K v (vicinity v)
  /-- Truncated shortest-path tree parent pointer on `K[v]` rooted at `v` (`main.tex:673-674`). -/
  sptParent : ∀ v : V, { u : V // u ∈ vicinity v } → V
  /-- For every `u ∈ K[v] \ {v}`, `sptParent v u` lies in `K[v]`, is adjacent to `u`, and lies on
  a shortest `v`-`u`-path with strictly smaller distance from `v`. -/
  sptParent_spec : ∀ (v : V) (u : { u : V // u ∈ vicinity v }), u.1 ≠ v →
    sptParent v u ∈ vicinity v ∧
    G.Adj (sptParent v u) u.1 ∧
    SimpleGraph.vertexDist G w v (sptParent v u) + w s(sptParent v u, u.1) =
      SimpleGraph.vertexDist G w v u.1 ∧
    SimpleGraph.vertexDist G w v (sptParent v u) < SimpleGraph.vertexDist G w v u.1
  /-- The pivot set `B ⊆ V`. -/
  pivots : Finset V
  /-- Closest reachable pivot `p(v) ∈ B` for each vertex `v` (`none` if `C(v) ∩ B = ∅`). -/
  closestPivot : V → Option V
  /-- Specification of `closestPivot v`. -/
  closestPivot_some : ∀ {v p : V}, closestPivot v = some p →
    p ∈ pivots ∧ G.Reachable v p ∧
    ∀ q ∈ pivots, G.Reachable v q →
      SimpleGraph.vertexDist G w v p ≤ SimpleGraph.vertexDist G w v q
  /-- When `closestPivot v = none`, no pivot is reachable from `v`. -/
  closestPivot_none : ∀ {v : V}, closestPivot v = none →
    ∀ q ∈ pivots, ¬G.Reachable v q
  /-- First vertex on a shortest path from `v` to each reachable pivot `p ∈ B` (`main.tex:679-680`).
  -/
  pivotNextHop : V → { p : V // p ∈ pivots } → Option V
  /-- Specification of `pivotNextHop`: whenever `p ∈ B` is reachable from `v ≠ p`, it stores an
  adjacent vertex `u` on a shortest `v`-`p`-path with strictly smaller distance to `p`. -/
  pivotNextHop_spec : ∀ (v : V) (p : { p : V // p ∈ pivots }),
    G.Reachable v p.1 → v ≠ p.1 →
    ∃ u : V, pivotNextHop v p = some u ∧ G.Adj v u ∧ G.Reachable u p.1 ∧
      w s(v, u) + SimpleGraph.vertexDist G w u p.1 = SimpleGraph.vertexDist G w v p.1 ∧
      SimpleGraph.vertexDist G w u p.1 < SimpleGraph.vertexDist G w v p.1

namespace NearExactOracle

/-- Value-coupled storage cost in machine words (`main.tex:493-498, 673-681`):
* `n` words for `compId`,
* `3 * ∑ v, |K[v]|` words for `vicinity` entries, their distances to `v`, and SPT parent pointers,
* `2 * n` words for `closestPivot` and `d(v, p(v))`,
* `2 * n * |B|` words for all vertex-to-pivot distances `d(v, p)` and first-edge pointers. -/
def wordSpace {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ}
    (O : NearExactOracle G w K) : ℕ :=
  Fintype.card V +
  3 * ∑ v : V, (O.vicinity v).card +
  2 * Fintype.card V +
  2 * Fintype.card V * O.pivots.card

/-- Explicit upper bound on `wordSpace` in terms of `n = |V|`, `K`, and `|B|`. -/
theorem wordSpace_le {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ}
    (O : NearExactOracle G w K) :
    O.wordSpace ≤
      3 * Fintype.card V + 3 * Fintype.card V * K + 2 * Fintype.card V * O.pivots.card := by
  have hsum : ∑ v : V, (O.vicinity v).card ≤ Fintype.card V * K := by
    calc ∑ v : V, (O.vicinity v).card
        ≤ ∑ _v : V, K := Finset.sum_le_sum fun v _ => (O.vicinity_spec v).card_le
      _ = Fintype.card V * K := by simp
  have h3 : 3 * ∑ v : V, (O.vicinity v).card ≤ 3 * Fintype.card V * K := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 3 hsum
  dsimp only [wordSpace]
  omega

/-- First candidate distance `d̂₁` in Algorithm 1 (`main.tex:473`). -/
noncomputable def queryEstimate1 [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ}
    (O : NearExactOracle G w K) (h : ℕ) (s t : V) : WithTop ℝ :=
  (bfsLayer O.vicinity s h ∩ bfsLayer O.vicinity t h).inf fun v =>
    bfsEst G w O.vicinity s h v + bfsEst G w O.vicinity t h v

/-- Second candidate distance `d̂₂` in Algorithm 1 (`main.tex:474`). -/
noncomputable def queryEstimate2 [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ}
    (O : NearExactOracle G w K) (h : ℕ) (s t : V) : WithTop ℝ :=
  (bfsLayer O.vicinity s h ∪ bfsLayer O.vicinity t h).inf fun v =>
    match O.closestPivot v with
    | none => ⊤
    | some p => graphEDist G w s p + graphEDist G w p t

/-- **Algorithm 1 (`alg:query_DO`, `main.tex:468-482`)**: returns `⊤` if `s` and `t` lie in
different components, and `min(d̂₁, d̂₂)` otherwise. -/
noncomputable def queryDist [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ}
    (O : NearExactOracle G w K) (h : ℕ) (s t : V) : WithTop ℝ :=
  if O.compId s = O.compId t then
    min (O.queryEstimate1 h s t) (O.queryEstimate2 h s t)
  else ⊤

/-- Value-coupled operation count of Algorithm 1 (`main.tex:527-540`): component check (`1`),
two emulated BFSs (`bfsWork`), and the two `min` scans over `A_h(s) ∩ A_h(t)` and
`A_h(s) ∪ A_h(t)`. -/
def queryWork [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {K : ℕ}
    (O : NearExactOracle G w K) (h : ℕ) (s t : V) : ℕ :=
  if O.compId s = O.compId t then
    1 + bfsWork O.vicinity s h + bfsWork O.vicinity t h +
      (bfsLayer O.vicinity s h ∩ bfsLayer O.vicinity t h).card +
      (bfsLayer O.vicinity s h ∪ bfsLayer O.vicinity t h).card
  else 1

/-- Exact query-work bound `O.queryWork h s t ≤ 6 * K ^ h` for `1 ≤ K`. -/
theorem queryWork_le [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ} (hK : 1 ≤ K)
    (O : NearExactOracle G w K) (h : ℕ) (s t : V) :
    O.queryWork h s t ≤ 6 * K ^ h := by
  have hpow_pos : 1 ≤ K ^ h := Nat.one_le_pow h K hK
  dsimp only [queryWork]
  split_ifs
  · have hcard : ∀ u, (O.vicinity u).card ≤ K := fun u => (O.vicinity_spec u).card_le
    have hself : ∀ u, u ∈ O.vicinity u := fun u => (O.vicinity_spec u).self_mem hw hK
    have hws := bfsWork_le hK hcard hself s h
    have hwt := bfsWork_le hK hcard hself t h
    have hls := card_bfsLayer_le hK hcard hself s h
    have hlt := card_bfsLayer_le hK hcard hself t h
    have hinter : (bfsLayer O.vicinity s h ∩ bfsLayer O.vicinity t h).card ≤ K ^ h :=
      (Finset.card_le_card Finset.inter_subset_left).trans hls
    have hunion : (bfsLayer O.vicinity s h ∪ bfsLayer O.vicinity t h).card ≤ 2 * K ^ h := by
      calc (bfsLayer O.vicinity s h ∪ bfsLayer O.vicinity t h).card
          ≤ (bfsLayer O.vicinity s h).card + (bfsLayer O.vicinity t h).card :=
            Finset.card_union_le _ _
        _ ≤ K ^ h + K ^ h := Nat.add_le_add hls hlt
        _ = 2 * K ^ h := by ring
    omega
  · omega

/-- Helper: `queryEstimate1` never underestimates `d(s, t)`. -/
lemma vertexDist_le_queryEstimate1 [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ} (O : NearExactOracle G w K) (h : ℕ) (s t : V) :
    graphEDist G w s t ≤ O.queryEstimate1 h s t := by
  dsimp only [queryEstimate1]
  refine Finset.le_inf fun v _ => ?_
  rcases exists_auxWalk_weight_eq_bfsEst G w O.vicinity s v h with ⟨_, htop⟩ | ⟨_, _, _, ps, hps⟩
  · rw [htop, top_add]; exact le_top
  · rcases exists_auxWalk_weight_eq_bfsEst G w O.vicinity t v h with
      ⟨_, htop⟩ | ⟨_, _, _, pt, hpt⟩
    · rw [htop, add_top]; exact le_top
    · have hreach : ∀ u, ∀ x ∈ O.vicinity u, G.Reachable u x :=
        fun u x hx => (O.vicinity_spec u).reachable hx
      have hs := ps.reachable_and_vertexDist_le hw.nonneg hreach
      have ht := pt.reachable_and_vertexDist_le hw.nonneg hreach
      have hst : G.Reachable s t := hs.1.trans ht.1.symm
      rw [graphEDist_of_reachable hst, hps, hpt, ← WithTop.coe_add]
      refine WithTop.coe_le_coe.mpr ?_
      have htri := vertexDist_triangle hw.nonneg hs.1 ht.1.symm
      rw [vertexDist_comm v t] at htri
      linarith [hs.2, ht.2]

/-- Helper: `queryEstimate2` never underestimates `d(s, t)`. -/
lemma vertexDist_le_queryEstimate2 [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ} (O : NearExactOracle G w K) (h : ℕ) (s t : V) :
    graphEDist G w s t ≤ O.queryEstimate2 h s t := by
  dsimp only [queryEstimate2]
  refine Finset.le_inf fun v _ => ?_
  cases hcp : O.closestPivot v with
  | none => exact le_top
  | some p => exact graphEDist_triangle hw.nonneg s p t

/-- `queryDist` never underestimates `graphEDist G w s t`. -/
theorem graphEDist_le_queryDist [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ} (O : NearExactOracle G w K) (h : ℕ) (s t : V) :
    graphEDist G w s t ≤ O.queryDist h s t := by
  dsimp only [queryDist]
  split_ifs with hcomp
  · exact le_min (O.vertexDist_le_queryEstimate1 hw h s t)
      (O.vertexDist_le_queryEstimate2 hw h s t)
  · exact le_top

end NearExactOracle

end OracleStructure

section LemmaCorrectnessWeighted

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 6 (`lem:correctness-weighted`, sharpened path-edge-weight footnote form,
`main.tex:556-560, 631-659`)**:
If `O.pivots` hits every `K`-closest vicinity `O.vicinity v` with `|C(v)| > K`, then for any
reachable pair `(s, t)` and any shortest `s`-`t`-walk `p`, the returned distance `r` satisfies
`d(s, t) ≤ r ≤ (1 + ε) d(s, t) + 2 * walkMaxEdgeWeight w p`. -/
theorem lemma_correctness_weighted_sharp {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ} (O : NearExactOracle G w K)
    (hhit : ∀ v : V, K < (reachableFinset G v).card → ∃ u ∈ O.vicinity v, u ∈ O.pivots)
    {ε : ℝ} (hε : 0 < ε) {s t : V} (p : G.Walk s t)
    (hp : walkLength w p = vertexDist G w s t) :
    ∃ r : ℝ, O.queryDist ⌈1 / ε⌉₊ s t = (r : WithTop ℝ) ∧
      SimpleGraph.vertexDist G w s t ≤ r ∧
      r ≤ (1 + ε) * SimpleGraph.vertexDist G w s t + 2 * walkMaxEdgeWeight w p := by
  have hst : G.Reachable s t := ⟨p⟩
  have hcomp : O.compId s = O.compId t := (O.compId_eq_iff s t).mpr hst
  have hreach_K : ∀ u, ∀ x ∈ O.vicinity u, G.Reachable u x :=
    fun u x hx => (O.vicinity_spec u).reachable hx
  set d := vertexDist G w s t
  set M := walkMaxEdgeWeight w p
  set rad := ε / 2 * d + M
  have hupper : O.queryDist ⌈1 / ε⌉₊ s t ≤ (((1 + ε) * d + 2 * M : ℝ) : WithTop ℝ) := by
    by_cases hall : ∀ v ∈ p.support, IsSmallBallVertex G w O.vicinity rad v
    · -- Case 1: All vertices of `p` lie in `V_rad` → `d̂₁ ≤ d` (exact!).
      obtain ⟨v, hv_supp, hv_s, hv_t, hest_s, hest_t⟩ :=
        lemma_property_H_part_ii_sharp hw hreach_K p hp hε le_rfl hall
      have hsum := (vertexDist_add_vertexDist_eq_of_mem_shortest hw.nonneg p hp hv_supp).1
      have hd1_le : O.queryEstimate1 ⌈1 / ε⌉₊ s t ≤ (d : WithTop ℝ) := by
        have hv_inter : v ∈ bfsLayer O.vicinity s ⌈1 / ε⌉₊ ∩ bfsLayer O.vicinity t ⌈1 / ε⌉₊ :=
          Finset.mem_inter.mpr ⟨hv_s, hv_t⟩
        have hinf := Finset.inf_le (f := fun u =>
          bfsEst G w O.vicinity s ⌈1 / ε⌉₊ u + bfsEst G w O.vicinity t ⌈1 / ε⌉₊ u) hv_inter
        calc O.queryEstimate1 ⌈1 / ε⌉₊ s t
            ≤ bfsEst G w O.vicinity s ⌈1 / ε⌉₊ v + bfsEst G w O.vicinity t ⌈1 / ε⌉₊ v := hinf
          _ = (vertexDist G w s v : WithTop ℝ) + (vertexDist G w t v : WithTop ℝ) := by
              rw [hest_s, hest_t]
          _ = ((vertexDist G w s v + vertexDist G w t v : ℝ) : WithTop ℝ) := by
              rw [WithTop.coe_add]
          _ = (d : WithTop ℝ) := by
              congr 1; rw [vertexDist_comm t v]; exact hsum
      have hd_le_bound : d ≤ (1 + ε) * d + 2 * M := by
        have hd_nn := vertexDist_nonneg hw.nonneg s t
        have hM_nn := walkMaxEdgeWeight_nonneg w p
        nlinarith
      calc O.queryDist ⌈1 / ε⌉₊ s t
          = min (O.queryEstimate1 ⌈1 / ε⌉₊ s t) (O.queryEstimate2 ⌈1 / ε⌉₊ s t) := by
            simp [NearExactOracle.queryDist, hcomp]
        _ ≤ O.queryEstimate1 ⌈1 / ε⌉₊ s t := min_le_left _ _
        _ ≤ (d : WithTop ℝ) := hd1_le
        _ ≤ (((1 + ε) * d + 2 * M : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hd_le_bound
    · -- Case 2: Some vertex of `p` lies outside `V_rad` → `d̂₂ ≤ (1 + ε) d + 2 M`.
      push Not at hall
      obtain ⟨z, hz_supp, hz_bad, hz_mem⟩ :=
        lemma_property_H_part_iii_sharp hw p hp hε le_rfl hall
      have hz_union : z ∈ bfsLayer O.vicinity s ⌈1 / ε⌉₊ ∪ bfsLayer O.vicinity t ⌈1 / ε⌉₊ :=
        Finset.mem_union.mpr hz_mem
      obtain ⟨hsub, hlarge, _⟩ :=
        isKClosest_subset_metricBall_of_not_small (O.vicinity_spec z) hz_bad
      obtain ⟨q, hqK, hqB⟩ := hhit z hlarge
      have hq_ball := mem_metricBall_iff.mp (hsub hqK)
      cases hcp : O.closestPivot z with
      | none =>
        exact absurd hq_ball.1 (O.closestPivot_none hcp q hqB)
      | some pz =>
        obtain ⟨_, hpz_reach, hpz_min⟩ := O.closestPivot_some hcp
        have hpz_le_rad : vertexDist G w z pz ≤ rad :=
          (hpz_min q hqB hq_ball.1).trans hq_ball.2
        have hsz_reach : G.Reachable s z := ⟨p.takeUntil z hz_supp⟩
        have hzt_reach : G.Reachable z t := ⟨p.dropUntil z hz_supp⟩
        have hsp_reach : G.Reachable s pz := hsz_reach.trans hpz_reach
        have hpt_reach : G.Reachable pz t := hpz_reach.symm.trans hzt_reach
        have hsum_z := (vertexDist_add_vertexDist_eq_of_mem_shortest hw.nonneg p hp hz_supp).1
        have htri_s := vertexDist_triangle hw.nonneg hsz_reach hpz_reach
        have htri_t := vertexDist_triangle hw.nonneg hpz_reach.symm hzt_reach
        rw [vertexDist_comm pz z] at htri_t
        have hbound : vertexDist G w s pz + vertexDist G w pz t ≤ (1 + ε) * d + 2 * M := by
          dsimp only [rad] at hpz_le_rad
          linarith
        have hd2_le : O.queryEstimate2 ⌈1 / ε⌉₊ s t ≤
            (((1 + ε) * d + 2 * M : ℝ) : WithTop ℝ) := by
          have hinf : O.queryEstimate2 ⌈1 / ε⌉₊ s t ≤
              graphEDist G w s pz + graphEDist G w pz t := by
            dsimp only [NearExactOracle.queryEstimate2]
            have h := Finset.inf_le (f := fun v =>
              match O.closestPivot v with
              | none => ⊤
              | some pv => graphEDist G w s pv + graphEDist G w pv t) hz_union
            simpa [hcp] using h
          calc O.queryEstimate2 ⌈1 / ε⌉₊ s t
              ≤ graphEDist G w s pz + graphEDist G w pz t := hinf
            _ = ((vertexDist G w s pz + vertexDist G w pz t : ℝ) : WithTop ℝ) := by
                rw [graphEDist_of_reachable hsp_reach, graphEDist_of_reachable hpt_reach,
                  ← WithTop.coe_add]
            _ ≤ (((1 + ε) * d + 2 * M : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hbound
        calc O.queryDist ⌈1 / ε⌉₊ s t
            = min (O.queryEstimate1 ⌈1 / ε⌉₊ s t) (O.queryEstimate2 ⌈1 / ε⌉₊ s t) := by
              simp [NearExactOracle.queryDist, hcomp]
          _ ≤ O.queryEstimate2 ⌈1 / ε⌉₊ s t := min_le_right _ _
          _ ≤ (((1 + ε) * d + 2 * M : ℝ) : WithTop ℝ) := hd2_le
  -- Extract the finite value `r` from `graphEDist ≤ queryDist ≤ coe (...) < ⊤`:
  have hne_top : O.queryDist ⌈1 / ε⌉₊ s t ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hupper
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne_top
  have hlower := O.graphEDist_le_queryDist hw ⌈1 / ε⌉₊ s t
  rw [graphEDist_of_reachable hst, ← hr] at hlower
  rw [← hr] at hupper
  exact ⟨r, hr.symm, WithTop.coe_le_coe.mp hlower, WithTop.coe_le_coe.mp hupper⟩

/-- **Lemma 6 (`lem:correctness-weighted`, `main.tex:631-634`)**:
For any `NearExactOracle` whose pivot set hits every large-component `K`-vicinity, Algorithm 1
returns distances of stretch `(1 + ε, 2W)` on all vertex pairs `(s, t)`. -/
theorem lemma_correctness_weighted {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ} (O : NearExactOracle G w K)
    (hhit : ∀ v : V, K < (reachableFinset G v).card → ∃ u ∈ O.vicinity v, u ∈ O.pivots)
    {ε : ℝ} (hε : 0 < ε) :
    HasStretch G w (1 + ε) (2 * W) (O.queryDist ⌈1 / ε⌉₊) := by
  rw [hasStretch_iff]
  intro s t
  constructor
  · intro hnot
    have hcomp : O.compId s ≠ O.compId t := fun h => hnot ((O.compId_eq_iff s t).mp h)
    simp [NearExactOracle.queryDist, hcomp]
  · intro hreach
    obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist hw.nonneg hreach
    obtain ⟨r, hr, hlo, hhi⟩ := lemma_correctness_weighted_sharp hw O hhit hε p hp
    have hM_le : walkMaxEdgeWeight w p ≤ W := walkMaxEdgeWeight_le hw.W_nonneg hw.le_W p
    exact ⟨r, hr, hlo, by linarith⟩

end LemmaCorrectnessWeighted

section PathReporting

variable {V : Type*} [Fintype V]

/-- Reconstruct a shortest `G.Walk v u` for any `u ∈ O.vicinity v` by following the stored
truncated shortest-path tree pointers `O.sptParent v` (`main.tex:673-678`). Every vertex of the
reconstructed walk lies inside `O.vicinity v`. -/
theorem NearExactOracle.exists_spt_walk {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ}
    (O : NearExactOracle G w K) (v : V) {u : V} (hu : u ∈ O.vicinity v) :
    ∃ P : G.Walk v u, walkLength w P = SimpleGraph.vertexDist G w v u ∧
      (∀ x ∈ P.support, x ∈ O.vicinity v) := by
  classical
  let rank : V → ℕ := fun x =>
    ((O.vicinity v).filter fun y =>
      SimpleGraph.vertexDist G w v y < SimpleGraph.vertexDist G w v x).card
  suffices ∀ n : ℕ, ∀ u : V, (hu : u ∈ O.vicinity v) → rank u ≤ n →
      ∃ P : G.Walk v u, walkLength w P = SimpleGraph.vertexDist G w v u ∧
        (∀ x ∈ P.support, x ∈ O.vicinity v) from
    this (rank u) u hu le_rfl
  intro n
  induction n with
  | zero =>
    intro u hu hrank
    by_cases huv : u = v
    · subst huv
      exact ⟨Walk.nil, by rw [walkLength_nil, vertexDist_self hw.nonneg], by simp [hu]⟩
    · obtain ⟨hp_mem, _, _, hp_lt⟩ := O.sptParent_spec v ⟨u, hu⟩ huv
      have hpos : 0 < rank u :=
        Finset.card_pos.mpr ⟨O.sptParent v ⟨u, hu⟩, Finset.mem_filter.mpr ⟨hp_mem, hp_lt⟩⟩
      omega
  | succ n ih =>
    intro u hu hrank
    by_cases huv : u = v
    · subst huv
      exact ⟨Walk.nil, by rw [walkLength_nil, vertexDist_self hw.nonneg], by simp [hu]⟩
    · obtain ⟨hp_mem, hp_adj, hp_eq, hp_lt⟩ := O.sptParent_spec v ⟨u, hu⟩ huv
      set p := O.sptParent v ⟨u, hu⟩
      have hsub : ((O.vicinity v).filter fun y =>
            SimpleGraph.vertexDist G w v y < SimpleGraph.vertexDist G w v p) ⊂
          ((O.vicinity v).filter fun y =>
            SimpleGraph.vertexDist G w v y < SimpleGraph.vertexDist G w v u) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, lt_trans hy.2 hp_lt⟩
        · have hp_in : p ∈ (O.vicinity v).filter fun y =>
              SimpleGraph.vertexDist G w v y < SimpleGraph.vertexDist G w v u :=
            Finset.mem_filter.mpr ⟨hp_mem, hp_lt⟩
          rw [← heq, Finset.mem_filter] at hp_in
          exact lt_irrefl _ hp_in.2
      have hrank_lt : rank p < rank u := Finset.card_lt_card hsub
      obtain ⟨P₀, hP₀_len, hP₀_supp⟩ := ih p hp_mem (by omega)
      refine ⟨P₀.append hp_adj.toWalk, ?_, ?_⟩
      · rw [walkLength_append, hP₀_len, walkLength_toWalk, hp_eq]
      · intro x hx
        rw [Walk.support_append, List.mem_append] at hx
        rcases hx with hx1 | hx2
        · exact hP₀_supp x hx1
        · simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.mem_singleton] at hx2
          exact hx2 ▸ hu

/-- Expand any directed walk in the auxiliary graph `H` into a genuine `G.Walk` of identical
weight by replacing each hop `(u, v')` with its truncated shortest-path tree path in `O.vicinity u`
(`main.tex:668-688`). -/
theorem NearExactOracle.exists_walk_of_auxWalk {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ} (O : NearExactOracle G w K)
    {s v : V} {k : ℕ} (q : AuxWalk O.vicinity s v k) :
    ∃ P : G.Walk s v, walkLength w P = q.weight G w := by
  induction q with
  | nil u =>
    exact ⟨Walk.nil, by rw [walkLength_nil, AuxWalk.weight_nil]⟩
  | @cons a b x _ h q' ih =>
    obtain ⟨P₁, hP₁, _⟩ := O.exists_spt_walk hw a h.mem
    obtain ⟨P₂, hP₂⟩ := ih
    refine ⟨P₁.append P₂, ?_⟩
    rw [walkLength_append, hP₁, hP₂, AuxWalk.weight_cons]

/-- Reconstruct a shortest `G.Walk u p` to a reachable pivot `p ∈ O.pivots` by following the stored
first-edge pointers `O.pivotNextHop` (`main.tex:679-692`). -/
theorem NearExactOracle.exists_pivot_walk {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ} (O : NearExactOracle G w K)
    (p : { p : V // p ∈ O.pivots }) {u : V} (hr : G.Reachable u p.1) :
    ∃ P : G.Walk u p.1, walkLength w P = SimpleGraph.vertexDist G w u p.1 := by
  classical
  let rank : V → ℕ := fun x =>
    (Finset.univ.filter fun y : V =>
      SimpleGraph.vertexDist G w y p.1 < SimpleGraph.vertexDist G w x p.1).card
  suffices ∀ n : ℕ, ∀ u : V, G.Reachable u p.1 → rank u ≤ n →
      ∃ P : G.Walk u p.1, walkLength w P = SimpleGraph.vertexDist G w u p.1 from
    this (rank u) u hr le_rfl
  intro n
  induction n with
  | zero =>
    intro u hr hrank
    by_cases hup : u = p.1
    · subst hup
      exact ⟨Walk.nil, by rw [walkLength_nil, vertexDist_self hw.nonneg]⟩
    · obtain ⟨v, _, _, _, _, hv_lt⟩ := O.pivotNextHop_spec u p hr hup
      have hpos : 0 < rank u :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_lt⟩⟩
      omega
  | succ n ih =>
    intro u hr hrank
    by_cases hup : u = p.1
    · subst hup
      exact ⟨Walk.nil, by rw [walkLength_nil, vertexDist_self hw.nonneg]⟩
    · obtain ⟨v, _, hadj, hvr, hv_eq, hv_lt⟩ := O.pivotNextHop_spec u p hr hup
      have hsub : (Finset.univ.filter fun y : V =>
            SimpleGraph.vertexDist G w y p.1 < SimpleGraph.vertexDist G w v p.1) ⊂
          (Finset.univ.filter fun y : V =>
            SimpleGraph.vertexDist G w y p.1 < SimpleGraph.vertexDist G w u p.1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hy ⊢
          exact ⟨Finset.mem_univ y, lt_trans hy.2 hv_lt⟩
        · have hv_in : v ∈ Finset.univ.filter fun y : V =>
              SimpleGraph.vertexDist G w y p.1 < SimpleGraph.vertexDist G w u p.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_lt⟩
          rw [← heq, Finset.mem_filter] at hv_in
          exact lt_irrefl _ hv_in.2
      have hrank_lt : rank v < rank u := Finset.card_lt_card hsub
      obtain ⟨P₀, hP₀⟩ := ih v hvr (by omega)
      refine ⟨Walk.cons hadj P₀, ?_⟩
      rw [walkLength_cons, hP₀, hv_eq]

/-- **Path-reporting theorem (`main.tex:662-693`)**:
Whenever Algorithm 1 returns a finite estimate `r` for `(s, t)`, following the stored SPT pointers
(when `d̂₁ ≤ d̂₂`) or pivot next-hop pointers (when `d̂₂ < d̂₁`) reconstructs an actual `G.Walk s t`
whose length equals `r`. -/
theorem NearExactOracle.exists_reported_walk [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {W : ℝ} (hw : BoundedPosWeights G w W) {K : ℕ}
    (O : NearExactOracle G w K) {h : ℕ} {s t : V} {r : ℝ}
    (hres : O.queryDist h s t = (r : WithTop ℝ)) :
    ∃ P : G.Walk s t, walkLength w P = r := by
  have hcomp : O.compId s = O.compId t := by
    by_contra hne
    simp only [NearExactOracle.queryDist, hne, ↓reduceIte] at hres
    exact WithTop.coe_ne_top hres.symm
  have hmin : min (O.queryEstimate1 h s t) (O.queryEstimate2 h s t) = (r : WithTop ℝ) := by
    simpa [NearExactOracle.queryDist, hcomp] using hres
  rcases le_total (O.queryEstimate1 h s t) (O.queryEstimate2 h s t) with h12 | h21
  · -- Branch 1: `d̂₁ = r` attained at some `v ∈ A_h(s) ∩ A_h(t)`.
    rw [min_eq_left h12] at hmin
    have hne : (bfsLayer O.vicinity s h ∩ bfsLayer O.vicinity t h).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp only [NearExactOracle.queryEstimate1, hempty, Finset.inf_empty] at hmin
      exact WithTop.coe_ne_top hmin.symm
    obtain ⟨v, _, hv_eq⟩ := Finset.exists_mem_eq_inf
      (bfsLayer O.vicinity s h ∩ bfsLayer O.vicinity t h) hne
      (fun u => bfsEst G w O.vicinity s h u + bfsEst G w O.vicinity t h u)
    have hsum_r : bfsEst G w O.vicinity s h v + bfsEst G w O.vicinity t h v = (r : WithTop ℝ) :=
      hv_eq.symm.trans hmin
    rcases exists_auxWalk_weight_eq_bfsEst G w O.vicinity s v h with ⟨_, htop⟩ |
        ⟨_, _, _, qs, hqs⟩
    · rw [htop, top_add] at hsum_r; exact absurd hsum_r.symm WithTop.coe_ne_top
    · rcases exists_auxWalk_weight_eq_bfsEst G w O.vicinity t v h with ⟨_, htop⟩ |
          ⟨_, _, _, qt, hqt⟩
      · rw [htop, add_top] at hsum_r; exact absurd hsum_r.symm WithTop.coe_ne_top
      · obtain ⟨Ps, hPs⟩ := O.exists_walk_of_auxWalk hw qs
        obtain ⟨Pt, hPt⟩ := O.exists_walk_of_auxWalk hw qt
        refine ⟨Ps.append Pt.reverse, ?_⟩
        rw [walkLength_append, walkLength_reverse, hPs, hPt]
        rw [hqs, hqt, ← WithTop.coe_add] at hsum_r
        exact WithTop.coe_injective hsum_r
  · -- Branch 2: `d̂₂ = r` attained at some `v ∈ A_h(s) ∪ A_h(t)` via pivot `p(v)`.
    rw [min_eq_right h21] at hmin
    have hne : (bfsLayer O.vicinity s h ∪ bfsLayer O.vicinity t h).Nonempty :=
      ⟨s, Finset.mem_union_left _ (self_mem_bfsLayer O.vicinity s h)⟩
    obtain ⟨v, _, hv_eq⟩ := Finset.exists_mem_eq_inf
      (bfsLayer O.vicinity s h ∪ bfsLayer O.vicinity t h) hne
      (fun u => match O.closestPivot u with
        | none => ⊤
        | some p => graphEDist G w s p + graphEDist G w p t)
    have hval_r : (match O.closestPivot v with
        | none => ⊤
        | some p => graphEDist G w s p + graphEDist G w p t) = (r : WithTop ℝ) :=
      hv_eq.symm.trans hmin
    cases hcp : O.closestPivot v with
    | none =>
      rw [hcp] at hval_r
      exact absurd hval_r.symm WithTop.coe_ne_top
    | some p =>
      rw [hcp] at hval_r
      dsimp only at hval_r
      have hpB : p ∈ O.pivots := (O.closestPivot_some hcp).1
      have hsp : G.Reachable s p := by
        by_contra hnr
        rw [graphEDist_of_not_reachable hnr, top_add] at hval_r
        exact WithTop.coe_ne_top hval_r.symm
      have hpt : G.Reachable p t := by
        by_contra hnr
        rw [graphEDist_of_not_reachable hnr, add_top] at hval_r
        exact WithTop.coe_ne_top hval_r.symm
      obtain ⟨Ps, hPs⟩ := O.exists_pivot_walk hw ⟨p, hpB⟩ hsp
      obtain ⟨Pt, hPt⟩ := O.exists_pivot_walk hw ⟨p, hpB⟩ hpt.symm
      refine ⟨Ps.append Pt.reverse, ?_⟩
      rw [walkLength_append, walkLength_reverse, hPs, hPt, vertexDist_comm t p]
      rw [graphEDist_of_reachable hsp, graphEDist_of_reachable hpt, ← WithTop.coe_add] at hval_r
      exact WithTop.coe_injective hval_r

end PathReporting

section PreprocessingAndMainTheorems

variable {V : Type*} [Fintype V]

/-- Preprocessing construction: given any weighted graph `(G, w)` with `BoundedPosWeights`, any
`K`-closest vicinity map `K_map`, and any pivot set `B`, build a valid `NearExactOracle G w K`
with `vicinity = K_map` and `pivots = B`. -/
theorem exists_nearExactOracle {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K : ℕ}
    (K_map : V → Finset V) (hK : ∀ v, IsKClosest G w K v (K_map v)) (B : Finset V) :
    ∃ O : NearExactOracle G w K, O.vicinity = K_map ∧ O.pivots = B := by
  classical
  -- 1. Connected component IDs via an injection `G.ConnectedComponent ↪ ℕ`.
  have hcc_fin : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk
    (fun c => c.exists_rep)
  let : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let e_cc : G.ConnectedComponent ≃ Fin (Fintype.card G.ConnectedComponent) := Fintype.equivFin _
  let compId : V → ℕ := fun v => (e_cc (G.connectedComponentMk v)).val
  have hcompId : ∀ u v : V, compId u = compId v ↔ G.Reachable u v := fun u v => by
    simp only [compId, Fin.val_inj, e_cc.injective.eq_iff, ConnectedComponent.eq]
  -- 2. Truncated shortest-path tree parents on `K_map v`.
  let sptParent : ∀ v : V, { u : V // u ∈ K_map v } → V := fun v u =>
    if hne : u.1 ≠ v then
      (exists_spt_parent_in_isKClosest hw (hK v) u.2 hne).choose
    else v
  have hsptParent : ∀ (v : V) (u : { u : V // u ∈ K_map v }), u.1 ≠ v →
      sptParent v u ∈ K_map v ∧ G.Adj (sptParent v u) u.1 ∧
      vertexDist G w v (sptParent v u) + w s(sptParent v u, u.1) = vertexDist G w v u.1 ∧
      vertexDist G w v (sptParent v u) < vertexDist G w v u.1 := by
    intro v u hne
    dsimp only [sptParent]
    split_ifs
    exact (exists_spt_parent_in_isKClosest hw (hK v) u.2 hne).choose_spec
  -- 3. Closest reachable pivot `p(v) ∈ B`.
  let reachPiv : V → Finset V := fun v => B.filter fun p => G.Reachable v p
  let closestPivot : V → Option V := fun v =>
    if hne : (reachPiv v).Nonempty then
      some (Finset.exists_min_image (reachPiv v) (fun p => vertexDist G w v p) hne).choose
    else none
  have hclosest_some : ∀ {v p : V}, closestPivot v = some p →
      p ∈ B ∧ G.Reachable v p ∧
      ∀ q ∈ B, G.Reachable v q → vertexDist G w v p ≤ vertexDist G w v q := by
    intro v p hcp
    by_cases hne : (reachPiv v).Nonempty
    · simp only [closestPivot, hne, ↓reduceDIte, Option.some.injEq] at hcp
      have hspec :=
        (Finset.exists_min_image (reachPiv v) (fun q => vertexDist G w v q) hne).choose_spec
      subst hcp
      have hmem := Finset.mem_filter.mp hspec.1
      exact ⟨hmem.1, hmem.2, fun q hqB hqr => hspec.2 q (Finset.mem_filter.mpr ⟨hqB, hqr⟩)⟩
    · simp only [closestPivot, hne, ↓reduceDIte, reduceCtorEq] at hcp
  have hclosest_none : ∀ {v : V}, closestPivot v = none → ∀ q ∈ B, ¬G.Reachable v q := by
    intro v hcp q hqB hqr
    have hne : (reachPiv v).Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hqB, hqr⟩⟩
    simp only [closestPivot, hne, ↓reduceDIte, reduceCtorEq] at hcp
  -- 4. First edge on a shortest path from `v` to each reachable pivot `p ∈ B`.
  have hex_next : ∀ (v : V) (p : { p : V // p ∈ B }), G.Reachable v p.1 → v ≠ p.1 →
      ∃ u : V, G.Adj v u ∧ G.Reachable u p.1 ∧
        w s(v, u) + vertexDist G w u p.1 = vertexDist G w v p.1 ∧
        vertexDist G w u p.1 < vertexDist G w v p.1 := by
    intro v p hr hne
    obtain ⟨q, -, hq⟩ := exists_isPath_walkLength_eq_vertexDist hw.nonneg hr
    cases q with
    | nil => exact absurd rfl hne
    | @cons _ u _ hadj r =>
      have h1 : vertexDist G w u p.1 ≤ walkLength w r := vertexDist_le hw.nonneg r
      have htri : vertexDist G w v p.1 ≤ w s(v, u) + vertexDist G w u p.1 := by
        have ht := vertexDist_triangle hw.nonneg ⟨hadj.toWalk⟩ ⟨r⟩
        have ha := vertexDist_adj_le hw.nonneg hadj
        linarith
      rw [walkLength_cons] at hq
      have heq : w s(v, u) + vertexDist G w u p.1 = vertexDist G w v p.1 := by linarith
      exact ⟨u, hadj, ⟨r⟩, heq, by linarith [hw.pos hadj]⟩
  let pivotNextHop : V → { p : V // p ∈ B } → Option V := fun v p =>
    if h : G.Reachable v p.1 ∧ v ≠ p.1 then some (hex_next v p h.1 h.2).choose else none
  have hpivotNextHop : ∀ (v : V) (p : { p : V // p ∈ B }), G.Reachable v p.1 → v ≠ p.1 →
      ∃ u : V, pivotNextHop v p = some u ∧ G.Adj v u ∧ G.Reachable u p.1 ∧
        w s(v, u) + vertexDist G w u p.1 = vertexDist G w v p.1 ∧
        vertexDist G w u p.1 < vertexDist G w v p.1 := by
    intro v p hr hne
    have h : G.Reachable v p.1 ∧ v ≠ p.1 := ⟨hr, hne⟩
    refine ⟨(hex_next v p hr hne).choose, by simp [pivotNextHop, h],
      (hex_next v p hr hne).choose_spec⟩
  exact ⟨⟨compId, hcompId, K_map, hK, sptParent, hsptParent, B, closestPivot, hclosest_some,
    hclosest_none, pivotNextHop, hpivotNextHop⟩, rfl, rfl⟩

private lemma one_le_two_mul_log_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ))
      linarith
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos _)] at h1
    norm_num at h1
    exact h1
  have hmono : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  linarith

/-- **Explicit finite Theorem 1 (`thm:distance_oracle`, `main.tex:194-203`)**:
For every finite undirected graph `(G, w)` on `n ≥ 2` vertices with `BoundedPosWeights G w W`,
every integer `1 ≤ K ≤ n`, and every `ε > 0`, there exists a path-reporting `NearExactOracle`
achieving:
1. Stretch `(1 + ε, 2W)` on all vertex pairs;
2. Path reporting: every finite distance estimate `r` is realized by an actual `G.Walk s t`
   reconstructed from the oracle's stored SPT and pivot pointers;
3. Explicit word space `≤ 3n + 3nK + 36 (n² / K) log n` (which is `≤ 48 (n² / K) log n` whenever
   `K ≤ √n`, and `≤ (36 + 12 * C_K²) (n² / K) log n` whenever `K ≤ C_K √n`);
4. Explicit query work `≤ 6 * K ^ ⌈1 / ε⌉₊`. -/
theorem theorem_distance_oracle_explicit [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {W : ℝ} (hw : BoundedPosWeights G w W)
    (hn : 2 ≤ Fintype.card V) {K : ℕ} (hK_pos : 1 ≤ K) (hK_le : K ≤ Fintype.card V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ O : NearExactOracle G w K,
      HasStretch G w (1 + ε) (2 * W) (O.queryDist ⌈1 / ε⌉₊) ∧
      (∀ s t : V, ∀ r : ℝ, O.queryDist ⌈1 / ε⌉₊ s t = (r : WithTop ℝ) →
        ∃ P : G.Walk s t, walkLength w P = r) ∧
      (O.wordSpace : ℝ) ≤
        3 * (Fintype.card V : ℝ) + 3 * (Fintype.card V : ℝ) * K +
        36 * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V) / K ∧
      (∀ s t : V, O.queryWork ⌈1 / ε⌉₊ s t ≤ 6 * K ^ ⌈1 / ε⌉₊) := by
  classical
  let K_map : V → Finset V := fun v => (exists_isKClosest G w K v).choose
  have hK_map : ∀ v, IsKClosest G w K v (K_map v) := fun v =>
    (exists_isKClosest G w K v).choose_spec
  obtain ⟨B, hB⟩ := exists_good_pivot_set hK_map hn hK_pos hK_le
  obtain ⟨O, hO_vic, hO_piv⟩ := exists_nearExactOracle hw K_map hK_map B
  have hhit : ∀ v : V, K < (reachableFinset G v).card → ∃ u ∈ O.vicinity v, u ∈ O.pivots := by
    rw [hO_vic, hO_piv]
    exact fun v hv => hB.hits_large hv
  refine ⟨O, lemma_correctness_weighted hw O hhit hε,
    fun s t r hr => O.exists_reported_walk hw hr, ?_,
    fun s t => O.queryWork_le hw hK_pos ⌈1 / ε⌉₊ s t⟩
  have hws : (O.wordSpace : ℝ) ≤
      3 * (Fintype.card V : ℝ) + 3 * (Fintype.card V : ℝ) * K +
      2 * (Fintype.card V : ℝ) * (O.pivots.card : ℝ) := by
    exact_mod_cast O.wordSpace_le
  have hB_card : (O.pivots.card : ℝ) ≤
      18 * (Fintype.card V : ℝ) * Real.log (Fintype.card V) / K := by
    rw [hO_piv]; exact hB.card_le
  have hmul : 2 * (Fintype.card V : ℝ) * (O.pivots.card : ℝ) ≤
      36 * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V) / K := by
    calc 2 * (Fintype.card V : ℝ) * (O.pivots.card : ℝ)
        ≤ 2 * (Fintype.card V : ℝ) *
            (18 * (Fintype.card V : ℝ) * Real.log (Fintype.card V) / K) := by
          gcongr
      _ = 36 * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V) / K := by ring
  linarith

/-- **Asymptotic Theorem 1 (`thm:distance_oracle`, `main.tex:194-203`)**:
For any `ε > 0` and any cutoff schedule `K : ℕ → ℕ` with `K = ω(log n) ∩ O(√n)` (in fact
`1 ≤ K n` and `K n ≤ C_K √n` eventually), there exist constants `C_space > 0`, `C_query > 0`,
and `N₀` such that every graph on `n ≥ N₀` vertices with `BoundedPosWeights G w W` admits a
path-reporting `(1 + ε, 2W)`-stretch `NearExactOracle` with space
`≤ C_space * (n² / K n) * log n` and query work `≤ C_query * (K n) ^ ⌈1 / ε⌉₊`. -/
theorem theorem_distance_oracle {ε : ℝ} (hε : 0 < ε) {K : ℕ → ℕ}
    (hK_omega : ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, C * Real.log (n : ℝ) ≤ (K n : ℝ))
    (hK_O : ∃ C_K : ℝ, 0 < C_K ∧ ∃ N : ℕ, ∀ n ≥ N, (K n : ℝ) ≤ C_K * Real.sqrt (n : ℝ)) :
    ∃ (C_space C_query : ℝ) (N₀ : ℕ), 0 < C_space ∧ 0 < C_query ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (W : ℝ),
        N₀ ≤ Fintype.card V → BoundedPosWeights G w W →
        ∃ O : NearExactOracle G w (K (Fintype.card V)),
          HasStretch G w (1 + ε) (2 * W) (O.queryDist ⌈1 / ε⌉₊) ∧
          (∀ s t : V, ∀ r : ℝ, O.queryDist ⌈1 / ε⌉₊ s t = (r : WithTop ℝ) →
            ∃ P : G.Walk s t, walkLength w P = r) ∧
          (O.wordSpace : ℝ) ≤
            C_space * ((Fintype.card V : ℝ) ^ 2 / (K (Fintype.card V) : ℝ)) *
              Real.log (Fintype.card V) ∧
          (∀ s t : V, (O.queryWork ⌈1 / ε⌉₊ s t : ℝ) ≤
            C_query * ((K (Fintype.card V) : ℝ) ^ ⌈1 / ε⌉₊)) := by
  obtain ⟨C_K, hCK_pos, N_O, hN_O⟩ := hK_O
  obtain ⟨N_om, hN_om⟩ := hK_omega 2
  -- Choose `N₀` large enough that `n ≥ 2`, `1 ≤ K n ≤ n`, and `K n ≤ C_K √n`.
  set N_sq : ℕ := ⌈C_K ^ 2⌉₊ + 1
  set N₀ : ℕ := max (max 2 N_sq) (max N_O N_om)
  refine ⟨36 + 12 * C_K ^ 2, 6, N₀, by positivity, by norm_num, ?_⟩
  intro V _ _ G w W hn_ge hw
  set n := Fintype.card V
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
  have hn_sq : N_sq ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
  have hn_O : N_O ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
  have hn_om : N_om ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
  have h2log : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := one_le_two_mul_log_of_ge_two hn2
  have hK_ge1R : (1 : ℝ) ≤ (K n : ℝ) := le_trans h2log (hN_om n hn_om)
  have hK_pos : 1 ≤ K n := by exact_mod_cast hK_ge1R
  have hK_sqrt : (K n : ℝ) ≤ C_K * Real.sqrt (n : ℝ) := hN_O n hn_O
  have hK_sq : ((K n : ℝ)) ^ 2 ≤ C_K ^ 2 * (n : ℝ) := by
    have hnn : 0 ≤ (K n : ℝ) := by positivity
    calc ((K n : ℝ)) ^ 2
        ≤ (C_K * Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ hnn hK_sqrt 2
      _ = C_K ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 := by ring
      _ = C_K ^ 2 * (n : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hK_le : K n ≤ n := by
    have hCK2_le : C_K ^ 2 ≤ (n : ℝ) := by
      have h1 : (⌈C_K ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) hn_sq
      exact le_trans (Nat.le_ceil _) h1
    have hK2_le_n2 : ((K n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      calc ((K n : ℝ)) ^ 2 ≤ C_K ^ 2 * (n : ℝ) := hK_sq
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hCK2_le (Nat.cast_nonneg n)
        _ = (n : ℝ) ^ 2 := by ring
    have hKn_leR : (K n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast hKn_leR
  obtain ⟨O, hstr, hpath, hsp, hwk⟩ := theorem_distance_oracle_explicit hw hn2 hK_pos hK_le hε
  refine ⟨O, hstr, hpath, ?_, fun s t => by exact_mod_cast hwk s t⟩
  have hK_posR : (0 : ℝ) < (K n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
  -- Bound `n * K n ≤ C_K² * (n² / K n)` and `n ≤ n * K n`:
  have hnK_le : (n : ℝ) * (K n : ℝ) ≤ C_K ^ 2 * ((n : ℝ) ^ 2 / (K n : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hK_posR]
    have h1 : (n : ℝ) * (K n : ℝ) * (K n : ℝ) = (n : ℝ) * ((K n : ℝ)) ^ 2 := by ring
    rw [h1]
    calc (n : ℝ) * ((K n : ℝ)) ^ 2
        ≤ (n : ℝ) * (C_K ^ 2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hK_sq (Nat.cast_nonneg n)
      _ = C_K ^ 2 * (n : ℝ) ^ 2 := by ring
  have hn_le_nK : (n : ℝ) ≤ (n : ℝ) * (K n : ℝ) := by nlinarith
  have hnK_log : (n : ℝ) * (K n : ℝ) ≤
      2 * C_K ^ 2 * ((n : ℝ) ^ 2 / (K n : ℝ)) * Real.log (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left h2log (show 0 ≤ C_K ^ 2 * ((n : ℝ) ^ 2 / (K n : ℝ)) by
      positivity)
    linarith
  have h36_eq : 36 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / (K n : ℝ) =
      36 * ((n : ℝ) ^ 2 / (K n : ℝ)) * Real.log (n : ℝ) := by ring
  linarith

/-- **Corollary 2 (`cor:distance_oracle`, `main.tex:215-220`)**:
For every positive integer `t ≥ 1` and real `0 < c ≤ t / 2`, setting `ε = 1 / t` and
`K(n) = ⌊n ^ (c / t)⌋₊` yields a path-reporting distance oracle with stretch `(1 + 1 / t, 2W)`,
space `O(n ^ (2 - c / t) * log n)`, and query time `O(n ^ c)`. -/
theorem corollary_distance_oracle {t : ℕ} (ht : 1 ≤ t) {c : ℝ} (hc_pos : 0 < c)
    (hc_le : c ≤ (t : ℝ) / 2) :
    ∃ (C_space C_query : ℝ) (N₀ : ℕ), 0 < C_space ∧ 0 < C_query ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (W : ℝ),
        N₀ ≤ Fintype.card V → BoundedPosWeights G w W →
        let K := ⌊(Fintype.card V : ℝ) ^ (c / (t : ℝ))⌋₊
        ∃ O : NearExactOracle G w K,
          HasStretch G w (1 + 1 / (t : ℝ)) (2 * W) (O.queryDist t) ∧
          (∀ s t_v : V, ∀ r : ℝ, O.queryDist t s t_v = (r : WithTop ℝ) →
            ∃ P : G.Walk s t_v, walkLength w P = r) ∧
          (O.wordSpace : ℝ) ≤
            C_space * (Fintype.card V : ℝ) ^ (2 - c / (t : ℝ)) * Real.log (Fintype.card V) ∧
          (∀ s t_v : V, (O.queryWork t s t_v : ℝ) ≤ C_query * (Fintype.card V : ℝ) ^ c) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hα_pos : 0 < c / (t : ℝ) := div_pos hc_pos ht_pos
  have hα_le : c / (t : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- Choose `N₀ ≥ 2` such that `2 ≤ N₀ ^ (c / t)`, i.e. `N₀ ≥ ⌈2 ^ (t / c)⌉₊ + 2`.
  set N₀ : ℕ := max 2 (⌈(2 : ℝ) ^ ((t : ℝ) / c)⌉₊ + 1)
  refine ⟨96, 6, N₀, by norm_num, by norm_num, ?_⟩
  intro V _ _ G w W hn_ge hw
  set n := Fintype.card V
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn2
  have h2pow_le_n : (2 : ℝ) ^ ((t : ℝ) / c) ≤ (n : ℝ) := by
    have h1 : (⌈(2 : ℝ) ^ ((t : ℝ) / c)⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn_ge)
    exact le_trans (Nat.le_ceil _) h1
  have h2_le_rpow : (2 : ℝ) ≤ (n : ℝ) ^ (c / (t : ℝ)) := by
    calc (2 : ℝ)
        = ((2 : ℝ) ^ ((t : ℝ) / c)) ^ (c / (t : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hmul : (t : ℝ) / c * (c / (t : ℝ)) = 1 := by field_simp [ht_pos.ne', hc_pos.ne']
          rw [hmul, Real.rpow_one]
      _ ≤ (n : ℝ) ^ (c / (t : ℝ)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2pow_le_n hα_pos.le
  set K := ⌊(n : ℝ) ^ (c / (t : ℝ))⌋₊
  have hK_ge2 : 2 ≤ K := Nat.le_floor h2_le_rpow
  have hK_pos : 1 ≤ K := le_trans (by decide : 1 ≤ 2) hK_ge2
  have hK_le_rpow : (K : ℝ) ≤ (n : ℝ) ^ (c / (t : ℝ)) :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hhalf_rpow_le_K : (1 / 2 : ℝ) * (n : ℝ) ^ (c / (t : ℝ)) ≤ (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ (c / (t : ℝ)))
    have hK_ge2R : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
    linarith
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact hK_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 hα_le)
  have hK_le_n : K ≤ n := by
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : (Real.sqrt (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hn_pos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    exact_mod_cast hK_le_sqrt.trans hsqrt_le
  have hε : 0 < (1 : ℝ) / (t : ℝ) := by positivity
  have hceil : ⌈1 / (1 / (t : ℝ))⌉₊ = t := by
    rw [one_div_one_div, Nat.ceil_natCast]
  obtain ⟨O, hstr, hpath, hsp, hwk⟩ := theorem_distance_oracle_explicit hw hn2 hK_pos hK_le_n hε
  rw [hceil] at hstr hpath hwk
  refine ⟨O, hstr, hpath, ?_, ?_⟩
  · -- Space bound `≤ 96 * n ^ (2 - c / t) * log n`:
    have h2log := one_le_two_mul_log_of_ge_two hn2
    have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hK_sq : ((K : ℝ)) ^ 2 ≤ (n : ℝ) := by
      calc ((K : ℝ)) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ hK_posR.le hK_le_sqrt 2
        _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hnK_le : (n : ℝ) * (K : ℝ) ≤ (n : ℝ) ^ 2 / (K : ℝ) := by
      rw [le_div_iff₀ hK_posR]
      nlinarith
    have hn_le_nK : (n : ℝ) ≤ (n : ℝ) * (K : ℝ) := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      nlinarith
    have h48 : (O.wordSpace : ℝ) ≤ 48 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / (K : ℝ) := by
      change (O.wordSpace : ℝ) ≤
        3 * (n : ℝ) + 3 * (n : ℝ) * K + 36 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / K at hsp
      have h1 : (n : ℝ) * (K : ℝ) ≤ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / (K : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h2log (show 0 ≤ (n : ℝ) ^ 2 / (K : ℝ) by positivity)
        have : (n : ℝ) ^ 2 / (K : ℝ) * (2 * Real.log (n : ℝ)) =
            2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / (K : ℝ) := by ring
        linarith
      have h48_id : 48 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / (K : ℝ) =
          3 * (2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / (K : ℝ)) +
          3 * (2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / (K : ℝ)) +
          36 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / (K : ℝ) := by ring
      linarith
    have hdiv_le : (n : ℝ) ^ 2 / (K : ℝ) ≤ 2 * (n : ℝ) ^ (2 - c / (t : ℝ)) := by
      have hrpow_pos : 0 < (n : ℝ) ^ (c / (t : ℝ)) := Real.rpow_pos_of_pos hn_pos _
      rw [div_le_iff₀ hK_posR]
      have hsub : (n : ℝ) ^ (2 - c / (t : ℝ)) * (n : ℝ) ^ (c / (t : ℝ)) = (n : ℝ) ^ 2 := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      have hmul := mul_le_mul_of_nonneg_left hhalf_rpow_le_K
        (show 0 ≤ 2 * (n : ℝ) ^ (2 - c / (t : ℝ)) by positivity)
      linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    calc (O.wordSpace : ℝ)
        ≤ 48 * (n : ℝ) ^ 2 * Real.log (n : ℝ) / (K : ℝ) := h48
      _ = 48 * ((n : ℝ) ^ 2 / (K : ℝ)) * Real.log (n : ℝ) := by ring
      _ ≤ 48 * (2 * (n : ℝ) ^ (2 - c / (t : ℝ))) * Real.log (n : ℝ) := by gcongr
      _ = 96 * (n : ℝ) ^ (2 - c / (t : ℝ)) * Real.log (n : ℝ) := by ring
  · -- Query work bound `≤ 6 * n ^ c`:
    intro s t_v
    have hwkR : (O.queryWork t s t_v : ℝ) ≤ 6 * (K : ℝ) ^ t := by exact_mod_cast hwk s t_v
    have hpow : (K : ℝ) ^ t ≤ (n : ℝ) ^ c := by
      calc (K : ℝ) ^ t
          ≤ ((n : ℝ) ^ (c / (t : ℝ))) ^ t := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le_rpow t
        _ = (n : ℝ) ^ (c / (t : ℝ) * (t : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        _ = (n : ℝ) ^ c := by congr 1; field_simp [ht_pos.ne']
    linarith

end PreprocessingAndMainTheorems

end Papers.arxiv_2307_11677
