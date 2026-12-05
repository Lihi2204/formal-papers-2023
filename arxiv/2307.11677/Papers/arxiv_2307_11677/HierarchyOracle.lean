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

public import Papers.arxiv_2307_11677.NearExactOracle
public import Papers.arxiv_2307_11677.ThorupZwick

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hierarchy Distance Oracles (Section 5, Theorem 3, Corollary 4, Lemma 8)

This module formalizes Section 5 of Bilò, Chechik, Choudhary, Cohen, Friedrich, and Schirneck,
*"Improved Approximate Distance Oracles: Bypassing the Thorup-Zwick Bound in Dense Graphs"*
(`arXiv:2307.11677`):

* `HierarchyOracle`: the space-reduced oracle storing `compId`, `K`-vicinities `K[v]`, closest
  pivots `(p(v), d(v, p(v)))`, and the inner `(B × B)`-subset oracle
  `SubsetThorupZwickOracle G w pivots k` (with NO `n × |B|` distance table).
* `HierarchyOracle.literalQueryDist`: literal Algorithm 2 (`alg:query_hierarchy`,
  `main.tex:728-741`), which returns `d_{4k/ε}(s, t)` whenever `t ∈ A_{4k/ε}(s)`.
* `literal_algorithm2_counterexample`: a concrete 14-vertex unweighted connected graph (`W = 1`,
  `K = 4`, `k = 1`, `ε = 1/10`, `B = V`) refuting the literal `if-else` of Algorithm 2 under all
  standing and local hypotheses of Lemma 8 (`d(s, t) = 2`, literal output `8 > 6.2 = (1.1)·2 + 4`).
* `HierarchyOracle.queryDist` and `HierarchyOracle.queryWork`: the repaired Algorithm 2 taking
  `min` of the direct `H`-BFS estimate and the pivot-bridged estimate
  `d_h(s, u) + d(u, p(u)) + D̂(p(u), p(v)) + d(p(v), v) + d_h(t, v)` (eliminating both the
  `if-else` detour bug and the unstored `d(s, p(u))` lookup), with exact query work
  `≤ (k + 4) * K ^ (2 * h)`.
* `lemma_correctness_hierarchy`: repaired Lemma 8 (`lem:correctness-hierarchy`), stretch
  `(2k - 1 + ε, 4kW)`.
* `theorem_hierarchy_DO_explicit` and `theorem_hierarchy_DO`: explicit finite and asymptotic
  Theorem 3 (`thm:hierarchy_DO`, `main.tex:222-229`).
* `corollary_hierarchy_DO`: Corollary 4 (`cor:2k-1+eps-oracle`, `main.tex:236-241`).
* `nondegenerate_oracles_witness`: unconditional joint-hypothesis non-vacuity witness on a
  concrete non-uniformly-weighted 6-vertex connected graph (`W = 3`, `K = 2`, `k = 2`).
-/

public section

namespace Papers.arxiv_2307_11677

open SimpleGraph

section HierarchyOracleStructure

variable {V : Type*}

/-- The preprocessed data structure for the hierarchy distance oracle of Section 5
(`arXiv:2307.11677`, `main.tex:719-725`): stores `compId`, `K`-closest vicinities `K[v]`,
closest pivot `(p(v), d(v, p(v)))`, and the internal `(B × B)`-subset distance oracle `inner`
(without storing the `n × |B|` vertex-to-pivot distance table of Section 4). -/
structure HierarchyOracle [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (K k : ℕ) where
  /-- Connected-component identifier for each vertex (`n` words). -/
  compId : V → ℕ
  /-- Component IDs faithfully decide reachability in `G`. -/
  compId_eq_iff : ∀ u v : V, compId u = compId v ↔ G.Reachable u v
  /-- The `K`-closest vicinity `K[v]` for each vertex `v`. -/
  vicinity : V → Finset V
  /-- Every `vicinity v` satisfies `IsKClosest G w K v`. -/
  vicinity_spec : ∀ v : V, IsKClosest G w K v (vicinity v)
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
  /-- Inner `(B × B)`-subset distance oracle (`SubsetThorupZwickOracle`). -/
  inner : SubsetThorupZwickOracle G w pivots k

namespace HierarchyOracle

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {K k : ℕ}

/-- Value-coupled storage cost in machine words (`main.tex:723-725`):
* `n` words for `compId`,
* `2 * ∑ v, |K[v]|` words for `vicinity` vertices and their distances to `v`,
* `2 * n` words for `(p(v), d(v, p(v)))`,
* `O.inner.wordSpace` words for the inner `(B × B)`-subset Thorup–Zwick oracle. -/
def wordSpace (O : HierarchyOracle G w K k) : ℕ :=
  Fintype.card V +
  2 * ∑ v : V, (O.vicinity v).card +
  2 * Fintype.card V +
  O.inner.wordSpace

/-- Upper bound `O.wordSpace ≤ 3n + 2nK + O.inner.wordSpace`. -/
theorem wordSpace_le (O : HierarchyOracle G w K k) :
    O.wordSpace ≤ 3 * Fintype.card V + 2 * Fintype.card V * K + O.inner.wordSpace := by
  have hsum : ∑ v : V, (O.vicinity v).card ≤ Fintype.card V * K := by
    calc ∑ v : V, (O.vicinity v).card
        ≤ ∑ _v : V, K := Finset.sum_le_sum fun v _ => (O.vicinity_spec v).card_le
      _ = Fintype.card V * K := by simp
  dsimp only [wordSpace]
  have h2 : 2 * ∑ v : V, (O.vicinity v).card ≤ 2 * Fintype.card V * K := by
    calc 2 * ∑ v : V, (O.vicinity v).card
        ≤ 2 * (Fintype.card V * K) := Nat.mul_le_mul_left 2 hsum
      _ = 2 * Fintype.card V * K := (Nat.mul_assoc 2 _ _).symm
  omega

/-- Literal Algorithm 2 (`alg:query_hierarchy`, `main.tex:728-741`), which commits to returning
`d_h(s, t)` whenever `t ∈ A_h(s)` and only consults the pivot oracle in the `else` branch.
Refuted under all standing and local hypotheses by `literal_algorithm2_counterexample`. -/
noncomputable def literalQueryDist (O : HierarchyOracle G w K k) (h : ℕ) (s t : V) :
    WithTop ℝ :=
  if t ∈ bfsLayer O.vicinity s h then
    bfsEst G w O.vicinity s h t
  else
    (bfsLayer O.vicinity s h ×ˢ bfsLayer O.vicinity t h).inf fun uv =>
      match O.closestPivot uv.1, O.closestPivot uv.2 with
      | some pu, some pv =>
          graphEDist G w s pu + O.inner.query pu pv + graphEDist G w pv t
      | _, _ => ⊤

/-- Direct `h`-hop `H`-BFS estimate `d_h(s, t)` (`⊤` if `t ∉ A_h(s)`). -/
noncomputable def queryEstimate1 (O : HierarchyOracle G w K k) (h : ℕ) (s t : V) :
    WithTop ℝ :=
  if t ∈ bfsLayer O.vicinity s h then bfsEst G w O.vicinity s h t else ⊤

/-- Pivot-bridged estimate computed strictly from stored tables (`K[v]`, `(p(v), d(v, p(v)))`,
and `O.inner`):
`min_{u ∈ A_h(s), v ∈ A_h(t)} (d_h(s, u) + d(u, p(u)) + D̂(p(u), p(v)) + d(p(v), v) + d_h(t, v))`.
-/
noncomputable def queryEstimate2 (O : HierarchyOracle G w K k) (h : ℕ) (s t : V) :
    WithTop ℝ :=
  (bfsLayer O.vicinity s h ×ˢ bfsLayer O.vicinity t h).inf fun uv =>
    match O.closestPivot uv.1, O.closestPivot uv.2 with
    | some pu, some pv =>
        bfsEst G w O.vicinity s h uv.1 + graphEDist G w uv.1 pu +
          O.inner.query pu pv + graphEDist G w pv uv.2 + bfsEst G w O.vicinity t h uv.2
    | _, _ => ⊤

/-- Repaired Algorithm 2 query output: returns `⊤` for disconnected vertices and otherwise
takes the minimum of `queryEstimate1` and `queryEstimate2`. -/
noncomputable def queryDist (O : HierarchyOracle G w K k) (h : ℕ) (s t : V) : WithTop ℝ :=
  if O.compId s = O.compId t then
    min (O.queryEstimate1 h s t) (O.queryEstimate2 h s t)
  else ⊤

/-- Exact operation count of repaired Algorithm 2 (`1` for component check, plus both `h`-layer
BFS relaxations, plus `O.inner.querySteps pu pv + 1` per pair `(u, v) ∈ A_h(s) × A_h(t)`). -/
noncomputable def queryWork (O : HierarchyOracle G w K k) (h : ℕ) (s t : V) : ℕ :=
  if O.compId s = O.compId t then
    1 + bfsWork O.vicinity s h + bfsWork O.vicinity t h +
    ∑ uv ∈ bfsLayer O.vicinity s h ×ˢ bfsLayer O.vicinity t h,
      match O.closestPivot uv.1, O.closestPivot uv.2 with
      | some pu, some pv => O.inner.querySteps pu pv + 1
      | _, _ => 1
  else 1

/-- Exact query-work bound `O.queryWork h s t ≤ (k + 4) * K ^ (2 * h)` for `K ≥ 1`. -/
theorem queryWork_le {W : ℝ} (hw : BoundedPosWeights G w W) (hK : 1 ≤ K)
    (O : HierarchyOracle G w K k) (h : ℕ) (s t : V) :
    O.queryWork h s t ≤ (k + 4) * K ^ (2 * h) := by
  have hcard : ∀ u, (O.vicinity u).card ≤ K := fun u => (O.vicinity_spec u).card_le
  have hself : ∀ u, u ∈ O.vicinity u := fun u => (O.vicinity_spec u).self_mem hw hK
  have hKh_pos : 1 ≤ K ^ h := Nat.one_le_pow h K hK
  have hKh_le_sq : K ^ h ≤ K ^ (2 * h) := by
    have hmul : K ^ h * 1 ≤ K ^ h * K ^ h := Nat.mul_le_mul_left (K ^ h) hKh_pos
    simpa [two_mul, pow_add] using hmul
  dsimp only [queryWork]
  split_ifs
  · have hws := bfsWork_le hK hcard hself s h
    have hwt := bfsWork_le hK hcard hself t h
    have hAs := card_bfsLayer_le hK hcard hself s h
    have hAt := card_bfsLayer_le hK hcard hself t h
    have hpair : (bfsLayer O.vicinity s h ×ˢ bfsLayer O.vicinity t h).card ≤ K ^ (2 * h) := by
      rw [Finset.card_product, two_mul, pow_add]
      exact Nat.mul_le_mul hAs hAt
    have hsum :
        (∑ uv ∈ bfsLayer O.vicinity s h ×ˢ bfsLayer O.vicinity t h,
          match O.closestPivot uv.1, O.closestPivot uv.2 with
          | some pu, some pv => O.inner.querySteps pu pv + 1
          | _, _ => 1) ≤ (k + 1) * K ^ (2 * h) := by
      calc _ ≤ ∑ _uv ∈ bfsLayer O.vicinity s h ×ˢ bfsLayer O.vicinity t h, (k + 1) := by
            refine Finset.sum_le_sum fun uv _ => ?_
            cases O.closestPivot uv.1 with
            | none => dsimp only; omega
            | some pu =>
              cases O.closestPivot uv.2 with
              | none => dsimp only; omega
              | some pv => exact Nat.add_le_add_right (O.inner.querySteps_le pu pv) 1
        _ = (bfsLayer O.vicinity s h ×ˢ bfsLayer O.vicinity t h).card * (k + 1) := by
            simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ K ^ (2 * h) * (k + 1) := Nat.mul_le_mul_right (k + 1) hpair
        _ = (k + 1) * K ^ (2 * h) := mul_comm _ _
    have h1 : 1 ≤ K ^ (2 * h) := le_trans hKh_pos hKh_le_sq
    calc 1 + bfsWork O.vicinity s h + bfsWork O.vicinity t h +
          ∑ uv ∈ bfsLayer O.vicinity s h ×ˢ bfsLayer O.vicinity t h,
            (match O.closestPivot uv.1, O.closestPivot uv.2 with
            | some pu, some pv => O.inner.querySteps pu pv + 1
            | _, _ => 1)
        ≤ K ^ (2 * h) + K ^ (2 * h) + K ^ (2 * h) + (k + 1) * K ^ (2 * h) := by
          omega
      _ = (k + 4) * K ^ (2 * h) := by ring
  · have h1 : 1 ≤ K ^ (2 * h) := le_trans hKh_pos hKh_le_sq
    have h2 : K ^ (2 * h) ≤ (k + 4) * K ^ (2 * h) := by nlinarith
    exact le_trans h1 h2

end HierarchyOracle

end HierarchyOracleStructure

section CorrectnessLemma8

variable {V : Type*}

private lemma graphEDist_le_queryEstimate1 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {W : ℝ} {K k : ℕ} (hw : BoundedPosWeights G w W) (O : HierarchyOracle G w K k)
    (h : ℕ) (s t : V) :
    graphEDist G w s t ≤ O.queryEstimate1 h s t := by
  dsimp only [HierarchyOracle.queryEstimate1]
  split_ifs with ht
  · cases hval : bfsEst G w O.vicinity s h t with
    | top => exact le_top
    | coe r =>
      have hreach : ∀ u, ∀ v ∈ O.vicinity u, G.Reachable u v := fun u v hv =>
        (O.vicinity_spec u).reachable hv
      obtain ⟨hst, hle⟩ := vertexDist_le_bfsEst hw.nonneg hreach hval
      rw [graphEDist_of_reachable hst]
      exact WithTop.coe_le_coe.mpr hle
  · exact le_top

private lemma graphEDist_le_queryEstimate2 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {W : ℝ} {K k : ℕ} (hw : BoundedPosWeights G w W) (hk : 1 ≤ k)
    (O : HierarchyOracle G w K k) (h : ℕ) (s t : V) :
    graphEDist G w s t ≤ O.queryEstimate2 h s t := by
  have hreach : ∀ u, ∀ v ∈ O.vicinity u, G.Reachable u v := fun u v hv =>
    (O.vicinity_spec u).reachable hv
  have hinner := (hasSubsetMultStretch_iff.mp (O.inner.hasSubsetMultStretch hw hk))
  dsimp only [HierarchyOracle.queryEstimate2]
  refine Finset.le_inf fun ⟨u, v⟩ _ => ?_
  cases hpu : O.closestPivot u with
  | none => exact le_top
  | some pu =>
    cases hpv : O.closestPivot v with
    | none => exact le_top
    | some pv =>
      obtain ⟨hpu_piv, hpu_reach, _⟩ := O.closestPivot_some hpu
      obtain ⟨hpv_piv, hpv_reach, _⟩ := O.closestPivot_some hpv
      have hsu : graphEDist G w s u ≤ bfsEst G w O.vicinity s h u := by
        cases hv : bfsEst G w O.vicinity s h u with
        | top => exact le_top
        | coe r =>
          obtain ⟨hr, hle⟩ := vertexDist_le_bfsEst hw.nonneg hreach hv
          rw [graphEDist_of_reachable hr]
          exact WithTop.coe_le_coe.mpr hle
      have htv : graphEDist G w v t ≤ bfsEst G w O.vicinity t h v := by
        rw [graphEDist_comm]
        cases hv : bfsEst G w O.vicinity t h v with
        | top => exact le_top
        | coe r =>
          obtain ⟨hr, hle⟩ := vertexDist_le_bfsEst hw.nonneg hreach hv
          rw [graphEDist_of_reachable hr]
          exact WithTop.coe_le_coe.mpr hle
      have hpp : graphEDist G w pu pv ≤ O.inner.query pu pv := by
        by_cases hr : G.Reachable pu pv
        · obtain ⟨r, hr_eq, hlo, _⟩ := (hinner pu hpu_piv pv hpv_piv).2 hr
          rw [graphEDist_of_reachable hr, hr_eq]
          exact WithTop.coe_le_coe.mpr hlo
        · rw [graphEDist_of_not_reachable hr, (hinner pu hpu_piv pv hpv_piv).1 hr]
      calc graphEDist G w s t
          ≤ graphEDist G w s u + graphEDist G w u t := graphEDist_triangle hw.nonneg s u t
        _ ≤ graphEDist G w s u + (graphEDist G w u pu + graphEDist G w pu t) := by
            gcongr; exact graphEDist_triangle hw.nonneg u pu t
        _ ≤ graphEDist G w s u + (graphEDist G w u pu + (graphEDist G w pu pv +
              graphEDist G w pv t)) := by
            gcongr; exact graphEDist_triangle hw.nonneg pu pv t
        _ ≤ graphEDist G w s u + (graphEDist G w u pu + (graphEDist G w pu pv +
              (graphEDist G w pv v + graphEDist G w v t))) := by
            gcongr; exact graphEDist_triangle hw.nonneg pv v t
        _ = graphEDist G w s u + graphEDist G w u pu + graphEDist G w pu pv +
              graphEDist G w pv v + graphEDist G w v t := by
            ac_rfl
        _ ≤ bfsEst G w O.vicinity s h u + graphEDist G w u pu + O.inner.query pu pv +
              graphEDist G w pv v + bfsEst G w O.vicinity t h v := by
            gcongr

/-- **Repaired Lemma 8 (`lem:correctness-hierarchy`, `main.tex:769-800`)**:
For any `HierarchyOracle` whose pivot set hits every `K`-vicinity in components of size `> K`,
repaired Algorithm 2 (`O.queryDist ⌈4k / ε⌉₊`) achieves stretch `(2k - 1 + ε, 4kW)` on all
vertex pairs. -/
theorem lemma_correctness_hierarchy [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {W : ℝ} {K k : ℕ}
    (hw : BoundedPosWeights G w W) (hk : 1 ≤ k) (O : HierarchyOracle G w K k)
    (hhit : ∀ v : V, K < (reachableFinset G v).card → ∃ u ∈ O.vicinity v, u ∈ O.pivots)
    {ε : ℝ} (hε : 0 < ε) :
    HasStretch G w (2 * (k : ℝ) - 1 + ε) (4 * (k : ℝ) * W)
      (O.queryDist ⌈4 * (k : ℝ) / ε⌉₊) := by
  set h := ⌈4 * (k : ℝ) / ε⌉₊
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2k_ge1 : (1 : ℝ) ≤ 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2k_cast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * k := by omega
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  have hreach_vic : ∀ u, ∀ v ∈ O.vicinity u, G.Reachable u v := fun u v hv =>
    (O.vicinity_spec u).reachable hv
  have hinner := (hasSubsetMultStretch_iff.mp (O.inner.hasSubsetMultStretch hw hk))
  rw [hasStretch_iff]
  intro s t
  constructor
  · intro hnot
    have hneq : O.compId s ≠ O.compId t := fun heq => hnot ((O.compId_eq_iff s t).mp heq)
    simp [HierarchyOracle.queryDist, hneq]
  · intro hst
    have hcomp : O.compId s = O.compId t := (O.compId_eq_iff s t).mpr hst
    have hlo_edist : graphEDist G w s t ≤ O.queryDist h s t := by
      simp only [HierarchyOracle.queryDist, hcomp, ↓reduceIte, le_min_iff]
      exact ⟨graphEDist_le_queryEstimate1 hw O h s t,
        graphEDist_le_queryEstimate2 hw hk O h s t⟩
    set d := vertexDist G w s t
    have hd_nn : 0 ≤ d := vertexDist_nonneg hw.nonneg s t
    set δ : ℝ := ε / (2 * (k : ℝ))
    have hδ : 0 < δ := by positivity
    have hceil_eq : ⌈2 / δ⌉₊ = h := by
      congr 1
      dsimp only [δ]
      field_simp [hk_posR.ne', hε.ne']
      ring
    set r : ℝ := δ / 2 * d + W
    obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist hw.nonneg hst
    have hhi_edist : O.queryDist h s t ≤ (((2 * (k : ℝ) - 1 + ε) * d + 4 * (k : ℝ) * W : ℝ) :
        WithTop ℝ) := by
      by_cases hall : ∀ v ∈ p.support, IsSmallBallVertex G w O.vicinity r v
      · obtain ⟨ht_in, ht_est⟩ := lemma_property_H_part_i hw hreach_vic p hp hδ hall
        rw [hceil_eq] at ht_in ht_est
        have hq1 : O.queryEstimate1 h s t = (d : WithTop ℝ) := by
          simp [HierarchyOracle.queryEstimate1, ht_in, ht_est, d]
        have hle1 : O.queryDist h s t ≤ (d : WithTop ℝ) := by
          simp only [HierarchyOracle.queryDist, hcomp, ↓reduceIte]
          exact (min_le_left _ _).trans_eq hq1
        refine hle1.trans (WithTop.coe_le_coe.mpr ?_)
        have hW_nn : 0 ≤ W := hw.W_nonneg
        nlinarith
      · push Not at hall
        obtain ⟨v_s, v_t, _, _, hvs_bad, hvt_bad, hvs_As, hvt_At, hvs_est, hvt_est, hsum_d⟩ :=
          exists_closest_not_small_endpoints hw hreach_vic p hp hδ hall
        rw [hceil_eq] at hvs_As hvt_At hvs_est hvt_est
        -- Pivot within distance `r` of `v_s` and of `v_t`:
        have hgood_piv : ∀ v, ¬IsSmallBallVertex G w O.vicinity r v →
            ∃ pv : V, O.closestPivot v = some pv ∧ pv ∈ O.pivots ∧ G.Reachable v pv ∧
              vertexDist G w v pv ≤ r := by
          intro v hv_bad
          obtain ⟨hsub, hlarge, _⟩ := isKClosest_subset_metricBall_of_not_small
            (O.vicinity_spec v) hv_bad
          obtain ⟨q, hq_vic, hq_piv⟩ := hhit v hlarge
          have hq_ball := mem_metricBall_iff.mp (hsub hq_vic)
          cases hcp : O.closestPivot v with
          | none => exact absurd hq_ball.1 (O.closestPivot_none hcp q hq_piv)
          | some pv =>
            obtain ⟨hpv_piv, hpv_reach, hpv_min⟩ := O.closestPivot_some hcp
            exact ⟨pv, rfl, hpv_piv, hpv_reach, (hpv_min q hq_piv hq_ball.1).trans hq_ball.2⟩
        obtain ⟨pu, hcp_s, hpu_piv, hpu_reach, hpu_dist⟩ := hgood_piv v_s hvs_bad
        obtain ⟨pv, hcp_t, hpv_piv, hpv_reach, hpv_dist⟩ := hgood_piv v_t hvt_bad
        have hreach_sv : G.Reachable s v_s := (vertexDist_le_bfsEst hw.nonneg hreach_vic hvs_est).1
        have hreach_tv : G.Reachable t v_t := (vertexDist_le_bfsEst hw.nonneg hreach_vic hvt_est).1
        have hreach_vv : G.Reachable v_s v_t := (hreach_sv.symm.trans hst).trans hreach_tv
        have hreach_pp : G.Reachable pu pv := (hpu_reach.symm.trans hreach_vv).trans hpv_reach
        obtain ⟨r_in, hr_in_eq, _, hr_in_hi⟩ := (hinner pu hpu_piv pv hpv_piv).2 hreach_pp
        rw [h2k_cast] at hr_in_hi
        have hmem_prod : (v_s, v_t) ∈ bfsLayer O.vicinity s h ×ˢ bfsLayer O.vicinity t h :=
          Finset.mem_product.mpr ⟨hvs_As, hvt_At⟩
        have hle2 : O.queryDist h s t ≤ O.queryEstimate2 h s t := by
          simp only [HierarchyOracle.queryDist, hcomp, ↓reduceIte]
          exact min_le_right _ _
        have hinf : O.queryEstimate2 h s t ≤
            bfsEst G w O.vicinity s h v_s + graphEDist G w v_s pu +
              O.inner.query pu pv + graphEDist G w pv v_t + bfsEst G w O.vicinity t h v_t := by
          have h1 := Finset.inf_le (f := fun uv : V × V =>
            match O.closestPivot uv.1, O.closestPivot uv.2 with
            | some pu', some pv' =>
                bfsEst G w O.vicinity s h uv.1 + graphEDist G w uv.1 pu' +
                  O.inner.query pu' pv' + graphEDist G w pv' uv.2 +
                  bfsEst G w O.vicinity t h uv.2
            | _, _ => ⊤) hmem_prod
          simpa [HierarchyOracle.queryEstimate2, hcp_s, hcp_t] using h1
        have hval_eq :
            bfsEst G w O.vicinity s h v_s + graphEDist G w v_s pu +
              O.inner.query pu pv + graphEDist G w pv v_t + bfsEst G w O.vicinity t h v_t =
            ((vertexDist G w s v_s + vertexDist G w v_s pu + r_in +
              vertexDist G w pv v_t + vertexDist G w t v_t : ℝ) : WithTop ℝ) := by
          rw [hvs_est, graphEDist_of_reachable hpu_reach, hr_in_eq,
            graphEDist_of_reachable hpv_reach.symm, hvt_est]
          simp [WithTop.coe_add]
        refine (hle2.trans (hinf.trans_eq hval_eq)).trans (WithTop.coe_le_coe.mpr ?_)
        have htri_pp : vertexDist G w pu pv ≤
            vertexDist G w v_s pu + vertexDist G w v_s v_t + vertexDist G w v_t pv := by
          have h1 := vertexDist_triangle hw.nonneg hpu_reach.symm (hreach_vv.trans hpv_reach)
          have h2 := vertexDist_triangle hw.nonneg hreach_vv hpv_reach
          rw [vertexDist_comm pu v_s] at h1
          linarith
        have hr_in_bound : r_in ≤
            (2 * (k : ℝ) - 1) *
              (vertexDist G w v_s pu + vertexDist G w v_s v_t + vertexDist G w v_t pv) :=
          hr_in_hi.trans (mul_le_mul_of_nonneg_left htri_pp (by linarith))
        have hsym1 : vertexDist G w pv v_t = vertexDist G w v_t pv := vertexDist_comm pv v_t
        have hsym2 : vertexDist G w t v_t = vertexDist G w v_t t := vertexDist_comm t v_t
        have hnn_sv : 0 ≤ vertexDist G w s v_s := vertexDist_nonneg hw.nonneg s v_s
        have hnn_vt : 0 ≤ vertexDist G w v_t t := vertexDist_nonneg hw.nonneg v_t t
        have h4kr : 4 * (k : ℝ) * r = ε * d + 4 * (k : ℝ) * W := by
          dsimp only [r, δ]
          field_simp [hk_posR.ne']
          ring
        rw [hsym1, hsym2]
        nlinarith
    have hne : O.queryDist h s t ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hhi_edist
    obtain ⟨val, hval⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [graphEDist_of_reachable hst, ← hval] at hlo_edist
    rw [← hval] at hhi_edist
    exact ⟨val, hval.symm, WithTop.coe_le_coe.mp hlo_edist, WithTop.coe_le_coe.mp hhi_edist⟩

end CorrectnessLemma8

section MainTheoremsSection5

variable {V : Type*}

/-- Construct a `HierarchyOracle` from valid `K`-vicinities `K_map`, pivot set `B`, and an inner
`SubsetThorupZwickOracle` on `B`. -/
theorem exists_hierarchyOracle [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {K k : ℕ} (K_map : V → Finset V) (hK : ∀ v, IsKClosest G w K v (K_map v))
    (B : Finset V) (inner : SubsetThorupZwickOracle G w B k) :
    ∃ O : HierarchyOracle G w K k,
      O.vicinity = K_map ∧ O.pivots = B ∧ O.inner.wordSpace = inner.wordSpace := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let compId : V → ℕ := fun v =>
    ((reachableFinset G v).image fun u => (e u).val).min'
      (Finset.image_nonempty.mpr ⟨v, mem_reachableFinset_iff.mpr Reachable.rfl⟩)
  have hcompId : ∀ u v : V, compId u = compId v ↔ G.Reachable u v := by
    intro u v
    constructor
    · intro heq
      set m := compId u
      have hm_u : m ∈ (reachableFinset G u).image (fun x => (e x).val) :=
        Finset.min'_mem _ _
      have hm_v : m ∈ (reachableFinset G v).image (fun x => (e x).val) := by
        rw [show m = compId v from heq]; exact Finset.min'_mem _ _
      rcases Finset.mem_image.mp hm_u with ⟨x, hx, hxe⟩
      rcases Finset.mem_image.mp hm_v with ⟨y, hy, hye⟩
      have hxy : x = y := e.injective (Fin.ext (hxe.trans hye.symm))
      subst hxy
      exact (mem_reachableFinset_iff.mp hx).trans (mem_reachableFinset_iff.mp hy).symm
    · intro hreach
      have hset : reachableFinset G u = reachableFinset G v := by
        ext x
        simp only [mem_reachableFinset_iff]
        exact ⟨fun hx => hreach.symm.trans hx, fun hx => hreach.trans hx⟩
      simp only [compId, hset]
  let reachPivots : V → Finset V := fun v => B.filter fun q => G.Reachable v q
  let closestPivot : V → Option V := fun v =>
    if hne : (reachPivots v).Nonempty then
      some (Finset.exists_min_image (reachPivots v) (fun q => vertexDist G w v q) hne).choose
    else none
  have hclosest_some : ∀ {v p : V}, closestPivot v = some p →
      p ∈ B ∧ G.Reachable v p ∧
      ∀ q ∈ B, G.Reachable v q → vertexDist G w v p ≤ vertexDist G w v q := by
    intro v p hcp
    by_cases hne : (reachPivots v).Nonempty
    · simp only [closestPivot, hne, ↓reduceDIte, Option.some.injEq] at hcp
      have hspec :=
        (Finset.exists_min_image (reachPivots v) (fun q => vertexDist G w v q) hne).choose_spec
      subst hcp
      have hmem := Finset.mem_filter.mp hspec.1
      exact ⟨hmem.1, hmem.2, fun q hq hr => hspec.2 q (Finset.mem_filter.mpr ⟨hq, hr⟩)⟩
    · simp only [closestPivot, hne, ↓reduceDIte, reduceCtorEq] at hcp
  have hclosest_none : ∀ {v : V}, closestPivot v = none → ∀ q ∈ B, ¬G.Reachable v q := by
    intro v hcp q hq hr
    have hne : (reachPivots v).Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hr⟩⟩
    simp only [closestPivot, hne, ↓reduceDIte, reduceCtorEq] at hcp
  exact ⟨⟨compId, hcompId, K_map, hK, B, closestPivot, hclosest_some, hclosest_none, inner⟩,
    rfl, rfl, rfl⟩

private lemma one_le_two_mul_log_of_ge_two' {n : ℕ} (hn : 2 ≤ n) :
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

/-- **Explicit finite Theorem 3 (`thm:hierarchy_DO`, `main.tex:222-229`)**:
For every finite undirected weighted graph `(G, w)` on `n ≥ 2` vertices with
`BoundedPosWeights G w W`, every `k ≥ 1`, `1 ≤ K ≤ n`, and `ε > 0`, there exists a
`HierarchyOracle G w K k` achieving:
1. Stretch `(2k - 1 + ε, 4kW)` via repaired Algorithm 2 (`O.queryDist ⌈4k / ε⌉₊`);
2. Explicit machine-word space
   `≤ 3n + 2nK + (4k + 1) * (18 n log n / K) ^ (1 + 1 / k)`;
3. Explicit query work `≤ (k + 4) * K ^ (2 * ⌈4k / ε⌉₊)`. -/
theorem theorem_hierarchy_DO_explicit [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {W : ℝ} (hw : BoundedPosWeights G w W)
    (hn : 2 ≤ Fintype.card V) {k K : ℕ} (hk : 1 ≤ k) (hK_pos : 1 ≤ K)
    (hK_le : K ≤ Fintype.card V) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : HierarchyOracle G w K k,
      HasStretch G w (2 * (k : ℝ) - 1 + ε) (4 * (k : ℝ) * W)
        (O.queryDist ⌈4 * (k : ℝ) / ε⌉₊) ∧
      (O.wordSpace : ℝ) ≤
        3 * (Fintype.card V : ℝ) + 2 * (Fintype.card V : ℝ) * K +
        (4 * (k : ℝ) + 1) *
          (18 * (Fintype.card V : ℝ) * Real.log (Fintype.card V) / K) ^ (1 + 1 / (k : ℝ)) ∧
      (∀ s t : V, O.queryWork ⌈4 * (k : ℝ) / ε⌉₊ s t ≤
        (k + 4) * K ^ (2 * ⌈4 * (k : ℝ) / ε⌉₊)) := by
  classical
  let K_map : V → Finset V := fun v => (exists_isKClosest G w K v).choose
  have hK_map : ∀ v, IsKClosest G w K v (K_map v) := fun v =>
    (exists_isKClosest G w K v).choose_spec
  obtain ⟨B, hB⟩ := exists_good_pivot_set hK_map hn hK_pos hK_le
  obtain ⟨inner, _, hinner_sp, _⟩ := theorem_lean_thorupZwick hw hk B
  obtain ⟨O, hO_vic, hO_piv, hO_in⟩ := exists_hierarchyOracle K_map hK_map B inner
  have hhit : ∀ v : V, K < (reachableFinset G v).card → ∃ u ∈ O.vicinity v, u ∈ O.pivots := by
    rw [hO_vic, hO_piv]
    exact fun v hv => hB.hits_large hv
  refine ⟨O, lemma_correctness_hierarchy hw hk O hhit hε, ?_,
    fun s t => O.queryWork_le hw hK_pos ⌈4 * (k : ℝ) / ε⌉₊ s t⟩
  have hws : (O.wordSpace : ℝ) ≤
      3 * (Fintype.card V : ℝ) + 2 * (Fintype.card V : ℝ) * K + (O.inner.wordSpace : ℝ) := by
    exact_mod_cast O.wordSpace_le
  have hB_card : (B.card : ℝ) ≤
      18 * (Fintype.card V : ℝ) * Real.log (Fintype.card V) / K := hB.card_le
  have hexp_nn : (0 : ℝ) ≤ 1 + 1 / (k : ℝ) := by positivity
  have hinner_bound : (O.inner.wordSpace : ℝ) ≤
      (4 * (k : ℝ) + 1) *
        (18 * (Fintype.card V : ℝ) * Real.log (Fintype.card V) / K) ^ (1 + 1 / (k : ℝ)) := by
    have hsp' : (O.inner.wordSpace : ℝ) ≤
        (4 * (k : ℝ) + 1) * (B.card : ℝ) ^ (1 + 1 / (k : ℝ)) := by
      rw [hO_in]; exact hinner_sp
    exact hsp'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg B.card) hB_card hexp_nn) (by positivity))
  linarith

/-- Helper algebra bounding `3n + 2nK + (4k + 1) * (18 n log n / K)^(1 + 1/k)` by
`C * (n / K)^(1 + 1/k) * (log n)^(1 + 1/k)` whenever `n ≥ 2`, `K ≥ 1`, and
`K ≤ C_K * n^(1 / (2k + 1))`. -/
private lemma hierarchy_space_algebra {n K k : ℕ} {C_K : ℝ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hK_pos : 1 ≤ K) (hCK_pos : 0 < C_K)
    (hK_le : (K : ℝ) ≤ C_K * (n : ℝ) ^ (1 / (2 * (k : ℝ) + 1))) :
    3 * (n : ℝ) + 2 * (n : ℝ) * K +
      (4 * (k : ℝ) + 1) * (18 * (n : ℝ) * Real.log (n : ℝ) / K) ^ (1 + 1 / (k : ℝ)) ≤
    (20 * C_K ^ (2 + 1 / (k : ℝ)) + 324 * (4 * (k : ℝ) + 1)) *
      ((n : ℝ) / (K : ℝ)) ^ (1 + 1 / (k : ℝ)) * (Real.log (n : ℝ)) ^ (1 + 1 / (k : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have h2log : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := one_le_two_mul_log_of_ge_two' hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hexp_le2 : 1 + 1 / (k : ℝ) ≤ 2 := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_posR.le
    linarith
  have hexp_nn : (0 : ℝ) ≤ 1 + 1 / (k : ℝ) := by positivity
  -- Term 1: `(18 n log n / K)^(1 + 1/k) ≤ 324 * (n / K)^(1 + 1/k) * (log n)^(1 + 1/k)`.
  have h18_le : (18 : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ 324 := by
    calc (18 : ℝ) ^ (1 + 1 / (k : ℝ))
        ≤ (18 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le2
      _ = 324 := by norm_num
  have hterm_inner :
      (18 * (n : ℝ) * Real.log (n : ℝ) / K) ^ (1 + 1 / (k : ℝ)) ≤
      324 * ((n : ℝ) / (K : ℝ)) ^ (1 + 1 / (k : ℝ)) * (Real.log (n : ℝ)) ^ (1 + 1 / (k : ℝ)) := by
    have hsplit : 18 * (n : ℝ) * Real.log (n : ℝ) / K =
        18 * (((n : ℝ) / (K : ℝ)) * Real.log (n : ℝ)) := by ring
    rw [hsplit, Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by positivity) hlog_pos.le, ← mul_assoc]
    gcongr
  -- Term 2: `n * K ≤ C_K ^ (2 + 1/k) * (n / K) ^ (1 + 1/k)`.
  have hK_pow : (K : ℝ) ^ (2 + 1 / (k : ℝ)) ≤
      C_K ^ (2 + 1 / (k : ℝ)) * (n : ℝ) ^ (1 / (k : ℝ)) := by
    have hexp_eq : 1 / (2 * (k : ℝ) + 1) * (2 + 1 / (k : ℝ)) = 1 / (k : ℝ) := by
      field_simp [h2k1_pos.ne', hk_posR.ne']
    calc (K : ℝ) ^ (2 + 1 / (k : ℝ))
        ≤ (C_K * (n : ℝ) ^ (1 / (2 * (k : ℝ) + 1))) ^ (2 + 1 / (k : ℝ)) :=
          Real.rpow_le_rpow hK_posR.le hK_le (by positivity)
      _ = C_K ^ (2 + 1 / (k : ℝ)) *
            ((n : ℝ) ^ (1 / (2 * (k : ℝ) + 1))) ^ (2 + 1 / (k : ℝ)) :=
          Real.mul_rpow hCK_pos.le (Real.rpow_nonneg hn_pos.le _)
      _ = C_K ^ (2 + 1 / (k : ℝ)) * (n : ℝ) ^ (1 / (k : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le, hexp_eq]
  have hnK_le : (n : ℝ) * (K : ℝ) ≤
      C_K ^ (2 + 1 / (k : ℝ)) * ((n : ℝ) / (K : ℝ)) ^ (1 + 1 / (k : ℝ)) := by
    rw [Real.div_rpow hn_pos.le hK_posR.le, mul_div_assoc',
      le_div_iff₀ (Real.rpow_pos_of_pos hK_posR _)]
    have hK_combine : (K : ℝ) * (K : ℝ) ^ (1 + 1 / (k : ℝ)) = (K : ℝ) ^ (2 + 1 / (k : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (K : ℝ)]
      rw [← Real.rpow_add hK_posR]
      congr 1; ring
    have hn_combine : (n : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)) = (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
    calc (n : ℝ) * (K : ℝ) * (K : ℝ) ^ (1 + 1 / (k : ℝ))
        = (n : ℝ) * ((K : ℝ) * (K : ℝ) ^ (1 + 1 / (k : ℝ))) := by ring
      _ = (n : ℝ) * (K : ℝ) ^ (2 + 1 / (k : ℝ)) := by rw [hK_combine]
      _ ≤ (n : ℝ) * (C_K ^ (2 + 1 / (k : ℝ)) * (n : ℝ) ^ (1 / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hK_pow hn_pos.le
      _ = C_K ^ (2 + 1 / (k : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (1 / (k : ℝ))) := by ring
      _ = C_K ^ (2 + 1 / (k : ℝ)) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by rw [hn_combine]
  have h1_le_4log : (1 : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ (1 + 1 / (k : ℝ)) := by
    have h2pow : (2 : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ 4 := by
      calc (2 : ℝ) ^ (1 + 1 / (k : ℝ))
          ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le2
        _ = 4 := by norm_num
    calc (1 : ℝ) = (1 : ℝ) ^ (1 + 1 / (k : ℝ)) := (Real.one_rpow _).symm
      _ ≤ (2 * Real.log (n : ℝ)) ^ (1 + 1 / (k : ℝ)) :=
          Real.rpow_le_rpow zero_le_one h2log hexp_nn
      _ = (2 : ℝ) ^ (1 + 1 / (k : ℝ)) * (Real.log (n : ℝ)) ^ (1 + 1 / (k : ℝ)) :=
          Real.mul_rpow (by norm_num) hlog_pos.le
      _ ≤ 4 * (Real.log (n : ℝ)) ^ (1 + 1 / (k : ℝ)) := by gcongr
  have hn_le_nK : (n : ℝ) ≤ (n : ℝ) * (K : ℝ) := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
    nlinarith
  have h5nK : 3 * (n : ℝ) + 2 * (n : ℝ) * (K : ℝ) ≤
      20 * C_K ^ (2 + 1 / (k : ℝ)) * ((n : ℝ) / (K : ℝ)) ^ (1 + 1 / (k : ℝ)) *
        (Real.log (n : ℝ)) ^ (1 + 1 / (k : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left h1_le_4log
      (show 0 ≤ C_K ^ (2 + 1 / (k : ℝ)) * ((n : ℝ) / (K : ℝ)) ^ (1 + 1 / (k : ℝ)) by positivity)
    linarith
  have h4k_nn : (0 : ℝ) ≤ 4 * (k : ℝ) + 1 := by positivity
  have hterm_inner' := mul_le_mul_of_nonneg_left hterm_inner h4k_nn
  linarith

/-- **Asymptotic Theorem 3 (`thm:hierarchy_DO`, `main.tex:222-229`)**:
For every positive integer `k ≥ 1`, every `ε > 0`, and every schedule `K : ℕ → ℕ` with
`K = ω(log n) ∩ O(n ^ (1 / (2k + 1)))`, there exist constants `C_space > 0`, `C_query > 0`,
and `N₀` such that every finite graph on `n ≥ N₀` vertices with `BoundedPosWeights G w W`
admits a `HierarchyOracle` achieving stretch `(2k - 1 + ε, 4kW)`, space
`≤ C_space * (n / K n) ^ (1 + 1 / k) * (log n) ^ (1 + 1 / k)`, and query work
`≤ C_query * (K n) ^ (2 * ⌈4k / ε⌉₊)`. -/
theorem theorem_hierarchy_DO {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) {K : ℕ → ℕ}
    (hK_omega : ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, C * Real.log (n : ℝ) ≤ (K n : ℝ))
    (hK_O : ∃ C_K : ℝ, 0 < C_K ∧ ∃ N : ℕ, ∀ n ≥ N,
      (K n : ℝ) ≤ C_K * (n : ℝ) ^ (1 / (2 * (k : ℝ) + 1))) :
    ∃ (C_space C_query : ℝ) (N₀ : ℕ), 0 < C_space ∧ 0 < C_query ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (W : ℝ),
        N₀ ≤ Fintype.card V → BoundedPosWeights G w W →
        ∃ O : HierarchyOracle G w (K (Fintype.card V)) k,
          HasStretch G w (2 * (k : ℝ) - 1 + ε) (4 * (k : ℝ) * W)
            (O.queryDist ⌈4 * (k : ℝ) / ε⌉₊) ∧
          (O.wordSpace : ℝ) ≤
            C_space * ((Fintype.card V : ℝ) / (K (Fintype.card V) : ℝ)) ^ (1 + 1 / (k : ℝ)) *
              (Real.log (Fintype.card V)) ^ (1 + 1 / (k : ℝ)) ∧
          (∀ s t : V, (O.queryWork ⌈4 * (k : ℝ) / ε⌉₊ s t : ℝ) ≤
            C_query * ((K (Fintype.card V) : ℝ) ^ (2 * ⌈4 * (k : ℝ) / ε⌉₊))) := by
  obtain ⟨C_K, hCK_pos, N_O, hN_O⟩ := hK_O
  obtain ⟨N_om, hN_om⟩ := hK_omega 2
  set N_pow : ℕ := ⌈C_K ^ (2 * k + 1)⌉₊ + 1
  set N₀ : ℕ := max (max 2 N_pow) (max N_O N_om)
  refine ⟨20 * C_K ^ (2 + 1 / (k : ℝ)) + 324 * (4 * (k : ℝ) + 1), (k : ℝ) + 4, N₀,
    by positivity, by positivity, ?_⟩
  intro V _ _ G w W hn_ge hw
  set n := Fintype.card V
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
  have hn_pow : N_pow ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
  have hn_O : N_O ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
  have hn_om : N_om ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn2
  have h2log := one_le_two_mul_log_of_ge_two' hn2
  have hK_ge1R : (1 : ℝ) ≤ (K n : ℝ) := le_trans h2log (hN_om n hn_om)
  have hK_pos : 1 ≤ K n := by exact_mod_cast hK_ge1R
  have hK_ub : (K n : ℝ) ≤ C_K * (n : ℝ) ^ (1 / (2 * (k : ℝ) + 1)) := hN_O n hn_O
  have hK_le_n : K n ≤ n := by
    have hCK_pow_le_n : C_K ^ (2 * k + 1) ≤ (n : ℝ) := by
      have h1 : (⌈C_K ^ (2 * k + 1)⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hn_pow
      exact le_trans (Nat.le_ceil _) h1
    have h2k1_pos : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
    have hCK_le : C_K ≤ (n : ℝ) ^ (1 / (2 * (k : ℝ) + 1)) := by
      calc C_K = (C_K ^ (2 * k + 1)) ^ (1 / (2 * (k : ℝ) + 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hCK_pos.le]
            have hmul : ((2 * k + 1 : ℕ) : ℝ) * (1 / (2 * (k : ℝ) + 1)) = 1 := by
              push_cast; field_simp
            rw [hmul, Real.rpow_one]
        _ ≤ (n : ℝ) ^ (1 / (2 * (k : ℝ) + 1)) :=
            Real.rpow_le_rpow (pow_nonneg hCK_pos.le _) hCK_pow_le_n (by positivity)
    have hprod_le : C_K * (n : ℝ) ^ (1 / (2 * (k : ℝ) + 1)) ≤ (n : ℝ) := by
      calc C_K * (n : ℝ) ^ (1 / (2 * (k : ℝ) + 1))
          ≤ (n : ℝ) ^ (1 / (2 * (k : ℝ) + 1)) * (n : ℝ) ^ (1 / (2 * (k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hCK_le (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (2 / (2 * (k : ℝ) + 1)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by
            rw [div_le_one (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)]
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith)
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast hK_ub.trans hprod_le
  obtain ⟨O, hstr, hsp, hwk⟩ := theorem_hierarchy_DO_explicit hw hn2 hk hK_pos hK_le_n hε
  refine ⟨O, hstr, hsp.trans (hierarchy_space_algebra hn2 hk hK_pos hCK_pos hK_ub),
    fun s t => by exact_mod_cast hwk s t⟩

/-- **Corollary 4 (`cor:2k-1+eps-oracle`, `main.tex:236-241`)**:
For all positive integers `k ≥ 1`, `t ≥ 1`, and real `0 < c ≤ (4 - 4 / (2k + 1)) * t`, setting
`ε = 1 / t` and `K = ⌊n ^ (c / (8kt))⌋₊` yields a distance oracle with stretch
`(2k - 1 + 1 / t, 4kW)`, space `O(n ^ (1 + (1 / k) * (1 - c / (8t))) * (log n) ^ (1 + 1 / k))`,
and query time `O(n ^ c)`. -/
theorem corollary_hierarchy_DO {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ (4 - 4 / (2 * (k : ℝ) + 1)) * (t : ℝ)) :
    ∃ (C_space C_query : ℝ) (N₀ : ℕ), 0 < C_space ∧ 0 < C_query ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (W : ℝ),
        N₀ ≤ Fintype.card V → BoundedPosWeights G w W →
        let K := ⌊(Fintype.card V : ℝ) ^ (c / (8 * (k : ℝ) * (t : ℝ)))⌋₊
        ∃ O : HierarchyOracle G w K k,
          HasStretch G w (2 * (k : ℝ) - 1 + 1 / (t : ℝ)) (4 * (k : ℝ) * W)
            (O.queryDist (4 * k * t)) ∧
          (O.wordSpace : ℝ) ≤
            C_space * (Fintype.card V : ℝ) ^ (1 + (1 / (k : ℝ)) * (1 - c / (8 * (t : ℝ)))) *
              (Real.log (Fintype.card V)) ^ (1 + 1 / (k : ℝ)) ∧
          (∀ s t_v : V, (O.queryWork (4 * k * t) s t_v : ℝ) ≤
            C_query * (Fintype.card V : ℝ) ^ c) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  set α : ℝ := c / (8 * (k : ℝ) * (t : ℝ))
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / (2 * (k : ℝ) + 1) := by
    have h4 : (4 - 4 / (2 * (k : ℝ) + 1)) * (t : ℝ) =
        8 * (k : ℝ) * (t : ℝ) / (2 * (k : ℝ) + 1) := by
      field_simp [h2k1_pos.ne']
      ring
    rw [h4] at hc_le
    dsimp only [α]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (k : ℝ) * (t : ℝ)) h2k1_pos]
    have hmul := (le_div_iff₀ h2k1_pos).mp hc_le
    linarith
  set N₀ : ℕ := max 2 (⌈(2 : ℝ) ^ (8 * (k : ℝ) * (t : ℝ) / c)⌉₊ + 1)
  refine ⟨4 * (20 + 324 * (4 * (k : ℝ) + 1)), (k : ℝ) + 4, N₀,
    by positivity, by positivity, ?_⟩
  intro V _ _ G w W hn_ge hw
  set n := Fintype.card V
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn2
  have h2pow_le_n : (2 : ℝ) ^ (8 * (k : ℝ) * (t : ℝ) / c) ≤ (n : ℝ) := by
    have h1 : (⌈(2 : ℝ) ^ (8 * (k : ℝ) * (t : ℝ) / c)⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn_ge)
    exact le_trans (Nat.le_ceil _) h1
  have h2_le_rpow : (2 : ℝ) ≤ (n : ℝ) ^ α := by
    calc (2 : ℝ)
        = ((2 : ℝ) ^ (8 * (k : ℝ) * (t : ℝ) / c)) ^ α := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hmul : 8 * (k : ℝ) * (t : ℝ) / c * α = 1 := by
            dsimp only [α]; field_simp [hk_pos.ne', ht_pos.ne', hc_pos.ne']
          rw [hmul, Real.rpow_one]
      _ ≤ (n : ℝ) ^ α :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2pow_le_n hα_pos.le
  set K := ⌊(n : ℝ) ^ α⌋₊
  have hK_ge2 : 2 ≤ K := Nat.le_floor h2_le_rpow
  have hK_pos : 1 ≤ K := le_trans (by decide : 1 ≤ 2) hK_ge2
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_le_rpow : (K : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hhalf_rpow_le_K : (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ α)
    have hK_ge2R : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
    linarith
  have hK_le_pow : (K : ℝ) ≤ 1 * (n : ℝ) ^ (1 / (2 * (k : ℝ) + 1)) := by
    rw [one_mul]
    exact hK_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 hα_le)
  have hK_le_n : K ≤ n := by
    have h1 : (n : ℝ) ^ (1 / (2 * (k : ℝ) + 1)) ≤ (n : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1
        (div_le_one_of_le₀ (by linarith) h2k1_pos.le)
    have h2 : (K : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h2
  have hε : 0 < (1 : ℝ) / (t : ℝ) := by positivity
  have hceil : ⌈4 * (k : ℝ) / (1 / (t : ℝ))⌉₊ = 4 * k * t := by
    have heq : 4 * (k : ℝ) / (1 / (t : ℝ)) = ((4 * k * t : ℕ) : ℝ) := by
      push_cast; field_simp [ht_pos.ne']
    rw [heq, Nat.ceil_natCast]
  obtain ⟨O, hstr, hsp, hwk⟩ := theorem_hierarchy_DO_explicit hw hn2 hk hK_pos hK_le_n hε
  rw [hceil] at hstr hwk
  refine ⟨O, hstr, ?_, ?_⟩
  · -- Space bound:
    have halg := hierarchy_space_algebra hn2 hk hK_pos zero_lt_one hK_le_pow
    rw [Real.one_rpow, mul_one] at halg
    have hsp1 : (O.wordSpace : ℝ) ≤
        (20 + 324 * (4 * (k : ℝ) + 1)) *
          ((n : ℝ) / (K : ℝ)) ^ (1 + 1 / (k : ℝ)) * (Real.log (n : ℝ)) ^ (1 + 1 / (k : ℝ)) :=
      hsp.trans halg
    have hdiv_le : (n : ℝ) / (K : ℝ) ≤ 2 * (n : ℝ) ^ (1 - α) := by
      rw [div_le_iff₀ hK_posR]
      have hmul := mul_le_mul_of_nonneg_left hhalf_rpow_le_K
        (show 0 ≤ 2 * (n : ℝ) ^ (1 - α) by positivity)
      have hadd : (n : ℝ) ^ (1 - α) * (n : ℝ) ^ α = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
      linarith
    have hexp_nn : (0 : ℝ) ≤ 1 + 1 / (k : ℝ) := by positivity
    have hexp_le2 : 1 + 1 / (k : ℝ) ≤ 2 := by
      have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
      linarith
    have h2pow : (2 : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ 4 := by
      calc (2 : ℝ) ^ (1 + 1 / (k : ℝ))
          ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le2
        _ = 4 := by norm_num
    have hexp_comp : (1 - α) * (1 + 1 / (k : ℝ)) ≤
        1 + (1 / (k : ℝ)) * (1 - c / (8 * (t : ℝ))) := by
      have hid : (1 - α) * (1 + 1 / (k : ℝ)) =
          1 + (1 / (k : ℝ)) * (1 - c / (8 * (t : ℝ))) - α / (k : ℝ) := by
        dsimp only [α]; field_simp [hk_pos.ne', ht_pos.ne']; ring
      have hnn : 0 ≤ α / (k : ℝ) := by positivity
      linarith
    have hrpow_div : ((n : ℝ) / (K : ℝ)) ^ (1 + 1 / (k : ℝ)) ≤
        4 * (n : ℝ) ^ (1 + (1 / (k : ℝ)) * (1 - c / (8 * (t : ℝ)))) := by
      calc ((n : ℝ) / (K : ℝ)) ^ (1 + 1 / (k : ℝ))
          ≤ (2 * (n : ℝ) ^ (1 - α)) ^ (1 + 1 / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hdiv_le hexp_nn
        _ = (2 : ℝ) ^ (1 + 1 / (k : ℝ)) *
              ((n : ℝ) ^ (1 - α)) ^ (1 + 1 / (k : ℝ)) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _)
        _ = (2 : ℝ) ^ (1 + 1 / (k : ℝ)) * (n : ℝ) ^ ((1 - α) * (1 + 1 / (k : ℝ))) := by
            rw [← Real.rpow_mul hn_pos.le]
        _ ≤ 4 * (n : ℝ) ^ (1 + (1 / (k : ℝ)) * (1 - c / (8 * (t : ℝ)))) := by
            gcongr
    have hlog_nn : 0 ≤ (Real.log (n : ℝ)) ^ (1 + 1 / (k : ℝ)) :=
      Real.rpow_nonneg (Real.log_nonneg hn_ge1) _
    calc (O.wordSpace : ℝ)
        ≤ (20 + 324 * (4 * (k : ℝ) + 1)) *
            ((n : ℝ) / (K : ℝ)) ^ (1 + 1 / (k : ℝ)) *
            (Real.log (n : ℝ)) ^ (1 + 1 / (k : ℝ)) := hsp1
      _ ≤ (20 + 324 * (4 * (k : ℝ) + 1)) *
            (4 * (n : ℝ) ^ (1 + (1 / (k : ℝ)) * (1 - c / (8 * (t : ℝ))))) *
            (Real.log (n : ℝ)) ^ (1 + 1 / (k : ℝ)) := by gcongr
      _ = 4 * (20 + 324 * (4 * (k : ℝ) + 1)) *
            (n : ℝ) ^ (1 + (1 / (k : ℝ)) * (1 - c / (8 * (t : ℝ)))) *
            (Real.log (n : ℝ)) ^ (1 + 1 / (k : ℝ)) := by ring
  · -- Query work bound `≤ (k + 4) * n ^ c`:
    intro s t_v
    have hwkR : (O.queryWork (4 * k * t) s t_v : ℝ) ≤
        ((k : ℝ) + 4) * (K : ℝ) ^ (2 * (4 * k * t)) := by
      exact_mod_cast hwk s t_v
    have hpow : (K : ℝ) ^ (2 * (4 * k * t)) ≤ (n : ℝ) ^ c := by
      calc (K : ℝ) ^ (2 * (4 * k * t))
          ≤ ((n : ℝ) ^ α) ^ (2 * (4 * k * t)) :=
            pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le_rpow _
        _ = (n : ℝ) ^ (α * ((2 * (4 * k * t) : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        _ = (n : ℝ) ^ c := by
            congr 1; dsimp only [α]; push_cast; field_simp [hk_pos.ne', ht_pos.ne']; ring
    have hkn : (0 : ℝ) ≤ (k : ℝ) + 4 := by positivity
    nlinarith

end MainTheoremsSection5

section Algorithm2Counterexample

/-!
### Concrete Counterexample to Literal Algorithm 2 (`alg:query_hierarchy`, `main.tex:728-741`)

We construct a 14-vertex unweighted (`w _ = 1`, `W = 1`) connected graph consisting of:
* a 10-cycle `0 - 1 - 2 - 13 - 12 - 11 - 10 - 9 - 8 - 7 - 0` (so `s = 0`, `x = 1`, `t = 2` has
  `d(s, t) = 2`, while the opposite detour `0 - 7 - 8 - 9 - 10 - 11 - 12 - 13 - 2` has length `8`),
* three leaves `3, 4, 5` attached to `1` (so with `K = 4`, tie-breaking gives `K[1] = {1, 3, 4, 5}`
  and `{1, 3, 4, 5}` is a closed sink in `H` excluding `t = 2`),
* one dead-end leaf `6` attached to `0` (so `K[0] = {0, 1, 6, 7}`).

Taking `k = 1`, `ε = 1/10` (`⌈4k/ε⌉₊ = 40`), and `B = Finset.univ` (all 14 vertices are pivots,
which satisfies `IsGoodPivotSet G 4 K_map 18 B` since `14 ≤ 18 * 14 * log 14 / 4`), every `H`-walk
from `0` to `2` must traverse the detour and has weight `≥ 8`, while the 5-hop `H`-walk
`0 → 7 → 9 → 11 → 13 → 2` reaches `2` in `5 ≤ 40` hops with weight `8`. Hence literal Algorithm 2
enters the `if t ∈ A_40(s)` branch and returns `8`, violating the claimed stretch
`(2k - 1 + ε) · d(0, 2) + 4kW = 1.1 · 2 + 4 = 6.2`.
-/

private def ceAdjBool (u v : Fin 14) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 1 && b == 2) ||
  (a == 1 && b == 3) || (a == 1 && b == 4) || (a == 1 && b == 5) ||
  (a == 0 && b == 6) || (a == 0 && b == 7) ||
  (a == 7 && b == 8) || (a == 8 && b == 9) || (a == 9 && b == 10) ||
  (a == 10 && b == 11) || (a == 11 && b == 12) || (a == 12 && b == 13) ||
  (a == 2 && b == 13)

private def ceGraph : SimpleGraph (Fin 14) where
  Adj u v := ceAdjBool u v = true
  symm := ⟨fun u v h => by
    have hsymm : ∀ a b : Fin 14, ceAdjBool a b = ceAdjBool b a := by decide
    rwa [hsymm]⟩
  loopless := by
    have hloop : ∀ a : Fin 14, ceAdjBool a a = false := by decide
    exact ⟨fun a h => by simp [hloop a] at h⟩

private instance instDecidableRelCeGraphAdj : DecidableRel ceGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (ceAdjBool u v = true))

private def ceAttach (u : Fin 14) : Fin 14 :=
  match u.val with
  | 3 | 4 | 5 => 1
  | 6 => 0
  | _ => u

private def ceLeafPen (u : Fin 14) : ℕ :=
  match u.val with
  | 3 | 4 | 5 | 6 => 1
  | _ => 0

private def ceCycPos (u : Fin 14) : ℕ :=
  match u.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 13 => 3
  | 12 => 4
  | 11 => 5
  | 10 => 6
  | 9 => 7
  | 8 => 8
  | 7 => 9
  | _ => 0

private def ceDistNat (u v : Fin 14) : ℕ :=
  if u = v then 0
  else
    let pa := ceCycPos (ceAttach u)
    let pb := ceCycPos (ceAttach v)
    ceLeafPen u + ceLeafPen v + min ((pa + 10 - pb) % 10) ((pb + 10 - pa) % 10)

private lemma ceDistNat_self : ∀ u : Fin 14, ceDistNat u u = 0 := by decide

private lemma ceDistNat_tri :
    ∀ u v z : Fin 14, ceAdjBool u v = true → ceDistNat u z ≤ ceDistNat v z + 1 := by decide

private lemma ceDistNat_step :
    ∀ u v : Fin 14, u ≠ v →
      ∃ z : Fin 14, ceAdjBool u z = true ∧ ceDistNat z v + 1 = ceDistNat u v := by
  decide

private lemma ce_reachable_and_vertexDist (u v : Fin 14) :
    ceGraph.Reachable u v ∧ vertexDist ceGraph (fun _ => (1 : ℝ)) u v = (ceDistNat u v : ℝ) := by
  have hlb : ∀ {a b : Fin 14} (p : ceGraph.Walk a b),
      (ceDistNat a b : ℝ) ≤ walkLength (fun _ => (1 : ℝ)) p := by
    intro a b p
    induction p with
    | nil => simp [ceDistNat_self]
    | @cons x y z hxy q ih =>
      have htri : (ceDistNat x z : ℝ) ≤ (ceDistNat y z : ℝ) + 1 := by
        exact_mod_cast ceDistNat_tri x y z hxy
      change (ceDistNat x z : ℝ) ≤ 1 + walkLength (fun _ => (1 : ℝ)) q
      linarith
  have hub : ∀ (d : ℕ) (a b : Fin 14), ceDistNat a b = d →
      ∃ p : ceGraph.Walk a b, walkLength (fun _ => (1 : ℝ)) p = (d : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro a b h0
      have hab : a = b := by
        have hzero : ∀ x y : Fin 14, ceDistNat x y = 0 → x = y := by decide
        exact hzero a b h0
      subst hab
      exact ⟨Walk.nil, by simp⟩
    | succ d ih =>
      intro a b hd
      have hne : a ≠ b := by
        intro heq; subst heq; rw [ceDistNat_self] at hd; omega
      obtain ⟨z, haz, hdz⟩ := ceDistNat_step a b hne
      obtain ⟨q, hq⟩ := ih z b (by omega)
      refine ⟨Walk.cons haz q, ?_⟩
      change 1 + walkLength (fun _ => (1 : ℝ)) q = ((d + 1 : ℕ) : ℝ)
      rw [hq]; push_cast; ring
  obtain ⟨p, hp⟩ := hub (ceDistNat u v) u v rfl
  refine ⟨⟨p⟩, le_antisymm ?_ ?_⟩
  · exact (vertexDist_le (fun _ _ _ => zero_le_one) p).trans_eq hp
  · obtain ⟨q, -, hq⟩ := exists_isPath_walkLength_eq_vertexDist (w := fun _ => (1 : ℝ))
      (fun _ _ _ => zero_le_one) ⟨p⟩
    rw [← hq]
    exact hlb q

private def ceVicinity (u : Fin 14) : Finset (Fin 14) :=
  match u.val with
  | 0 => {0, 1, 6, 7}
  | 1 => {1, 3, 4, 5}
  | 2 => {2, 1, 13, 12}
  | 3 => {3, 1, 4, 5}
  | 4 => {4, 1, 3, 5}
  | 5 => {5, 1, 3, 4}
  | 6 => {6, 0, 1, 7}
  | 7 => {7, 0, 8, 9}
  | 8 => {8, 7, 9, 10}
  | 9 => {9, 8, 10, 11}
  | 10 => {10, 9, 11, 12}
  | 11 => {11, 10, 12, 13}
  | 12 => {12, 11, 13, 2}
  | _ => {13, 12, 2, 11}

private def cePot (u : Fin 14) : ℕ :=
  match u.val with
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | 10 => 4
  | 11 => 5
  | 12 => 6
  | 13 => 7
  | 2 => 8
  | _ => 0

private lemma ceVicinity_card : ∀ u : Fin 14, (ceVicinity u).card = 4 := by decide

private lemma ceVicinity_closest :
    ∀ u a b : Fin 14, a ∈ ceVicinity u → b ∉ ceVicinity u → ceDistNat u a ≤ ceDistNat u b := by
  decide

private lemma cePot_mono :
    ∀ u v : Fin 14, v ∈ ceVicinity u → cePot v ≤ cePot u + ceDistNat u v := by
  decide

private lemma ce_auxWalk_weight_ge {u v : Fin 14} {m : ℕ} (p : AuxWalk ceVicinity u v m) :
    (cePot v : ℝ) - (cePot u : ℝ) ≤ p.weight ceGraph (fun _ => (1 : ℝ)) := by
  induction p with
  | nil x => simp
  | @cons a b x _ h q ih =>
    rw [AuxWalk.weight_cons, (ce_reachable_and_vertexDist a b).2]
    have hstep : (cePot b : ℝ) ≤ (cePot a : ℝ) + (ceDistNat a b : ℝ) := by
      exact_mod_cast cePot_mono a b h.mem
    linarith

/-- **Public counterexample to literal Algorithm 2 (`alg:query_hierarchy`, `main.tex:728-741`)
and Lemma 8 (`lem:correctness-hierarchy`, `main.tex:769-800`)**:
Under all standing and local hypotheses of the paper (`UnitBoundedWeights G w 1`, `G.Connected`,
`K = 4`, `k = 1`, `ε = 1 / 10`, valid `IsKClosest` vicinities, `IsGoodPivotSet` with `B = V`, and
a valid `HierarchyOracle`), literal Algorithm 2 returns `8` on a vertex pair `(s, t)` at true
distance `d(s, t) = 2`, exceeding `(2k - 1 + ε) * d(s, t) + 4kW = 6.2` and refuting `HasStretch`.
On the exact same oracle `O`, repaired Algorithm 2 (`O.queryDist`) satisfies `HasStretch`. -/
theorem literal_algorithm2_counterexample :
    ∃ (G : SimpleGraph (Fin 14)) (w : Sym2 (Fin 14) → ℝ)
      (O : HierarchyOracle G w 4 1) (s t : Fin 14),
      UnitBoundedWeights G w 1 ∧
      G.Connected ∧
      IsGoodPivotSet G 4 O.vicinity 18 O.pivots ∧
      SimpleGraph.vertexDist G w s t = 2 ∧
      O.literalQueryDist ⌈4 * (1 : ℝ) / (1 / 10 : ℝ)⌉₊ s t = ((8 : ℝ) : WithTop ℝ) ∧
      ¬HasStretch G w (2 * (1 : ℝ) - 1 + (1 / 10 : ℝ)) (4 * (1 : ℝ) * 1)
        (O.literalQueryDist ⌈4 * (1 : ℝ) / (1 / 10 : ℝ)⌉₊) ∧
      HasStretch G w (2 * (1 : ℝ) - 1 + (1 / 10 : ℝ)) (4 * (1 : ℝ) * 1)
        (O.queryDist ⌈4 * (1 : ℝ) / (1 / 10 : ℝ)⌉₊) := by
  let w : Sym2 (Fin 14) → ℝ := fun _ => 1
  have hw_unit : UnitBoundedWeights ceGraph w 1 :=
    UnitBoundedWeights.intro le_rfl (fun _ _ _ => ⟨le_rfl, le_rfl⟩)
  have hw : BoundedPosWeights ceGraph w 1 := hw_unit.toBoundedPosWeights
  have hconn : ceGraph.Connected := ⟨fun u v => (ce_reachable_and_vertexDist u v).1⟩
  have hK : ∀ v : Fin 14, IsKClosest ceGraph w 4 v (ceVicinity v) := by
    intro v
    have hreach_univ : reachableFinset ceGraph v = Finset.univ := by
      ext u; simp [mem_reachableFinset_iff, (ce_reachable_and_vertexDist v u).1]
    refine IsKClosest.intro (fun u _ => mem_reachableFinset_iff.mpr
      (ce_reachable_and_vertexDist v u).1) ?_ ?_
    · rw [ceVicinity_card v, hreach_univ, Finset.card_univ, Fintype.card_fin]
      decide
    · intro a ha b _ hb
      rw [(ce_reachable_and_vertexDist v a).2, (ce_reachable_and_vertexDist v b).2]
      exact_mod_cast ceVicinity_closest v a b ha hb
  have hB_good : IsGoodPivotSet ceGraph 4 ceVicinity 18 Finset.univ := by
    refine IsGoodPivotSet.intro ?_
      (fun v _ => ⟨v, (hK v).self_mem hw (by decide), Finset.mem_univ v⟩)
    have h2log := one_le_two_mul_log_of_ge_two' (n := 14) (by decide)
    simp only [Finset.card_univ, Fintype.card_fin]
    norm_num at h2log ⊢
    linarith
  obtain ⟨inner, _, _, _⟩ := theorem_lean_thorupZwick (G := ceGraph) (w := w) hw
    (k := 1) le_rfl Finset.univ
  obtain ⟨O, hO_vic, hO_piv, _⟩ := exists_hierarchyOracle ceVicinity hK Finset.univ inner
  have hceil40 : ⌈4 * (1 : ℝ) / (1 / 10 : ℝ)⌉₊ = 40 := by
    have h40 : 4 * (1 : ℝ) / (1 / 10 : ℝ) = ((40 : ℕ) : ℝ) := by norm_num
    rw [h40, Nat.ceil_natCast]
  let hwalk5 : AuxWalk ceVicinity 0 2 5 :=
    AuxWalk.cons (AuxAdj.intro (by decide : (7 : Fin 14) ∈ ceVicinity 0) (by decide)) <|
    AuxWalk.cons (AuxAdj.intro (by decide : (9 : Fin 14) ∈ ceVicinity 7) (by decide)) <|
    AuxWalk.cons (AuxAdj.intro (by decide : (11 : Fin 14) ∈ ceVicinity 9) (by decide)) <|
    AuxWalk.cons (AuxAdj.intro (by decide : (13 : Fin 14) ∈ ceVicinity 11) (by decide)) <|
    AuxWalk.cons (AuxAdj.intro (by decide : (2 : Fin 14) ∈ ceVicinity 13) (by decide)) <|
    AuxWalk.nil 2
  have hwalk5_wt : hwalk5.weight ceGraph w = 8 := by
    simp only [hwalk5, AuxWalk.weight_cons, AuxWalk.weight_nil]
    dsimp only [w]
    rw [(ce_reachable_and_vertexDist 0 7).2, (ce_reachable_and_vertexDist 7 9).2,
      (ce_reachable_and_vertexDist 9 11).2, (ce_reachable_and_vertexDist 11 13).2,
      (ce_reachable_and_vertexDist 13 2).2]
    have h1 : ceDistNat 0 7 = 1 := by decide
    have h2 : ceDistNat 7 9 = 2 := by decide
    have h3 : ceDistNat 9 11 = 2 := by decide
    have h4 : ceDistNat 11 13 = 2 := by decide
    have h5 : ceDistNat 13 2 = 1 := by decide
    rw [h1, h2, h3, h4, h5]
    norm_num
  have h2_mem : (2 : Fin 14) ∈ bfsLayer O.vicinity 0 40 := by
    rw [hO_vic, mem_bfsLayer_iff]
    exact ⟨5, by decide, ⟨hwalk5⟩⟩
  have hbfs_eq : bfsEst ceGraph w O.vicinity 0 40 2 = ((8 : ℝ) : WithTop ℝ) := by
    rw [hO_vic]
    refine le_antisymm ?_ ?_
    · exact (bfsEst_le_auxWalk_weight ceGraph w ceVicinity hwalk5 (by decide)).trans_eq
        (by rw [hwalk5_wt])
    · rcases exists_auxWalk_weight_eq_bfsEst ceGraph w ceVicinity 0 2 40 with ⟨hnot, _⟩ |
          ⟨_, _, _, q, hq⟩
      · rw [← hO_vic] at hnot; exact absurd h2_mem hnot
      · rw [hq]
        apply WithTop.coe_le_coe.mpr
        have hge := ce_auxWalk_weight_ge q
        have hp0 : cePot 0 = 0 := by decide
        have hp2 : cePot 2 = 8 := by decide
        rw [hp0, hp2] at hge
        norm_num at hge ⊢
        linarith
  have hlit_eq : O.literalQueryDist ⌈4 * (1 : ℝ) / (1 / 10 : ℝ)⌉₊ 0 2 = ((8 : ℝ) : WithTop ℝ) := by
    rw [hceil40, HierarchyOracle.literalQueryDist]
    simp only [h2_mem, ↓reduceIte, hbfs_eq]
  have hd02 : vertexDist ceGraph w 0 2 = 2 := by
    rw [(ce_reachable_and_vertexDist 0 2).2]
    have : ceDistNat 0 2 = 2 := by decide
    rw [this]; norm_num
  have hnot_stretch :
      ¬HasStretch ceGraph w (2 * (1 : ℝ) - 1 + (1 / 10 : ℝ)) (4 * (1 : ℝ) * 1)
        (O.literalQueryDist ⌈4 * (1 : ℝ) / (1 / 10 : ℝ)⌉₊) := by
    intro hstr
    obtain ⟨r, hr_eq, _, hr_hi⟩ := (hasStretch_iff.mp hstr 0 2).2
      (ce_reachable_and_vertexDist 0 2).1
    have hr8 : r = 8 := WithTop.coe_injective (hr_eq.symm.trans hlit_eq)
    rw [hr8, hd02] at hr_hi
    norm_num at hr_hi
  have hrep_stretch :
      HasStretch ceGraph w (2 * (1 : ℝ) - 1 + (1 / 10 : ℝ)) (4 * (1 : ℝ) * 1)
        (O.queryDist ⌈4 * (1 : ℝ) / (1 / 10 : ℝ)⌉₊) := by
    have hhit : ∀ v : Fin 14, 4 < (reachableFinset ceGraph v).card →
        ∃ u ∈ O.vicinity v, u ∈ O.pivots := by
      rw [hO_vic, hO_piv]
      exact fun v hv => hB_good.hits_large hv
    have h := lemma_correctness_hierarchy hw (k := 1) le_rfl O hhit (ε := 1 / 10) (by norm_num)
    simpa using h
  exact ⟨ceGraph, w, O, 0, 2, hw_unit, hconn, by rwa [hO_vic, hO_piv], hd02, hlit_eq,
    hnot_stretch, hrep_stretch⟩

end Algorithm2Counterexample

section IntendedDomainWitness

private def witAdjBool (u v : Fin 6) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) ||
  (a == 3 && b == 4) || (a == 4 && b == 5) || (a == 0 && b == 5) ||
  (a == 0 && b == 3)

private def witGraph : SimpleGraph (Fin 6) where
  Adj u v := witAdjBool u v = true
  symm := ⟨fun u v h => by
    have hsymm : ∀ a b : Fin 6, witAdjBool a b = witAdjBool b a := by decide
    rwa [hsymm]⟩
  loopless := by
    have hloop : ∀ a : Fin 6, witAdjBool a a = false := by decide
    exact ⟨fun a h => by simp [hloop a] at h⟩

private instance instDecidableRelWitGraphAdj : DecidableRel witGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (witAdjBool u v = true))

private def witWeight (e : Sym2 (Fin 6)) : ℝ :=
  if e = s((0 : Fin 6), (3 : Fin 6)) then 3
  else if e = s((1 : Fin 6), (2 : Fin 6)) then 2
  else 1

/-- **Unconditional non-degenerate intended-domain joint-hypothesis witness**:
A concrete 6-vertex connected graph with genuinely non-constant weights in `[1, 3]` (`W = 3`),
nontrivial cutoff `K = 2`, hierarchy parameter `k = 2`, and `ε = 1 / 2` simultaneously satisfies
the hypotheses of `theorem_distance_oracle_explicit`, `theorem_lean_thorupZwick`, and
`theorem_hierarchy_DO_explicit`, yielding non-vacuous `NearExactOracle`, `SubsetThorupZwickOracle`,
and `HierarchyOracle` instances with verified stretch, path-reporting, space, and query-work
guarantees. -/
theorem nondegenerate_oracles_witness :
    ∃ (G : SimpleGraph (Fin 6)) (w : Sym2 (Fin 6) → ℝ),
      UnitBoundedWeights G w 3 ∧
      G.Connected ∧
      w s(0, 1) = 1 ∧ w s(0, 3) = 3 ∧
      (∃ O₁ : NearExactOracle G w 2,
        HasStretch G w (1 + 1 / 2) (2 * 3) (O₁.queryDist 2) ∧
        (∀ s t : Fin 6, ∀ r : ℝ, O₁.queryDist 2 s t = (r : WithTop ℝ) →
          ∃ P : G.Walk s t, walkLength w P = r)) ∧
      (∃ O₂ : HierarchyOracle G w 2 2,
        HasStretch G w (2 * (2 : ℝ) - 1 + 1 / 2) (4 * (2 : ℝ) * 3)
          (O₂.queryDist 16)) ∧
      (∃ O₃ : SubsetThorupZwickOracle G w ({0, 2, 4} : Finset (Fin 6)) 2,
        HasSubsetMultStretch G w ({0, 2, 4} : Finset (Fin 6)) 3 O₃.query ∧
        ∀ u v : Fin 6, O₃.querySteps u v ≤ 2) := by
  have hw_unit : UnitBoundedWeights witGraph witWeight 3 := by
    refine UnitBoundedWeights.intro (by norm_num) (fun u v _ => ?_)
    dsimp only [witWeight]
    split_ifs <;> constructor <;> norm_num
  have hw : BoundedPosWeights witGraph witWeight 3 := hw_unit.toBoundedPosWeights
  have hreach0 : ∀ v : Fin 6, witGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.rfl
    · exact ⟨Walk.cons (by decide : witGraph.Adj 0 1) Walk.nil⟩
    · exact ⟨Walk.cons (by decide : witGraph.Adj 0 1)
        (Walk.cons (by decide : witGraph.Adj 1 2) Walk.nil)⟩
    · exact ⟨Walk.cons (by decide : witGraph.Adj 0 3) Walk.nil⟩
    · exact ⟨Walk.cons (by decide : witGraph.Adj 0 5)
        (Walk.cons (by decide : witGraph.Adj 5 4) Walk.nil)⟩
    · exact ⟨Walk.cons (by decide : witGraph.Adj 0 5) Walk.nil⟩
  have hconn : witGraph.Connected := ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩
  have hw01 : witWeight s(0, 1) = 1 := by
    have h1 : s((0 : Fin 6), (1 : Fin 6)) ≠ s((0 : Fin 6), (3 : Fin 6)) := by decide
    have h2 : s((0 : Fin 6), (1 : Fin 6)) ≠ s((1 : Fin 6), (2 : Fin 6)) := by decide
    simp [witWeight, h1, h2]
  have hw03 : witWeight s(0, 3) = 3 := by simp [witWeight]
  obtain ⟨O₁, h1_str, h1_path, _, _⟩ := theorem_distance_oracle_explicit (V := Fin 6) hw
    (by decide : 2 ≤ Fintype.card (Fin 6)) (K := 2) (by decide) (by decide)
    (ε := 1 / 2) (by norm_num)
  have hceil1 : ⌈1 / (1 / 2 : ℝ)⌉₊ = 2 := by
    have : 1 / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [this, Nat.ceil_natCast]
  rw [hceil1] at h1_str h1_path
  obtain ⟨O₂, h2_str, _, _⟩ := theorem_hierarchy_DO_explicit (V := Fin 6) hw
    (by decide : 2 ≤ Fintype.card (Fin 6)) (k := 2) (K := 2) (by decide) (by decide) (by decide)
    (ε := 1 / 2) (by norm_num)
  have hceil2 : ⌈4 * ((2 : ℕ) : ℝ) / (1 / 2 : ℝ)⌉₊ = 16 := by
    have : 4 * ((2 : ℕ) : ℝ) / (1 / 2 : ℝ) = ((16 : ℕ) : ℝ) := by norm_num
    rw [this, Nat.ceil_natCast]
  rw [hceil2] at h2_str
  obtain ⟨O₃, h3_str, _, h3_steps⟩ := theorem_lean_thorupZwick (V := Fin 6) hw
    (k := 2) (by decide) ({0, 2, 4} : Finset (Fin 6))
  have h3_str' :
      HasSubsetMultStretch witGraph witWeight ({0, 2, 4} : Finset (Fin 6)) 3 O₃.query := by
    simpa using h3_str
  exact ⟨witGraph, witWeight, hw_unit, hconn, hw01, hw03,
    ⟨O₁, h1_str, h1_path⟩, ⟨O₂, by simpa using h2_str⟩, ⟨O₃, h3_str', h3_steps⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2307_11677
