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

public import Papers.arxiv_2307_11677.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hop-Distance and Exactness Properties of the Auxiliary Graph (Lemma 5)

This module proves Lemma 5 (`lem:property-H`) of Bilò, Chechik, Choudhary, Cohen, Friedrich, and
Schirneck, *"Improved Approximate Distance Oracles: Bypassing the Thorup-Zwick Bound in Dense
Graphs"* (`arXiv:2307.11677`, Section 4), together with:

* The exactness of the bounded-hop distance estimates `bfsEst` along the greedy jump sequences
  (required by Lemma 6 `lem:correctness-weighted` and Lemma 8 `lem:correctness-hierarchy`).
* The sharpened footnote bound (`main.tex:556-560`) replacing the global maximum edge weight `W`
  by `walkMaxEdgeWeight w p` along a shortest `s`-`t`-path `p`.
* The endpoint-prefix lemma reaching the first vertex `v_s` (and symmetrically `v_t`) outside
  `V_r` along `p` within `⌈2 / δ⌉₊` hops with exact bounded-hop distance `d(s, v_s)`.

## Implementation notes

In the proof of Lemma 5(ii) (`main.tex:605-609`), hopping from `y_{ℓ-1}` directly to `x_k`
achieves the hop bound `≤ ⌈1 / ε⌉₊`, but could backtrack along `P` if `d(s, y_{ℓ-1}) < d(s, x_k)`.
Choosing instead the largest `j ≤ ℓ - 1` with `d(t, y_j) ≤ d(t, x_k)` yields a strictly monotone
path `t = y_0 → ⋯ → y_j → x_k` in `H` of at most `ℓ ≤ ⌈1 / ε⌉₊` hops whose weight is *exactly*
`d(t, x_k)`, establishing `bfsEst G w K_map t ⌈1 / ε⌉₊ x_k = d(t, x_k)` cleanly without
backtracking.

## Main results

* `greedyJump_reach_target`: unified greedy-jump theorem reaching any prefix target `p.getVert T`
  whose strict predecessors lie in `V_r`, with exact `AuxWalk` weight and hop bound `⌈B / Δ⌉₊`.
* `lemma_property_H_part_i`: Lemma 5(i) — if `V(P) ⊆ V_r`, `t ∈ A_{⌈2/ε⌉}(s)` and
  `d_{⌈2/ε⌉}(s, t) = d(s, t)`.
* `lemma_property_H_part_ii`: Lemma 5(ii) + exactness — if `V(P) ⊆ V_r`, there exists
  `v ∈ V(P) ∩ A_{⌈1/ε⌉}(s) ∩ A_{⌈1/ε⌉}(t)` with `d_{⌈1/ε⌉}(s, v) = d(s, v)` and
  `d_{⌈1/ε⌉}(t, v) = d(t, v)`.
* `lemma_property_H_part_iii`: Lemma 5(iii) — if `V(P) ⊄ V_r`, there exists
  `z ∈ (V(P) \ V_r) ∩ (A_{⌈1/ε⌉}(s) ∪ A_{⌈1/ε⌉}(t))`.
* `exists_closest_not_small_endpoints`: Section 5 prefix lemma reaching the closest vertices
  `v_s, v_t ∈ V(P) \ V_r` to `s` and `t` in `≤ ⌈2/δ⌉₊` hops with exact distances.
-/

public section

namespace Papers.arxiv_2307_11677

open SimpleGraph

section GreedyJumpEngine

variable {V : Type*}

/-- One greedy step along a walk `p` bounded by `target`: from index `i < target`, jump to the
largest index `j ∈ [i, target]` with `vertexDist G w (p.getVert i) (p.getVert j) ≤ r`. -/
private noncomputable def greedyStep {G : SimpleGraph V} (w : Sym2 V → ℝ) {s t : V}
    (p : G.Walk s t) (target : ℕ) (r : ℝ) (i : ℕ) : ℕ := by
  classical
  exact if _ : i < target then
    let S := (Finset.Icc i target).filter fun j =>
      SimpleGraph.vertexDist G w (p.getVert i) (p.getVert j) ≤ r
    if hS : S.Nonempty then S.max' hS else target
  else target

/-- Iterated greedy jump indices along `p` starting at `0`. -/
private noncomputable def greedyIdx {G : SimpleGraph V} (w : Sym2 V → ℝ) {s t : V}
    (p : G.Walk s t) (target : ℕ) (r : ℝ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => greedyStep w p target r (greedyIdx w p target r m)

private lemma greedyStep_spec {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {s t : V} (p : G.Walk s t)
    (hp : walkLength w p = vertexDist G w s t)
    {target : ℕ} (htarget : target ≤ p.length)
    {Δ M : ℝ} (hΔ : 0 ≤ Δ) (hM : walkMaxEdgeWeight w p ≤ M)
    {i : ℕ} (hi : i < target) :
    let j := greedyStep w p target (Δ + M) i
    i < j ∧ j ≤ target ∧
    vertexDist G w (p.getVert i) (p.getVert j) ≤ Δ + M ∧
    (j < target → Δ < vertexDist G w (p.getVert i) (p.getVert j)) := by
  classical
  set r := Δ + M
  set S := (Finset.Icc i target).filter fun j =>
    SimpleGraph.vertexDist G w (p.getVert i) (p.getVert j) ≤ r
  have hi_lt_p : i < p.length := lt_of_lt_of_le hi htarget
  have hstep1_dist : vertexDist G w (p.getVert i) (p.getVert (i + 1)) ≤ r := by
    have h1 := vertexDist_getVert_succ_le_walkMaxEdgeWeight hw.nonneg p hi_lt_p
    linarith
  have hsucc_mem : i + 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.le_succ i, hi⟩, hstep1_dist⟩
  have hS_ne : S.Nonempty := ⟨i + 1, hsucc_mem⟩
  have hj_eq : greedyStep w p target r i = S.max' hS_ne := by
    simp only [greedyStep, hi, ↓reduceDIte, S, hS_ne]
  set j := S.max' hS_ne
  have hj_mem : j ∈ S := Finset.max'_mem S hS_ne
  have hj_le_target : j ≤ target := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1).2
  have hi_lt_j : i < j := lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_max' S (i + 1) hsucc_mem)
  have hj_dist : vertexDist G w (p.getVert i) (p.getVert j) ≤ r :=
    (Finset.mem_filter.mp hj_mem).2
  refine ⟨by rw [hj_eq]; exact hi_lt_j, by rw [hj_eq]; exact hj_le_target,
    by rw [hj_eq]; exact hj_dist, ?_⟩
  rw [hj_eq]
  intro hj_lt
  have hj1_not : j + 1 ∉ S := by
    intro hmem
    have hle := Finset.le_max' S (j + 1) hmem
    omega
  have hj1_icc : j + 1 ∈ Finset.Icc i target := Finset.mem_Icc.mpr ⟨by omega, hj_lt⟩
  have hj1_gt : r < vertexDist G w (p.getVert i) (p.getVert (j + 1)) := by
    by_contra hle
    push Not at hle
    exact hj1_not (Finset.mem_filter.mpr ⟨hj1_icc, hle⟩)
  have hj_lt_p : j < p.length := lt_of_lt_of_le hj_lt htarget
  have hsub_ij :=
    vertexDist_getVert_eq_sub hw.nonneg p hp hi_lt_j.le (le_trans hj_le_target htarget)
  have hsub_ij1 := vertexDist_getVert_eq_sub hw.nonneg p hp (by omega : i ≤ j + 1)
    (by omega : j + 1 ≤ p.length)
  have hsub_jj1 := vertexDist_getVert_eq_sub hw.nonneg p hp (Nat.le_succ j)
    (by omega : j + 1 ≤ p.length)
  have hstep_j := vertexDist_getVert_succ_le_walkMaxEdgeWeight hw.nonneg p hj_lt_p
  linarith

private lemma greedyIdx_mono_le {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {s t : V} (p : G.Walk s t)
    (hp : walkLength w p = vertexDist G w s t)
    {target : ℕ} (htarget : target ≤ p.length)
    {Δ M : ℝ} (hΔ : 0 ≤ Δ) (hM : walkMaxEdgeWeight w p ≤ M) (m : ℕ) :
    greedyIdx w p target (Δ + M) m ≤ target := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    simp only [greedyIdx]
    by_cases hlt : greedyIdx w p target (Δ + M) m < target
    · exact (greedyStep_spec hw p hp htarget hΔ hM hlt).2.1
    · simp only [greedyStep, hlt, ↓reduceDIte]
      exact le_rfl

private lemma greedyIdx_strictMono_while_lt {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {s t : V} (p : G.Walk s t)
    (hp : walkLength w p = vertexDist G w s t)
    {target : ℕ} (htarget : target ≤ p.length)
    {Δ M : ℝ} (hΔ : 0 ≤ Δ) (hM : walkMaxEdgeWeight w p ≤ M)
    {m : ℕ} (hm : greedyIdx w p target (Δ + M) m < target) :
    greedyIdx w p target (Δ + M) m < greedyIdx w p target (Δ + M) (m + 1) :=
  (greedyStep_spec hw p hp htarget hΔ hM hm).1

private lemma greedyIdx_ge_min {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {s t : V} (p : G.Walk s t)
    (hp : walkLength w p = vertexDist G w s t)
    {target : ℕ} (htarget : target ≤ p.length)
    {Δ M : ℝ} (hΔ : 0 ≤ Δ) (hM : walkMaxEdgeWeight w p ≤ M) (m : ℕ) :
    min m target ≤ greedyIdx w p target (Δ + M) m := by
  induction m with
  | zero => simp [greedyIdx]
  | succ m ih =>
    by_cases hlt : greedyIdx w p target (Δ + M) m < target
    · have hstep := greedyIdx_strictMono_while_lt hw p hp htarget hΔ hM hlt
      have : min m target ≤ greedyIdx w p target (Δ + M) m := ih
      omega
    · have heq : greedyIdx w p target (Δ + M) (m + 1) = target := by
        simp only [greedyIdx, greedyStep, hlt, ↓reduceDIte]
      rw [heq]
      exact min_le_right _ _

/-- Every prefix of `greedyIdx` before reaching `target` yields an exact-weight monotone
`AuxWalk` in `H` whenever all strict predecessors of `target` lie in `V_r`. -/
private lemma greedyIdx_auxWalk [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K_map : V → Finset V} {s t : V} (p : G.Walk s t)
    (hp : walkLength w p = vertexDist G w s t)
    {target : ℕ} (htarget : target ≤ p.length)
    {Δ M : ℝ} (hΔ : 0 ≤ Δ) (hM : walkMaxEdgeWeight w p ≤ M)
    (hsmall : ∀ i < target, IsSmallBallVertex G w K_map (Δ + M) (p.getVert i))
    {m : ℕ} (hm : ∀ j < m, greedyIdx w p target (Δ + M) j < target) :
    ∃ q : AuxWalk K_map s (p.getVert (greedyIdx w p target (Δ + M) m)) m,
      q.weight G w = vertexDist G w s (p.getVert (greedyIdx w p target (Δ + M) m)) := by
  induction m with
  | zero =>
    dsimp only [greedyIdx]
    refine ⟨(AuxWalk.nil s).copy (Walk.getVert_zero p).symm, ?_⟩
    rw [AuxWalk.weight_copy, AuxWalk.weight_nil, Walk.getVert_zero, vertexDist_self hw.nonneg]
  | succ m ih =>
    have hm_prev : ∀ j < m, greedyIdx w p target (Δ + M) j < target :=
      fun j hj => hm j (Nat.lt_succ_of_lt hj)
    set i := greedyIdx w p target (Δ + M) m
    set j := greedyIdx w p target (Δ + M) (m + 1)
    obtain ⟨q, hq⟩ := ih hm_prev
    have hm_lt : i < target := hm m (Nat.lt_succ_self m)
    have hspec := greedyStep_spec hw p hp htarget hΔ hM hm_lt
    have hij : i < j := hspec.1
    have hj_le : j ≤ target := hspec.2.1
    have hdist_le : vertexDist G w (p.getVert i) (p.getVert j) ≤ Δ + M := hspec.2.2.1
    have hreach : G.Reachable (p.getVert i) (p.getVert j) := by
      obtain ⟨_, p₂, _, _, _, _⟩ := exists_walk_split_two w p hij.le (le_trans hj_le htarget)
      exact ⟨p₂⟩
    have hmem_ball : p.getVert j ∈ metricBall G w (p.getVert i) (Δ + M) :=
      mem_metricBall_iff.mpr ⟨hreach, hdist_le⟩
    have hmem_K : p.getVert j ∈ K_map (p.getVert i) := (hsmall i hm_lt).subset hmem_ball
    have hne : p.getVert j ≠ p.getVert i := by
      intro heq
      have hlt := vertexDist_getVert_strictMono hw.pos p hp hij (le_trans hj_le htarget)
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    refine ⟨q.snoc (AuxAdj.intro hmem_K hne), ?_⟩
    rw [AuxWalk.weight_snoc, hq,
      vertexDist_getVert_eq_sub hw.nonneg p hp hij.le (le_trans hj_le htarget)]
    ring

/-- If `m` greedy steps have not yet reached `target` (i.e. `greedyIdx m < target`), then the
distance covered in `m` steps strictly exceeds `m * Δ`. -/
private lemma greedyIdx_dist_gt {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {s t : V} (p : G.Walk s t)
    (hp : walkLength w p = vertexDist G w s t)
    {target : ℕ} (htarget : target ≤ p.length)
    {Δ M : ℝ} (hΔ : 0 ≤ Δ) (hM : walkMaxEdgeWeight w p ≤ M)
    {m : ℕ} (hm_pos : 0 < m)
    (hm_lt : ∀ j ≤ m, greedyIdx w p target (Δ + M) j < target) :
    (m : ℝ) * Δ < vertexDist G w s (p.getVert (greedyIdx w p target (Δ + M) m)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hlt_m : greedyIdx w p target (Δ + M) m < target := hm_lt m (Nat.le_succ m)
    have hlt_succ : greedyIdx w p target (Δ + M) (m + 1) < target := hm_lt (m + 1) le_rfl
    have hspec := greedyStep_spec hw p hp htarget hΔ hM hlt_m
    have hstep_gt : Δ < vertexDist G w (p.getVert (greedyIdx w p target (Δ + M) m))
        (p.getVert (greedyIdx w p target (Δ + M) (m + 1))) := hspec.2.2.2 hlt_succ
    have hsub : vertexDist G w (p.getVert (greedyIdx w p target (Δ + M) m))
        (p.getVert (greedyIdx w p target (Δ + M) (m + 1))) =
        vertexDist G w s (p.getVert (greedyIdx w p target (Δ + M) (m + 1))) -
        vertexDist G w s (p.getVert (greedyIdx w p target (Δ + M) m)) :=
      vertexDist_getVert_eq_sub hw.nonneg p hp hspec.1.le (le_trans hspec.2.1 htarget)
    cases m with
    | zero =>
      have h0 : vertexDist G w s (p.getVert (greedyIdx w p target (Δ + M) 0)) = 0 := by
        simp [greedyIdx, vertexDist_self hw.nonneg]
      rw [Nat.cast_one, one_mul]
      linarith
    | succ m' =>
      have hprev := ih (Nat.succ_pos m') (fun j hj => hm_lt j (Nat.le_succ_of_le hj))
      push_cast at hprev ⊢
      linarith

/-- Unified greedy-jump reachability theorem: if `p` is a shortest `s`-`t`-walk, all strict
predecessors of `target ≤ p.length` lie in `V_{Δ + M}` where `walkMaxEdgeWeight w p ≤ M`, and
`d(s, p.getVert target) ≤ B`, then `p.getVert target` is reached from `s` in `H` in at most
`⌈B / Δ⌉₊` hops with exact `AuxWalk` weight `d(s, p.getVert target)`. -/
theorem greedyJump_reach_target [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K_map : V → Finset V} {s t : V} (p : G.Walk s t)
    (hp : walkLength w p = vertexDist G w s t)
    {target : ℕ} (htarget : target ≤ p.length)
    {Δ M B : ℝ} (hΔ : 0 < Δ) (hM : walkMaxEdgeWeight w p ≤ M)
    (hB : vertexDist G w s (p.getVert target) ≤ B)
    (hsmall : ∀ i < target, IsSmallBallVertex G w K_map (Δ + M) (p.getVert i)) :
    ∃ (k : ℕ) (_ : k ≤ ⌈B / Δ⌉₊) (q : AuxWalk K_map s (p.getVert target) k),
      q.weight G w = vertexDist G w s (p.getVert target) := by
  classical
  have hex : ∃ m : ℕ, greedyIdx w p target (Δ + M) m = target := by
    refine ⟨target, le_antisymm (greedyIdx_mono_le hw p hp htarget hΔ.le hM target) ?_⟩
    simpa using greedyIdx_ge_min hw p hp htarget hΔ.le hM target
  set m₀ := Nat.find hex
  have hm₀_eq : greedyIdx w p target (Δ + M) m₀ = target := Nat.find_spec hex
  have hm₀_lt : ∀ j < m₀, greedyIdx w p target (Δ + M) j < target := fun j hj =>
    lt_of_le_of_ne (greedyIdx_mono_le hw p hp htarget hΔ.le hM j) (Nat.find_min hex hj)
  obtain ⟨q, hq⟩ := greedyIdx_auxWalk hw p hp htarget hΔ.le hM hsmall hm₀_lt
  have hm₀_le : m₀ ≤ ⌈B / Δ⌉₊ := by
    rcases Nat.lt_or_ge m₀ 2 with hlt2 | hge2
    · interval_cases m₀
      · exact Nat.zero_le _
      · have h0_lt : 0 < target := by
          have := hm₀_lt 0 Nat.one_pos
          simpa [greedyIdx] using this
        have hpos_d : 0 < vertexDist G w s (p.getVert target) := by
          have := vertexDist_getVert_strictMono hw.pos p hp h0_lt htarget
          simpa [Walk.getVert_zero, vertexDist_self hw.nonneg] using this
        have hB_pos : 0 < B := lt_of_lt_of_le hpos_d hB
        have hdiv_pos : 0 < B / Δ := div_pos hB_pos hΔ
        exact Nat.one_le_iff_ne_zero.mpr (by
          intro hzero
          have hle := Nat.le_ceil (B / Δ)
          rw [hzero, Nat.cast_zero] at hle
          linarith)
    · have hm1_pos : 0 < m₀ - 1 := by omega
      have hgt := greedyIdx_dist_gt hw p hp htarget hΔ.le hM hm1_pos
        (fun j hj => hm₀_lt j (by omega))
      have hidx_lt : greedyIdx w p target (Δ + M) (m₀ - 1) < target := hm₀_lt (m₀ - 1) (by omega)
      have hd_lt : vertexDist G w s (p.getVert (greedyIdx w p target (Δ + M) (m₀ - 1))) <
          vertexDist G w s (p.getVert target) :=
        vertexDist_getVert_strictMono hw.pos p hp hidx_lt htarget
      have hmul_lt : ((m₀ - 1 : ℕ) : ℝ) * Δ < B := by linarith
      have hlt_div : ((m₀ - 1 : ℕ) : ℝ) < B / Δ := (lt_div_iff₀ hΔ).mpr hmul_lt
      have hlt_ceil : m₀ - 1 < ⌈B / Δ⌉₊ := by
        exact_mod_cast lt_of_lt_of_le hlt_div (Nat.le_ceil (B / Δ))
      omega
  have hv_eq : p.getVert (greedyIdx w p target (Δ + M) m₀) = p.getVert target :=
    congrArg p.getVert hm₀_eq
  refine ⟨m₀, hm₀_le, q.copy hv_eq, ?_⟩
  rw [AuxWalk.weight_copy, hq, hv_eq]

end GreedyJumpEngine

section LemmaPropertyH

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 5(i) (`lem:property-H`, sharpened with `M ≥ walkMaxEdgeWeight w p`)**:
If all vertices of a shortest `s`-`t`-path `p` lie in `V_{(ε/2) d(s, t) + M}`, then `t` is
reachable from `s` in `H` within `⌈2 / ε⌉₊` hops and `bfsEst` recovers `d(s, t)` exactly. -/
theorem lemma_property_H_part_i_sharp {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K_map : V → Finset V}
    (hreach : ∀ u, ∀ v ∈ K_map u, G.Reachable u v)
    {s t : V} (p : G.Walk s t) (hp : walkLength w p = vertexDist G w s t)
    {ε M : ℝ} (hε : 0 < ε) (hM : walkMaxEdgeWeight w p ≤ M)
    (hsmall : ∀ v ∈ p.support,
      IsSmallBallVertex G w K_map (ε / 2 * vertexDist G w s t + M) v) :
    t ∈ bfsLayer K_map s ⌈2 / ε⌉₊ ∧
    bfsEst G w K_map s ⌈2 / ε⌉₊ t = (vertexDist G w s t : WithTop ℝ) := by
  by_cases hst : s = t
  · subst hst
    refine ⟨self_mem_bfsLayer K_map s _, le_antisymm ?_ ?_⟩
    · exact (bfsEst_le_auxWalk_weight G w K_map (AuxWalk.nil s) (Nat.zero_le _)).trans_eq
        (by rw [AuxWalk.weight_nil, vertexDist_self hw.nonneg])
    · rcases exists_auxWalk_weight_eq_bfsEst G w K_map s s ⌈2 / ε⌉₊ with ⟨hnot, _⟩ |
          ⟨_, _, _, q, hq⟩
      · exact absurd (self_mem_bfsLayer K_map s _) hnot
      · rw [hq]
        exact WithTop.coe_le_coe.mpr (q.reachable_and_vertexDist_le hw.nonneg hreach).2
  · set d := vertexDist G w s t
    have hd_pos : 0 < d := vertexDist_pos_of_ne hw.pos ⟨p⟩ hst
    have hΔ_pos : 0 < ε / 2 * d := by positivity
    have hdiv : d / (ε / 2 * d) = 2 / ε := by
      field_simp [hd_pos.ne', hε.ne']
    have hB : vertexDist G w s (p.getVert p.length) ≤ d := by
      rw [Walk.getVert_length]
    obtain ⟨k, hk, q, hq⟩ := greedyJump_reach_target hw p hp le_rfl hΔ_pos hM hB
      (fun i _ => hsmall _ (Walk.getVert_mem_support p i))
    rw [hdiv] at hk
    have ht_eq : p.getVert p.length = t := Walk.getVert_length p
    have hmem : t ∈ bfsLayer K_map s ⌈2 / ε⌉₊ :=
      (mem_bfsLayer_iff K_map s t ⌈2 / ε⌉₊).mpr ⟨k, hk, ⟨q.copy ht_eq⟩⟩
    refine ⟨hmem, le_antisymm ?_ ?_⟩
    · have hle := bfsEst_le_auxWalk_weight G w K_map (q.copy ht_eq) hk
      have hwt : (q.copy ht_eq).weight G w = d := by
        rw [AuxWalk.weight_copy, hq, ht_eq]
      rwa [hwt] at hle
    · rcases exists_auxWalk_weight_eq_bfsEst G w K_map s t ⌈2 / ε⌉₊ with ⟨hnot, _⟩ |
          ⟨_, _, _, q', hq'⟩
      · exact absurd hmem hnot
      · rw [hq']
        exact WithTop.coe_le_coe.mpr (q'.reachable_and_vertexDist_le hw.nonneg hreach).2

/-- **Lemma 5(i) (`lem:property-H`, global `W` form)**. -/
theorem lemma_property_H_part_i {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K_map : V → Finset V}
    (hreach : ∀ u, ∀ v ∈ K_map u, G.Reachable u v)
    {s t : V} (p : G.Walk s t) (hp : walkLength w p = vertexDist G w s t)
    {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ v ∈ p.support,
      IsSmallBallVertex G w K_map (ε / 2 * vertexDist G w s t + W) v) :
    t ∈ bfsLayer K_map s ⌈2 / ε⌉₊ ∧
    bfsEst G w K_map s ⌈2 / ε⌉₊ t = (vertexDist G w s t : WithTop ℝ) :=
  lemma_property_H_part_i_sharp hw hreach p hp hε (walkMaxEdgeWeight_le hw.W_nonneg hw.le_W p)
    hsmall

/-- **Lemma 5(ii) (`lem:property-H`, sharpened with `M ≥ walkMaxEdgeWeight w p`) + Exactness**:
If all vertices of a shortest `s`-`t`-path `p` lie in `V_{(ε/2) d(s, t) + M}`, then there exists
`v ∈ V(p) ∩ A_{⌈1/ε⌉}(s) ∩ A_{⌈1/ε⌉}(t)` such that BOTH `d_{⌈1/ε⌉}(s, v) = d(s, v)` and
`d_{⌈1/ε⌉}(t, v) = d(t, v)` (constructed via a strictly monotone `H`-path from `t` to `v`). -/
theorem lemma_property_H_part_ii_sharp {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K_map : V → Finset V}
    (hreach : ∀ u, ∀ v ∈ K_map u, G.Reachable u v)
    {s t : V} (p : G.Walk s t) (hp : walkLength w p = vertexDist G w s t)
    {ε M : ℝ} (hε : 0 < ε) (hM : walkMaxEdgeWeight w p ≤ M)
    (hsmall : ∀ v ∈ p.support,
      IsSmallBallVertex G w K_map (ε / 2 * vertexDist G w s t + M) v) :
    ∃ v ∈ p.support,
      v ∈ bfsLayer K_map s ⌈1 / ε⌉₊ ∧
      v ∈ bfsLayer K_map t ⌈1 / ε⌉₊ ∧
      bfsEst G w K_map s ⌈1 / ε⌉₊ v = (vertexDist G w s v : WithTop ℝ) ∧
      bfsEst G w K_map t ⌈1 / ε⌉₊ v = (vertexDist G w t v : WithTop ℝ) := by
  classical
  by_cases hst : s = t
  · subst hst
    have hs_mem : s ∈ p.support := Walk.start_mem_support p
    have hlayer : s ∈ bfsLayer K_map s ⌈1 / ε⌉₊ := self_mem_bfsLayer K_map s _
    have hest : bfsEst G w K_map s ⌈1 / ε⌉₊ s = (vertexDist G w s s : WithTop ℝ) := by
      refine le_antisymm ?_ ?_
      · exact (bfsEst_le_auxWalk_weight G w K_map (AuxWalk.nil s) (Nat.zero_le _)).trans_eq
          (by rw [AuxWalk.weight_nil, vertexDist_self hw.nonneg])
      · rcases exists_auxWalk_weight_eq_bfsEst G w K_map s s ⌈1 / ε⌉₊ with ⟨hnot, _⟩ |
            ⟨_, _, _, q, hq⟩
        · exact absurd hlayer hnot
        · rw [hq]
          exact WithTop.coe_le_coe.mpr (q.reachable_and_vertexDist_le hw.nonneg hreach).2
    exact ⟨s, hs_mem, hlayer, hlayer, hest, hest⟩
  · set d := vertexDist G w s t
    have hd_pos : 0 < d := vertexDist_pos_of_ne hw.pos ⟨p⟩ hst
    set Δ := ε / 2 * d
    have hΔ_pos : 0 < Δ := by positivity
    set r := Δ + M
    have hhalf : ∀ {a b : V} (q : G.Walk a b),
        walkLength w q = vertexDist G w a b →
        vertexDist G w a b = d →
        walkMaxEdgeWeight w q ≤ M →
        (∀ v ∈ q.support, IsSmallBallVertex G w K_map r v) →
        ∃ (k : ℕ), 1 ≤ k ∧ k ≤ ⌈1 / ε⌉₊ ∧
          (∀ j < k, greedyIdx w q q.length r j < q.length) ∧
          (∀ j < k, vertexDist G w a (q.getVert (greedyIdx w q q.length r j)) < d / 2) ∧
          d / 2 ≤ vertexDist G w a (q.getVert (greedyIdx w q q.length r k)) ∧
          vertexDist G w a (q.getVert (greedyIdx w q q.length r k)) < d / 2 + r := by
      intro a b q hq_short hq_d hq_M hq_small
      have hex_reach : ∃ m, greedyIdx w q q.length r m = q.length := by
        refine ⟨q.length, le_antisymm (greedyIdx_mono_le hw q hq_short le_rfl hΔ_pos.le hq_M _) ?_⟩
        simpa using greedyIdx_ge_min hw q hq_short le_rfl hΔ_pos.le hq_M q.length
      have hex_ge : ∃ m, d / 2 ≤ vertexDist G w a (q.getVert (greedyIdx w q q.length r m)) := by
        obtain ⟨m, hm⟩ := hex_reach
        refine ⟨m, ?_⟩
        rw [hm, Walk.getVert_length, hq_d]
        linarith
      set k := Nat.find hex_ge
      have hk_ge : d / 2 ≤ vertexDist G w a (q.getVert (greedyIdx w q q.length r k)) :=
        Nat.find_spec hex_ge
      have hk_lt_half : ∀ j < k,
          vertexDist G w a (q.getVert (greedyIdx w q q.length r j)) < d / 2 :=
        fun j hj => lt_of_not_ge (Nat.find_min hex_ge hj)
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, greedyIdx, Walk.getVert_zero, vertexDist_self hw.nonneg] at hk_ge
        linarith
      have hk_idx_lt : ∀ j < k, greedyIdx w q q.length r j < q.length := by
        intro j hj
        have hle := greedyIdx_mono_le hw q hq_short le_rfl hΔ_pos.le hq_M j
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hlt := hk_lt_half j hj
        rw [heq, Walk.getVert_length, hq_d] at hlt
        linarith
      have hk_le_ceil : k ≤ ⌈1 / ε⌉₊ := by
        rcases Nat.lt_or_ge k 2 with hlt2 | hge2
        · have hk1 : k = 1 := by omega
          rw [hk1]
          exact Nat.one_le_iff_ne_zero.mpr (by
            intro hz
            have hle := Nat.le_ceil (1 / ε)
            rw [hz, Nat.cast_zero] at hle
            have : 0 < 1 / ε := by positivity
            linarith)
        · have hk1_pos : 0 < k - 1 := by omega
          have hgt := greedyIdx_dist_gt hw q hq_short le_rfl hΔ_pos.le hq_M hk1_pos
            (fun j hj => hk_idx_lt j (by omega))
          have hlt := hk_lt_half (k - 1) (by omega)
          have hmul : ((k - 1 : ℕ) : ℝ) * Δ < d / 2 := lt_trans hgt hlt
          have hdiv : ((k - 1 : ℕ) : ℝ) < 1 / ε := by
            dsimp only [Δ] at hmul
            have h2 : ((k - 1 : ℕ) : ℝ) * ε < 1 := by nlinarith
            exact (lt_div_iff₀ hε).mpr h2
          have hlt_ceil : k - 1 < ⌈1 / ε⌉₊ := by
            exact_mod_cast lt_of_lt_of_le hdiv (Nat.le_ceil (1 / ε))
          omega
      have hk_upper : vertexDist G w a (q.getVert (greedyIdx w q q.length r k)) < d / 2 + r := by
        have hprev_lt_half := hk_lt_half (k - 1) (by omega)
        have hprev_idx_lt := hk_idx_lt (k - 1) (by omega)
        have hspec := greedyStep_spec hw q hq_short le_rfl hΔ_pos.le hq_M hprev_idx_lt
        have hk_eq : k - 1 + 1 = k := by omega
        have hidx_eq : greedyStep w q q.length r (greedyIdx w q q.length r (k - 1)) =
            greedyIdx w q q.length r k := by
          have : greedyIdx w q q.length r (k - 1 + 1) = greedyIdx w q q.length r k := by
            rw [hk_eq]
          exact this
        have hstep_le : vertexDist G w (q.getVert (greedyIdx w q q.length r (k - 1)))
            (q.getVert (greedyIdx w q q.length r k)) ≤ r := by
          rw [← hidx_eq]
          exact hspec.2.2.1
        have hle_idx : greedyIdx w q q.length r (k - 1) ≤ greedyIdx w q q.length r k := by
          rw [← hidx_eq]
          exact hspec.1.le
        have hsub := vertexDist_getVert_eq_sub hw.nonneg q hq_short hle_idx
          (greedyIdx_mono_le hw q hq_short le_rfl hΔ_pos.le hq_M k)
        linarith
      exact ⟨k, hk_pos, hk_le_ceil, hk_idx_lt, hk_lt_half, hk_ge, hk_upper⟩
    obtain ⟨k, _, hk_le, hk_idx_lt, _, hk_ge, hk_upper⟩ := hhalf p hp rfl hM hsmall
    have hp_rev_short : walkLength w p.reverse = vertexDist G w t s := by
      rw [walkLength_reverse, hp, vertexDist_comm]
    have hp_rev_d : vertexDist G w t s = d := vertexDist_comm t s
    have hp_rev_M : walkMaxEdgeWeight w p.reverse ≤ M := by
      rw [walkMaxEdgeWeight_reverse]
      exact hM
    have hp_rev_small : ∀ v ∈ p.reverse.support, IsSmallBallVertex G w K_map r v := by
      intro v hv
      exact hsmall v (by simpa [Walk.support_reverse] using hv)
    obtain ⟨ℓ, hℓ_pos, hℓ_le, hℓ_idx_lt, _, hℓ_ge, _⟩ :=
      hhalf p.reverse hp_rev_short hp_rev_d hp_rev_M hp_rev_small
    set ik := greedyIdx w p p.length r k
    set x := p.getVert ik
    have hx_supp : x ∈ p.support := Walk.getVert_mem_support p ik
    have hx_dist_sum : vertexDist G w s x + vertexDist G w x t = d :=
      (vertexDist_add_vertexDist_eq_of_mem_shortest hw.nonneg p hp hx_supp).1
    have hx_dist_t : vertexDist G w t x = d - vertexDist G w s x := by
      rw [vertexDist_comm t x]; linarith
    obtain ⟨qs, hqs⟩ := greedyIdx_auxWalk hw p hp le_rfl hΔ_pos.le hM
      (fun i _ => hsmall _ (Walk.getVert_mem_support p i)) hk_idx_lt
    have hx_As : x ∈ bfsLayer K_map s ⌈1 / ε⌉₊ :=
      (mem_bfsLayer_iff K_map s x ⌈1 / ε⌉₊).mpr ⟨k, hk_le, ⟨qs⟩⟩
    have hx_est_s : bfsEst G w K_map s ⌈1 / ε⌉₊ x = (vertexDist G w s x : WithTop ℝ) := by
      refine le_antisymm ((bfsEst_le_auxWalk_weight G w K_map qs hk_le).trans_eq (by rw [hqs])) ?_
      rcases exists_auxWalk_weight_eq_bfsEst G w K_map s x ⌈1 / ε⌉₊ with ⟨hnot, _⟩ |
          ⟨_, _, _, q', hq'⟩
      · exact absurd hx_As hnot
      · rw [hq']
        exact WithTop.coe_le_coe.mpr (q'.reachable_and_vertexDist_le hw.nonneg hreach).2
    let iy : ℕ → ℕ := greedyIdx w p.reverse p.reverse.length r
    let y : ℕ → V := fun j => p.reverse.getVert (iy j)
    let J := (Finset.range ℓ).filter fun j => vertexDist G w t (y j) ≤ vertexDist G w t x
    have h0_mem_J : 0 ∈ J := by
      simp only [J, Finset.mem_filter, Finset.mem_range]
      refine ⟨hℓ_pos, ?_⟩
      simp only [y, iy, greedyIdx, Walk.getVert_zero, vertexDist_self hw.nonneg]
      exact vertexDist_nonneg hw.nonneg t x
    have hJ_ne : J.Nonempty := ⟨0, h0_mem_J⟩
    set j := J.max' hJ_ne
    have hj_mem : j ∈ J := Finset.max'_mem J hJ_ne
    have hj_lt_ℓ : j < ℓ := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hj_le_tx : vertexDist G w t (y j) ≤ vertexDist G w t x :=
      (Finset.mem_filter.mp hj_mem).2
    have hgap_le_r : vertexDist G w t x - vertexDist G w t (y j) ≤ r := by
      have hspec := greedyStep_spec hw p.reverse hp_rev_short le_rfl hΔ_pos.le hp_rev_M
        (hℓ_idx_lt j hj_lt_ℓ)
      have hstep_le : vertexDist G w (y j) (y (j + 1)) ≤ r := hspec.2.2.1
      have hsub : vertexDist G w (y j) (y (j + 1)) =
          vertexDist G w t (y (j + 1)) - vertexDist G w t (y j) :=
        vertexDist_getVert_eq_sub hw.nonneg p.reverse hp_rev_short hspec.1.le
          (greedyIdx_mono_le hw p.reverse hp_rev_short le_rfl hΔ_pos.le hp_rev_M (j + 1))
      by_cases hj1 : j + 1 < ℓ
      · have hj1_not : j + 1 ∉ J := by
          intro hmem
          have hle := Finset.le_max' J (j + 1) hmem
          omega
        have hj1_gt : vertexDist G w t x < vertexDist G w t (y (j + 1)) := by
          by_contra hle
          push Not at hle
          exact hj1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, hle⟩)
        linarith
      · have hj1_eq : j + 1 = ℓ := by omega
        have hy_ge : d / 2 ≤ vertexDist G w t (y (j + 1)) := by
          simpa only [y, iy, hj1_eq] using hℓ_ge
        linarith
    have hx_rev_supp : x ∈ p.reverse.support := by
      simpa [Walk.support_reverse] using hx_supp
    obtain ⟨ix, hix_le, hix_eq⟩ := exists_getVert_eq_of_mem_support p.reverse hx_rev_supp
    have hiy_le_ix : iy j ≤ ix := by
      by_contra hlt
      push Not at hlt
      have hgt := vertexDist_getVert_strictMono hw.pos p.reverse hp_rev_short hlt
        (greedyIdx_mono_le hw p.reverse hp_rev_short le_rfl hΔ_pos.le hp_rev_M j)
      rw [hix_eq] at hgt
      linarith
    have hdist_yj_x : vertexDist G w (y j) x = vertexDist G w t x - vertexDist G w t (y j) := by
      have hsub := vertexDist_getVert_eq_sub hw.nonneg p.reverse hp_rev_short hiy_le_ix hix_le
      simpa only [y, hix_eq] using hsub
    obtain ⟨qt_j, hqt_j⟩ := greedyIdx_auxWalk hw p.reverse hp_rev_short le_rfl hΔ_pos.le hp_rev_M
      (fun i _ => hp_rev_small _ (Walk.getVert_mem_support p.reverse i))
      (fun i hi => hℓ_idx_lt i (lt_trans hi hj_lt_ℓ))
    have htx_walk : ∃ (kt : ℕ) (_ : kt ≤ ⌈1 / ε⌉₊) (qt : AuxWalk K_map t x kt),
        qt.weight G w = vertexDist G w t x := by
      by_cases hxy : y j = x
      · refine ⟨j, le_trans hj_lt_ℓ.le hℓ_le, qt_j.copy hxy, ?_⟩
        rw [AuxWalk.weight_copy, hqt_j]
        change vertexDist G w t (y j) = vertexDist G w t x
        rw [hxy]
      · have hreach_yj_x : G.Reachable (y j) x := by
          obtain ⟨_, p₂, _, _, _, _⟩ := exists_walk_split_two w p.reverse hiy_le_ix hix_le
          exact ⟨hix_eq ▸ p₂⟩
        have hx_in_ball : x ∈ metricBall G w (y j) r :=
          mem_metricBall_iff.mpr ⟨hreach_yj_x, by linarith⟩
        have hy_small : IsSmallBallVertex G w K_map r (y j) :=
          hp_rev_small (y j) (Walk.getVert_mem_support p.reverse (iy j))
        have hx_in_K : x ∈ K_map (y j) := hy_small.subset hx_in_ball
        refine ⟨j + 1, le_trans hj_lt_ℓ hℓ_le, qt_j.snoc (AuxAdj.intro hx_in_K (Ne.symm hxy)), ?_⟩
        rw [AuxWalk.weight_snoc, hqt_j, hdist_yj_x]
        ring
    obtain ⟨kt, hkt_le, qt, hqt⟩ := htx_walk
    have hx_At : x ∈ bfsLayer K_map t ⌈1 / ε⌉₊ :=
      (mem_bfsLayer_iff K_map t x ⌈1 / ε⌉₊).mpr ⟨kt, hkt_le, ⟨qt⟩⟩
    have hx_est_t : bfsEst G w K_map t ⌈1 / ε⌉₊ x = (vertexDist G w t x : WithTop ℝ) := by
      refine le_antisymm ((bfsEst_le_auxWalk_weight G w K_map qt hkt_le).trans_eq (by rw [hqt])) ?_
      rcases exists_auxWalk_weight_eq_bfsEst G w K_map t x ⌈1 / ε⌉₊ with ⟨hnot, _⟩ |
          ⟨_, _, _, q', hq'⟩
      · exact absurd hx_At hnot
      · rw [hq']
        exact WithTop.coe_le_coe.mpr (q'.reachable_and_vertexDist_le hw.nonneg hreach).2
    exact ⟨x, hx_supp, hx_As, hx_At, hx_est_s, hx_est_t⟩

/-- **Lemma 5(ii) (`lem:property-H`, global `W` form) + Exactness**. -/
theorem lemma_property_H_part_ii {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K_map : V → Finset V}
    (hreach : ∀ u, ∀ v ∈ K_map u, G.Reachable u v)
    {s t : V} (p : G.Walk s t) (hp : walkLength w p = vertexDist G w s t)
    {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ v ∈ p.support,
      IsSmallBallVertex G w K_map (ε / 2 * vertexDist G w s t + W) v) :
    ∃ v ∈ p.support,
      v ∈ bfsLayer K_map s ⌈1 / ε⌉₊ ∧
      v ∈ bfsLayer K_map t ⌈1 / ε⌉₊ ∧
      bfsEst G w K_map s ⌈1 / ε⌉₊ v = (vertexDist G w s v : WithTop ℝ) ∧
      bfsEst G w K_map t ⌈1 / ε⌉₊ v = (vertexDist G w t v : WithTop ℝ) :=
  lemma_property_H_part_ii_sharp hw hreach p hp hε (walkMaxEdgeWeight_le hw.W_nonneg hw.le_W p)
    hsmall

/-- **Lemma 5(iii) (`lem:property-H`, sharpened with `M ≥ walkMaxEdgeWeight w p`)**:
If a shortest `s`-`t`-path `p` contains at least one vertex outside `V_{(ε/2) d(s, t) + M}`,
then some vertex `z ∈ V(p) \ V_{(ε/2) d(s, t) + M}` lies in `A_{⌈1/ε⌉}(s) ∪ A_{⌈1/ε⌉}(t)`. -/
theorem lemma_property_H_part_iii_sharp {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K_map : V → Finset V}
    {s t : V} (p : G.Walk s t) (hp : walkLength w p = vertexDist G w s t)
    {ε M : ℝ} (hε : 0 < ε) (hM : walkMaxEdgeWeight w p ≤ M)
    (hex_bad : ∃ v ∈ p.support,
      ¬IsSmallBallVertex G w K_map (ε / 2 * vertexDist G w s t + M) v) :
    ∃ z ∈ p.support,
      ¬IsSmallBallVertex G w K_map (ε / 2 * vertexDist G w s t + M) z ∧
      (z ∈ bfsLayer K_map s ⌈1 / ε⌉₊ ∨ z ∈ bfsLayer K_map t ⌈1 / ε⌉₊) := by
  classical
  set d := vertexDist G w s t
  set r := ε / 2 * d + M
  by_cases hst : s = t
  · subst hst
    obtain ⟨v, hv_supp, hv_bad⟩ := hex_bad
    have hvs : v = s := by
      have hsum := (vertexDist_add_vertexDist_eq_of_mem_shortest hw.nonneg p hp hv_supp).1
      rw [vertexDist_self hw.nonneg] at hsum
      have h1 := vertexDist_nonneg hw.nonneg s v
      have h2 := vertexDist_nonneg hw.nonneg v s
      have h0 : vertexDist G w s v = 0 := by linarith
      exact ((vertexDist_eq_zero_iff hw.pos ⟨p.takeUntil v hv_supp⟩).mp h0).symm
    subst hvs
    exact ⟨v, hv_supp, hv_bad, Or.inl (self_mem_bfsLayer K_map v _)⟩
  · have hd_pos : 0 < d := vertexDist_pos_of_ne hw.pos ⟨p⟩ hst
    have hΔ_pos : 0 < ε / 2 * d := by positivity
    let Bad := (Finset.Icc 0 p.length).filter fun i => ¬IsSmallBallVertex G w K_map r (p.getVert i)
    have hBad_ne : Bad.Nonempty := by
      obtain ⟨v, hv_supp, hv_bad⟩ := hex_bad
      obtain ⟨i, hi_le, hv_eq⟩ := exists_getVert_eq_of_mem_support p hv_supp
      exact ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi_le⟩, hv_eq.symm ▸ hv_bad⟩⟩
    obtain ⟨iz, hiz_mem, hiz_min⟩ := Finset.exists_min_image Bad
      (fun i => min (vertexDist G w s (p.getVert i)) (vertexDist G w (p.getVert i) t)) hBad_ne
    have hiz_le : iz ≤ p.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiz_mem).1).2
    have hiz_bad : ¬IsSmallBallVertex G w K_map r (p.getVert iz) :=
      (Finset.mem_filter.mp hiz_mem).2
    have hsum_iz : vertexDist G w s (p.getVert iz) + vertexDist G w (p.getVert iz) t = d :=
      (vertexDist_add_vertexDist_eq_of_mem_shortest hw.nonneg p hp
        (Walk.getVert_mem_support p iz)).1
    rcases le_total (vertexDist G w s (p.getVert iz)) (vertexDist G w (p.getVert iz) t) with
      hleft | hright
    · have hB : vertexDist G w s (p.getVert iz) ≤ d / 2 := by linarith
      have hsmall_pre : ∀ i < iz, IsSmallBallVertex G w K_map r (p.getVert i) := by
        intro i hi
        by_contra hbad_i
        have hi_mem : i ∈ Bad := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans hi.le hiz_le⟩, hbad_i⟩
        have hlt_s : vertexDist G w s (p.getVert i) < vertexDist G w s (p.getVert iz) :=
          vertexDist_getVert_strictMono hw.pos p hp hi hiz_le
        have hle_min := hiz_min i hi_mem
        rw [min_eq_left hleft] at hle_min
        have : min (vertexDist G w s (p.getVert i)) (vertexDist G w (p.getVert i) t) ≤
            vertexDist G w s (p.getVert i) := min_le_left _ _
        linarith
      obtain ⟨k, hk, q, _⟩ := greedyJump_reach_target hw p hp hiz_le hΔ_pos hM hB hsmall_pre
      have hdiv : (d / 2) / (ε / 2 * d) = 1 / ε := by
        field_simp [hd_pos.ne', hε.ne']
      rw [hdiv] at hk
      exact ⟨p.getVert iz, Walk.getVert_mem_support p iz, hiz_bad,
        Or.inl ((mem_bfsLayer_iff K_map s _ ⌈1 / ε⌉₊).mpr ⟨k, hk, ⟨q⟩⟩)⟩
    · have hB : vertexDist G w t (p.getVert iz) ≤ d / 2 := by
        rw [vertexDist_comm]; linarith
      have hp_rev_short : walkLength w p.reverse = vertexDist G w t s := by
        rw [walkLength_reverse, hp, vertexDist_comm]
      have hp_rev_M : walkMaxEdgeWeight w p.reverse ≤ M := by
        rw [walkMaxEdgeWeight_reverse]
        exact hM
      have hz_rev_supp : p.getVert iz ∈ p.reverse.support := by
        simp [Walk.support_reverse]
      obtain ⟨riz, hriz_le, hriz_eq⟩ := exists_getVert_eq_of_mem_support p.reverse hz_rev_supp
      have hsmall_pre : ∀ i < riz, IsSmallBallVertex G w K_map r (p.reverse.getVert i) := by
        intro i hi
        by_contra hbad_i
        have hlt_t : vertexDist G w t (p.reverse.getVert i) < vertexDist G w t (p.getVert iz) := by
          rw [← hriz_eq]
          exact vertexDist_getVert_strictMono hw.pos p.reverse hp_rev_short hi hriz_le
        have hsupp_i : p.reverse.getVert i ∈ p.support := by
          have h := Walk.getVert_mem_support p.reverse i
          simpa [Walk.support_reverse] using h
        obtain ⟨idx_i, hidx_le, hidx_eq⟩ := exists_getVert_eq_of_mem_support p hsupp_i
        have hidx_mem : idx_i ∈ Bad := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hidx_le⟩, hidx_eq.symm ▸ hbad_i⟩
        have hle_min := hiz_min idx_i hidx_mem
        rw [min_eq_right hright, hidx_eq, vertexDist_comm (p.getVert iz) t,
          vertexDist_comm (p.reverse.getVert i) t] at hle_min
        have h1 : min (vertexDist G w s (p.reverse.getVert i))
            (vertexDist G w t (p.reverse.getVert i)) ≤
            vertexDist G w t (p.reverse.getVert i) := min_le_right _ _
        linarith
      have hB' : vertexDist G w t (p.reverse.getVert riz) ≤ d / 2 := by rwa [hriz_eq]
      obtain ⟨k, hk, q, _⟩ :=
        greedyJump_reach_target hw p.reverse hp_rev_short hriz_le hΔ_pos hp_rev_M hB' hsmall_pre
      have hdiv : (d / 2) / (ε / 2 * d) = 1 / ε := by
        field_simp [hd_pos.ne', hε.ne']
      rw [hdiv] at hk
      exact ⟨p.getVert iz, Walk.getVert_mem_support p iz, hiz_bad,
        Or.inr ((mem_bfsLayer_iff K_map t _ ⌈1 / ε⌉₊).mpr ⟨k, hk, ⟨q.copy hriz_eq⟩⟩)⟩

/-- **Lemma 5(iii) (`lem:property-H`, global `W` form)**. -/
theorem lemma_property_H_part_iii {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K_map : V → Finset V}
    {s t : V} (p : G.Walk s t) (hp : walkLength w p = vertexDist G w s t)
    {ε : ℝ} (hε : 0 < ε)
    (hex_bad : ∃ v ∈ p.support,
      ¬IsSmallBallVertex G w K_map (ε / 2 * vertexDist G w s t + W) v) :
    ∃ z ∈ p.support,
      ¬IsSmallBallVertex G w K_map (ε / 2 * vertexDist G w s t + W) z ∧
      (z ∈ bfsLayer K_map s ⌈1 / ε⌉₊ ∨ z ∈ bfsLayer K_map t ⌈1 / ε⌉₊) :=
  lemma_property_H_part_iii_sharp hw p hp hε (walkMaxEdgeWeight_le hw.W_nonneg hw.le_W p) hex_bad

/-- **Section 5 Endpoint-Prefix Lemma**: If a shortest `s`-`t`-path `p` contains at least one
vertex outside `V_{(δ/2) d(s, t) + W}`, then the vertex `v_s ∈ V(p) \ V_r` closest to `s` and
the vertex `v_t ∈ V(p) \ V_r` closest to `t` satisfy:
1. `v_s ∈ A_{⌈2/δ⌉}(s)` with exact bounded-hop distance `d_{⌈2/δ⌉}(s, v_s) = d(s, v_s)`;
2. `v_t ∈ A_{⌈2/δ⌉}(t)` with exact bounded-hop distance `d_{⌈2/δ⌉}(t, v_t) = d(t, v_t)`;
3. `v_s` precedes or equals `v_t` along `p`, so `d(s, v_s) + d(v_s, v_t) + d(v_t, t) = d(s, t)`. -/
theorem exists_closest_not_small_endpoints {G : SimpleGraph V} {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {K_map : V → Finset V}
    (hreach : ∀ u, ∀ v ∈ K_map u, G.Reachable u v)
    {s t : V} (p : G.Walk s t) (hp : walkLength w p = vertexDist G w s t)
    {δ : ℝ} (hδ : 0 < δ)
    (hex_bad : ∃ v ∈ p.support,
      ¬IsSmallBallVertex G w K_map (δ / 2 * vertexDist G w s t + W) v) :
    ∃ (v_s v_t : V),
      v_s ∈ p.support ∧ v_t ∈ p.support ∧
      ¬IsSmallBallVertex G w K_map (δ / 2 * vertexDist G w s t + W) v_s ∧
      ¬IsSmallBallVertex G w K_map (δ / 2 * vertexDist G w s t + W) v_t ∧
      v_s ∈ bfsLayer K_map s ⌈2 / δ⌉₊ ∧
      v_t ∈ bfsLayer K_map t ⌈2 / δ⌉₊ ∧
      bfsEst G w K_map s ⌈2 / δ⌉₊ v_s = (vertexDist G w s v_s : WithTop ℝ) ∧
      bfsEst G w K_map t ⌈2 / δ⌉₊ v_t = (vertexDist G w t v_t : WithTop ℝ) ∧
      vertexDist G w s v_s + vertexDist G w v_s v_t + vertexDist G w v_t t =
        vertexDist G w s t := by
  classical
  set d := vertexDist G w s t
  set r := δ / 2 * d + W
  have hM : walkMaxEdgeWeight w p ≤ W := walkMaxEdgeWeight_le hw.W_nonneg hw.le_W p
  let Bad := (Finset.Icc 0 p.length).filter fun i => ¬IsSmallBallVertex G w K_map r (p.getVert i)
  have hBad_ne : Bad.Nonempty := by
    obtain ⟨v, hv_supp, hv_bad⟩ := hex_bad
    obtain ⟨i, hi_le, hv_eq⟩ := exists_getVert_eq_of_mem_support p hv_supp
    exact ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi_le⟩, hv_eq.symm ▸ hv_bad⟩⟩
  set i_s := Bad.min' hBad_ne
  set i_t := Bad.max' hBad_ne
  have his_mem : i_s ∈ Bad := Finset.min'_mem Bad hBad_ne
  have hit_mem : i_t ∈ Bad := Finset.max'_mem Bad hBad_ne
  have his_le : i_s ≤ p.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp his_mem).1).2
  have hit_le : i_t ≤ p.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp hit_mem).1).2
  have his_le_it : i_s ≤ i_t := Finset.min'_le Bad i_t hit_mem
  have his_bad : ¬IsSmallBallVertex G w K_map r (p.getVert i_s) := (Finset.mem_filter.mp his_mem).2
  have hit_bad : ¬IsSmallBallVertex G w K_map r (p.getVert i_t) := (Finset.mem_filter.mp hit_mem).2
  set v_s := p.getVert i_s
  set v_t := p.getVert i_t
  have hdist_sum : vertexDist G w s v_s + vertexDist G w v_s v_t + vertexDist G w v_t t = d := by
    have h1 := vertexDist_getVert_eq_sub hw.nonneg p hp his_le_it hit_le
    have h2 := (vertexDist_add_vertexDist_eq_of_mem_shortest hw.nonneg p hp
      (Walk.getVert_mem_support p i_t)).1
    linarith
  have hreach_first : ∀ {a b : V} (q : G.Walk a b),
      walkLength w q = vertexDist G w a b →
      vertexDist G w a b = d →
      walkMaxEdgeWeight w q ≤ W →
      ∀ {idx : ℕ}, idx ≤ q.length →
      (∀ i < idx, IsSmallBallVertex G w K_map r (q.getVert i)) →
      q.getVert idx ∈ bfsLayer K_map a ⌈2 / δ⌉₊ ∧
      bfsEst G w K_map a ⌈2 / δ⌉₊ (q.getVert idx) =
        (vertexDist G w a (q.getVert idx) : WithTop ℝ) := by
    intro a b q hq_short hq_d hq_M idx hidx_le hpre
    by_cases hab : a = b
    · subst hab
      have hidx0 : q.getVert idx = a := by
        have hsum := (vertexDist_add_vertexDist_eq_of_mem_shortest hw.nonneg q hq_short
          (Walk.getVert_mem_support q idx)).1
        rw [vertexDist_self hw.nonneg] at hsum
        have h1 := vertexDist_nonneg hw.nonneg a (q.getVert idx)
        have h2 := vertexDist_nonneg hw.nonneg (q.getVert idx) a
        have h0 : vertexDist G w a (q.getVert idx) = 0 := by linarith
        exact ((vertexDist_eq_zero_iff hw.pos ⟨q.takeUntil _ (Walk.getVert_mem_support q idx)⟩).mp
          h0).symm
      rw [hidx0]
      have hmem := self_mem_bfsLayer K_map a ⌈2 / δ⌉₊
      refine ⟨hmem, le_antisymm ?_ ?_⟩
      · exact (bfsEst_le_auxWalk_weight G w K_map (AuxWalk.nil a) (Nat.zero_le _)).trans_eq
          (by rw [AuxWalk.weight_nil, vertexDist_self hw.nonneg])
      · rcases exists_auxWalk_weight_eq_bfsEst G w K_map a a ⌈2 / δ⌉₊ with ⟨hnot, _⟩ |
            ⟨_, _, _, q', hq'⟩
        · exact absurd hmem hnot
        · rw [hq']
          exact WithTop.coe_le_coe.mpr (q'.reachable_and_vertexDist_le hw.nonneg hreach).2
    · have hd_pos : 0 < d := by
        rw [← hq_d]
        exact vertexDist_pos_of_ne hw.pos ⟨q⟩ hab
      have hΔ_pos : 0 < δ / 2 * d := by positivity
      have hB : vertexDist G w a (q.getVert idx) ≤ d := by
        have hsum := (vertexDist_add_vertexDist_eq_of_mem_shortest hw.nonneg q hq_short
          (Walk.getVert_mem_support q idx)).1
        have hnn := vertexDist_nonneg hw.nonneg (q.getVert idx) b
        linarith
      obtain ⟨k, hk, qq, hqq⟩ := greedyJump_reach_target hw q hq_short hidx_le hΔ_pos hq_M hB hpre
      have hdiv : d / (δ / 2 * d) = 2 / δ := by field_simp [hd_pos.ne', hδ.ne']
      rw [hdiv] at hk
      have hmem : q.getVert idx ∈ bfsLayer K_map a ⌈2 / δ⌉₊ :=
        (mem_bfsLayer_iff K_map a _ ⌈2 / δ⌉₊).mpr ⟨k, hk, ⟨qq⟩⟩
      refine ⟨hmem, le_antisymm ((bfsEst_le_auxWalk_weight G w K_map qq hk).trans_eq
        (by rw [hqq])) ?_⟩
      rcases exists_auxWalk_weight_eq_bfsEst G w K_map a (q.getVert idx) ⌈2 / δ⌉₊ with
        ⟨hnot, _⟩ | ⟨_, _, _, q', hq'⟩
      · exact absurd hmem hnot
      · rw [hq']
        exact WithTop.coe_le_coe.mpr (q'.reachable_and_vertexDist_le hw.nonneg hreach).2
  have hpre_s : ∀ i < i_s, IsSmallBallVertex G w K_map r (p.getVert i) := by
    intro i hi
    by_contra hbad
    have hi_mem : i ∈ Bad := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans hi.le his_le⟩, hbad⟩
    have hle := Finset.min'_le Bad i hi_mem
    omega
  have hs_res := hreach_first p hp rfl hM his_le hpre_s
  have hp_rev_short : walkLength w p.reverse = vertexDist G w t s := by
    rw [walkLength_reverse, hp, vertexDist_comm]
  have hp_rev_M : walkMaxEdgeWeight w p.reverse ≤ W := by
    rw [walkMaxEdgeWeight_reverse]
    exact hM
  have hvt_rev_supp : v_t ∈ p.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    exact Walk.getVert_mem_support p i_t
  obtain ⟨rit, hrit_le, hrit_eq⟩ := exists_getVert_eq_of_mem_support p.reverse hvt_rev_supp
  have hpre_t : ∀ i < rit, IsSmallBallVertex G w K_map r (p.reverse.getVert i) := by
    intro i hi
    by_contra hbad
    have hlt_t : vertexDist G w t (p.reverse.getVert i) < vertexDist G w t v_t := by
      rw [← hrit_eq]
      exact vertexDist_getVert_strictMono hw.pos p.reverse hp_rev_short hi hrit_le
    have hsupp_i : p.reverse.getVert i ∈ p.support := by
      have h := Walk.getVert_mem_support p.reverse i
      simpa [Walk.support_reverse] using h
    obtain ⟨idx_i, hidx_le, hidx_eq⟩ := exists_getVert_eq_of_mem_support p hsupp_i
    have hidx_mem : idx_i ∈ Bad := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hidx_le⟩, hidx_eq.symm ▸ hbad⟩
    have hidx_le_it : idx_i ≤ i_t := Finset.le_max' Bad idx_i hidx_mem
    have hsum_i := (vertexDist_add_vertexDist_eq_of_mem_shortest hw.nonneg p hp
      (Walk.getVert_mem_support p idx_i)).1
    have hsum_t := (vertexDist_add_vertexDist_eq_of_mem_shortest hw.nonneg p hp
      (Walk.getVert_mem_support p i_t)).1
    rcases eq_or_lt_of_le hidx_le_it with rfl | hlt_idx
    · rw [← hidx_eq] at hlt_t
      exact lt_irrefl _ hlt_t
    · have hlt_s := vertexDist_getVert_strictMono hw.pos p hp hlt_idx hit_le
      rw [hidx_eq] at hlt_s hsum_i
      rw [vertexDist_comm (p.reverse.getVert i) t] at hsum_i
      rw [vertexDist_comm (p.getVert i_t) t] at hsum_t
      linarith
  have ht_res := hreach_first p.reverse hp_rev_short (vertexDist_comm t s) hp_rev_M hrit_le hpre_t
  rw [hrit_eq] at ht_res
  exact ⟨v_s, v_t, Walk.getVert_mem_support p i_s, Walk.getVert_mem_support p i_t,
    his_bad, hit_bad, hs_res.1, ht_res.1, hs_res.2, ht_res.2, hdist_sum⟩

end LemmaPropertyH

end Papers.arxiv_2307_11677
