module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hahn, Michalis Xefteris, "The
   Covering Canadian Traveller Problem Revisited", arXiv:2304.14319,
   https://arxiv.org/abs/2304.14319. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14319.CNN
import Mathlib.Tactic.Linarith

/-!
# Example 1 (`example:CAE`), the `k ≥ n - 1` Remark, and Joint Non-Vacuity Witnesses

This module formalizes the concrete worked example and remark from Section 4 of Niklas Hahn and
Michalis Xefteris, *The Covering Canadian Traveller Problem Revisited* (`arXiv:2304.14319`), along
with non-degenerate joint witnesses for the main theorems:

* `example1Instance`: the 16-vertex (`v_1, ..., v_16`, 0-indexed `0, ..., 15`) CCTP instance from
  Example 1 (`example:CAE`) with starting vertex `s = v_1 = 0`.
* `example1_shortCut_support` and `example1_shortCut_unvisited`: verifies that on the cyclic tour
  `v_1 → v_2 → ... → v_16 → v_1`, Algorithm 2 (`ShortCut`) traverses
  `v_1 → v_2 → v_4 → v_5 → v_9 → v_10 → v_11 → v_14 → v_16` and retraces backwards to `v_1`,
  leaving `U_s = {v_1, v_3, v_6, v_7, v_8, v_12, v_13, v_15}`.
* `example1_compressed_shortcut_edge`: verifies that `{v_1, v_3}` is blocked yet connected via
  `P_{1,3}` (`v_1 → v_4 → v_3`) in `knownGraph`, yielding an edge in the compressed graph `G'`.
* `remark_k_ge_n_sub_one`: non-degenerate `n = 8`, `k = 18 ≥ n - 1` witness illustrating the Remark
  after Algorithm 3.
-/

public section

namespace Papers.arxiv_2304_14319

open SimpleGraph

/-! ### Example 1 (`example:CAE`): 16-vertex `CompressAndExplore` trace -/

/-- The blocked-edge predicate on `Fin 16` for Example 1 (`0`-indexed: `v_i` is `i - 1`),
containing the 10 red dashed edges from Figure 1 (`{1,2}`, `{4,5}`, `{4,6}`, `{4,7}`, `{10,11}`,
`{10,12}`, `{13,14}`, `{15,0}`, `{8,15}`, `{1,13}`) plus `{0,2}` (`{v_1, v_3}`). -/
def example1BlockedRel (x y : Fin 16) : Bool :=
  let a := min x.1 y.1
  let b := max x.1 y.1
  (a == 1 && b == 2) ||
  (a == 4 && b == 5) || (a == 4 && b == 6) || (a == 4 && b == 7) ||
  (a == 10 && b == 11) || (a == 10 && b == 12) ||
  (a == 13 && b == 14) ||
  (a == 0 && b == 15) ||
  (a == 8 && b == 15) || (a == 1 && b == 13) ||
  (a == 0 && b == 2)

/-- Blocked graph of Example 1 (`example:CAE`). -/
def example1Blocked : SimpleGraph (Fin 16) where
  Adj x y := example1BlockedRel x y = true
  symm := ⟨fun x y h ↦ by
    unfold example1BlockedRel at h ⊢
    rwa [min_comm, max_comm]⟩
  loopless := ⟨fun x h ↦ by
    unfold example1BlockedRel at h
    rw [min_self, max_self] at h
    have hx : x.1 < 16 := x.2
    revert h; revert hx; cases x with | mk k _ => simp; omega⟩

/-- Uniform unit complete metric on `Fin 16` for Example 1. -/
def example1Metric : CompleteMetricGraph (Fin 16) where
  cost x y := if x = y then 0 else 1
  cost_nonneg x y := by split_ifs <;> norm_num
  cost_self x := by simp
  cost_symm x y := by
    by_cases h : x = y
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  cost_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz; rw [ite_eq_left rfl]; split_ifs <;> norm_num
    · by_cases hxy : x = y
      · subst hxy; rw [ite_eq_left rfl, zero_add]
      · by_cases hyz : y = z
        · subst hyz; rw [ite_eq_left rfl, add_zero]
        · rw [ite_eq_right hxz, ite_eq_right hxy, ite_eq_right hyz]; norm_num

private theorem example1_not_blocked_three (x : Fin 16) : ¬ example1Blocked.Adj x 3 := by
  change example1BlockedRel x 3 ≠ true
  revert x
  decide

private theorem example1_unblocked_connected : example1Blockedᶜ.Connected := by
  have hreach : ∀ x : Fin 16, example1Blockedᶜ.Reachable x 3 := by
    intro x
    by_cases hx : x = 3
    · subst hx; exact Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨hx, example1_not_blocked_three x⟩
  exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩

/-- The 16-vertex CCTP instance of Example 1 (`example:CAE`), starting at `s = v_1 = 0`. -/
def example1Instance : CCTPInstance (Fin 16) where
  metric := example1Metric
  blocked := example1Blocked
  start := 0
  unblocked_connected := example1_unblocked_connected

private theorem example1_adj_iff (x y : Fin 16) :
    example1Instance.unblockedGraph.Adj x y ↔ (x ≠ y ∧ example1BlockedRel x y = false) := by
  change (x ≠ y ∧ ¬ (example1BlockedRel x y = true)) ↔ (x ≠ y ∧ example1BlockedRel x y = false)
  simp

private theorem ex1_adj (x y : Fin 16) (h : x ≠ y ∧ example1BlockedRel x y = false) :
    example1Instance.unblockedGraph.Adj x y :=
  (example1_adj_iff x y).mpr h

private theorem ex1_not_adj (x y : Fin 16) (h : example1BlockedRel x y = true) :
    ¬ example1Instance.unblockedGraph.Adj x y := by
  rw [example1_adj_iff]; intro h2; rw [h] at h2; exact Bool.false_ne_true h2.2.symm

private theorem ex1_adj_01 :
    example1Instance.unblockedGraph.Adj example1Instance.start 1 := ex1_adj 0 1 (by decide)
private theorem ex1_adj_13 : example1Instance.unblockedGraph.Adj 1 3 := ex1_adj 1 3 (by decide)
private theorem ex1_adj_34 : example1Instance.unblockedGraph.Adj 3 4 := ex1_adj 3 4 (by decide)
private theorem ex1_adj_48 : example1Instance.unblockedGraph.Adj 4 8 := ex1_adj 4 8 (by decide)
private theorem ex1_adj_89 : example1Instance.unblockedGraph.Adj 8 9 := ex1_adj 8 9 (by decide)
private theorem ex1_adj_9a : example1Instance.unblockedGraph.Adj 9 10 := ex1_adj 9 10 (by decide)
private theorem ex1_adj_ad : example1Instance.unblockedGraph.Adj 10 13 := ex1_adj 10 13 (by decide)
private theorem ex1_adj_df : example1Instance.unblockedGraph.Adj 13 15 := ex1_adj 13 15 (by decide)

private def ex1FwdWalk : example1Instance.unblockedGraph.Walk example1Instance.start 15 :=
  ((((((((Walk.nil.concat ex1_adj_01).concat ex1_adj_13).concat ex1_adj_34).concat
    ex1_adj_48).concat ex1_adj_89).concat ex1_adj_9a).concat ex1_adj_ad).concat ex1_adj_df)

/-- Exact forward scan of `ShortCut` on Example 1's cyclic tour `0, 1, ..., 15`. -/
private theorem example1_shortCutScan_eq :
    shortCutScan example1Instance example1Instance.start Walk.nil (List.finRange 16).tail =
      (⟨15, ex1FwdWalk⟩,
        [(1, 2), (4, 5), (4, 6), (4, 7), (10, 11), (10, 12), (13, 14)]) := by
  have htail : (List.finRange 16).tail =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  rw [htail]
  rw [shortCutScan_cons_of_adj _ _ _ _ _ ex1_adj_01]
  rw [shortCutScan_cons_of_not_adj _ _ _ _ _ (ex1_not_adj 1 2 (by decide))]
  rw [shortCutScan_cons_of_adj _ _ _ _ _ ex1_adj_13]
  rw [shortCutScan_cons_of_adj _ _ _ _ _ ex1_adj_34]
  rw [shortCutScan_cons_of_not_adj _ _ _ _ _ (ex1_not_adj 4 5 (by decide))]
  rw [shortCutScan_cons_of_not_adj _ _ _ _ _ (ex1_not_adj 4 6 (by decide))]
  rw [shortCutScan_cons_of_not_adj _ _ _ _ _ (ex1_not_adj 4 7 (by decide))]
  rw [shortCutScan_cons_of_adj _ _ _ _ _ ex1_adj_48]
  rw [shortCutScan_cons_of_adj _ _ _ _ _ ex1_adj_89]
  rw [shortCutScan_cons_of_adj _ _ _ _ _ ex1_adj_9a]
  rw [shortCutScan_cons_of_not_adj _ _ _ _ _ (ex1_not_adj 10 11 (by decide))]
  rw [shortCutScan_cons_of_not_adj _ _ _ _ _ (ex1_not_adj 10 12 (by decide))]
  rw [shortCutScan_cons_of_adj _ _ _ _ _ ex1_adj_ad]
  rw [shortCutScan_cons_of_not_adj _ _ _ _ _ (ex1_not_adj 13 14 (by decide))]
  rw [shortCutScan_cons_of_adj _ _ _ _ _ ex1_adj_df]
  rw [shortCutScan_nil]
  rfl

/-- **Example 1 (`example:CAE`, `ShortCut` trajectory)**: on the cyclic TSP tour
`v_1 → v_2 → ... → v_16 → v_1`, Algorithm 2 follows
`v_1 → v_2 → v_4 → v_5 → v_9 → v_10 → v_11 → v_14 → v_16` and returns to `v_1` by retracing
backwards (since `{v_16, v_1}` is blocked). -/
theorem example1_shortCut_support :
    (shortCutWalk example1Instance (List.finRange 16).tail).support =
      [0, 1, 3, 4, 8, 9, 10, 13, 15, 13, 10, 9, 8, 4, 3, 1, 0] := by
  have hscan := example1_shortCutScan_eq
  have hnot_ret : ¬ example1Instance.unblockedGraph.Adj
      (shortCutScan example1Instance example1Instance.start Walk.nil
        (List.finRange 16).tail).1.1 example1Instance.start := by
    rw [hscan]
    exact ex1_not_adj 15 0 (by decide)
  rw [shortCutWalk_of_not_adj example1Instance _ hnot_ret]
  have h1 : (shortCutScan example1Instance example1Instance.start Walk.nil
      (List.finRange 16).tail).1 = ⟨15, ex1FwdWalk⟩ := congrArg Prod.fst hscan
  have hcongr : ∀ {s₁ s₂ : Σ x : Fin 16,
      example1Instance.unblockedGraph.Walk example1Instance.start x},
      s₁ = s₂ → (s₁.2.append s₁.2.reverse).support = (s₂.2.append s₂.2.reverse).support := by
    rintro s _ rfl; rfl
  have hsupp : ex1FwdWalk.support = [0, 1, 3, 4, 8, 9, 10, 13, 15] := by
    change ((((((((Walk.nil.concat ex1_adj_01).concat ex1_adj_13).concat ex1_adj_34).concat
      ex1_adj_48).concat ex1_adj_89).concat ex1_adj_9a).concat ex1_adj_ad).concat
      ex1_adj_df).support = _
    repeat rw [Walk.support_concat]
    rfl
  rw [hcongr h1, support_append_eq_dropLast_append, Walk.support_reverse, hsupp]
  rfl

/-- **Example 1 (`example:CAE`, unvisited set `U_s`)**: after `ShortCut`, the vertex set of the
compressed graph `G'` is `U_s = {v_1, v_3, v_6, v_7, v_8, v_12, v_13, v_15}` (`0`-indexed
`{0, 2, 5, 6, 7, 11, 12, 14}`). -/
theorem example1_shortCut_unvisited :
    shortCutUnvisited example1Instance (List.finRange 16).tail =
      {0, 2, 5, 6, 7, 11, 12, 14} := by
  rw [shortCutUnvisited_eq_insert, example1_shortCutScan_eq]
  change insert (0 : Fin 16)
    (([(1, 2), (4, 5), (4, 6), (4, 7), (10, 11), (10, 12), (13, 14)] :
      List (Fin 16 × Fin 16)).map Prod.snd).toFinset = _
  decide

/-- **Example 1 (`example:CAE`, compressed shortest-path edge `P_{1,3}`)**: even though `{v_1, v_3}`
(`{0, 2}`) is blocked, `v_4` (`3`) lies outside `U_s`, so the path `v_1 → v_4 → v_3` lies in
`knownGraph` and induces the shortcut edge between `v_1` and `v_3` in `compressedGraph`. -/
theorem example1_compressed_shortcut_edge :
    let U := shortCutUnvisited example1Instance (List.finRange 16).tail
    example1Instance.blocked.Adj 0 2 ∧
    (3 : Fin 16) ∉ U ∧
    (knownGraph example1Instance U).Reachable 0 2 := by
  dsimp only
  rw [example1_shortCut_unvisited]
  refine ⟨by change example1BlockedRel 0 2 = true; decide, by decide, ?_⟩
  have h03 : (knownGraph example1Instance {0, 2, 5, 6, 7, 11, 12, 14}).Adj 0 3 :=
    ⟨ex1_adj 0 3 (by decide), by decide⟩
  have h32 : (knownGraph example1Instance {0, 2, 5, 6, 7, 11, 12, 14}).Adj 3 2 :=
    ⟨ex1_adj 3 2 (by decide), by decide⟩
  exact h03.reachable.trans h32.reachable

/-! ### Remark (`k ≥ n - 1`) and Joint Non-Vacuity Witnesses -/

/-- **Remark after Algorithm 3 (`k ≥ n - 1`)**: `G_2^+` has `n = 8` vertices and `k = 18 ≥ n - 1`
blocked edges, yet `unblockedGraph` remains connected and both Theorem 1 and Corollary 1 apply. -/
theorem remark_k_ge_n_sub_one :
    let I := hurkensPlusInstance 2 (by omega)
    8 - 1 ≤ I.blocked.edgeSet.ncard ∧
    I.blocked.edgeSet.ncard = 18 ∧
    0 < I.opt ∧
    cnnAlg.cost I ≤ (Real.log (18 + 1 : ℕ) + 7 / 2) * I.opt := by
  dsimp only
  have hblk := hurkensPlusInstance_blocked_ncard 2 (by omega)
  norm_num at hblk
  have hopt := hurkensPlusInstance_opt 2 (by omega)
  have hcomp := (cnn_isCompetitive 18).2 (hurkensPlusInstance 2 (by omega)) (by rw [hblk])
  refine ⟨by omega, hblk, by norm_num at hopt; linarith, hcomp⟩

/-- **Joint non-vacuity witness** on `G_2^+` (`n = 8` vertices, `k = 18` blocked edges) certifying
that all main theorem hypotheses (Theorem 1, Corollary 1, Lemma 1, Theorem 2) are jointly
satisfied by non-degenerate objects with strictly positive costs. -/
theorem joint_nonvacuity_witness :
    ∃ (I : CCTPInstance (Fin 8)) (ord : List (HurkensVert 2))
      (W : (hurkensGraph 2).Walk (hurkensLeft 2) (hurkensLeft 2)),
      I.blocked.edgeSet.ncard = 18 ∧
      0 < I.opt ∧
      I.opt = 11 ∧
      cnnTightAlg.cost I = 12 ∧
      IsNearestNeighborOrder (hurkensInstance 2) ord ∧
      IsNearestNeighborWalk (hurkensInstance 2) W ∧
      walkLength (hurkensInstance 2).weight W = 10 := by
  obtain ⟨ord, W, hord, -, -, hW, hWlen⟩ := hurkens_nn_tour 2 (by omega)
  obtain ⟨hblk, hopt_pos, hcost, hopt2, -, -, -⟩ := cnn_tightness_lower_bound 2 (by omega)
  refine ⟨hurkensPlusInstance 2 (by omega), ord, W, hblk, hopt_pos, ?_, ?_, hord, hW, ?_⟩
  · norm_num at hopt2; exact hopt2
  · norm_num at hcost; exact hcost
  · norm_num at hWlen; exact hWlen

end Papers.arxiv_2304_14319
