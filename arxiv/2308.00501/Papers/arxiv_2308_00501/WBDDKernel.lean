module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import Papers.arxiv_2308_00501.WBDDKernelStep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_00501.FeedbackEdgeStruct
import Papers.arxiv_2308_00501.WBDDKernelStepPoly

/-!
# Section 6: Linear Kernel for Weighted Bounded-Degree Deletion (Proposition 21)

Exhaustively iterates `wbddReduceStep` (Rules 2–6) and combines the resulting reduced instance with
the degree-2 chain bound (`card_le_of_no_long_deg2_path`) and vertex relabeling (`relabelGraph`) to
prove **Proposition 21 (`prop:wbdd_kernel`, `main.tex:966–980`)**: for constant `r`, **Weighted
Bounded-Degree Deletion** (\textsc{WBDD}) parameterized by the feedback edge number $\mathrm{fen}$
admits a linear-vertex/linear-edge kernel (`|V'| ≤ 30 · fen + 1`, `|E'| ≤ 30 · fen`) and hence a
polynomial kernel (`Cslib.Complexity.HasPolyKernel`).

## Main definitions

* `Papers.«arxiv-2308.00501».wbddReduceExhaustive`: exhaustive application of Rules 2–6.
* `Papers.«arxiv-2308.00501».wbddKernel`: polynomial-time kernelization for `WBDDFixed r`.

## Main results

* `Papers.«arxiv-2308.00501».wbddReduceExhaustive_inv`,
  `Papers.«arxiv-2308.00501».wbddReduceExhaustive_reduced`,
  `Papers.«arxiv-2308.00501».wbddReduceExhaustive_card_le`,
  `Papers.«arxiv-2308.00501».computableInPolyTime_wbddReduceExhaustive`.
* `Papers.«arxiv-2308.00501».prop_wbdd_kernel`: **Proposition 21 (`prop:wbdd_kernel`)** with
  explicit `O(fen)` vertex and edge bounds.
* `Papers.«arxiv-2308.00501».prop_wbdd_kernel_hasPolyKernel`: `HasPolyKernel` corollary for
  `WBDDFixed r` parameterized by `graphFEN`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Exhaustive iteration of Rules 2–6 -/

/-- Exhaustive application of Rules 2–6 to a \textsc{WBDD} instance `x`, running
`|V(x)| + 2` iterations of `wbddReduceStep` from `wbddInit x`. -/
def wbddReduceExhaustive (x : WBDDInstance) : WBDDState :=
  wbddReduceStep^[x.graph.distinctVertices.length + 2] (wbddInit x)

/-- Unfolding characterization of `wbddReduceExhaustive`. -/
theorem wbddReduceExhaustive_eq (x : WBDDInstance) :
    wbddReduceExhaustive x =
      wbddReduceStep^[x.graph.distinctVertices.length + 2] (wbddInit x) := by
  exact (rfl : _ = wbddReduceExhaustive x).symm

/-- Every iterate of `wbddReduceStep` starting from `wbddInit x` preserves `WBDDStateInv x`. -/
theorem wbddReduceStep_iterate_inv (x : WBDDInstance) :
    ∀ t : ℕ, WBDDStateInv x (wbddReduceStep^[t] (wbddInit x))
  | 0 => wbddInit_inv x
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact wbddReduceStep_inv (wbddReduceStep_iterate_inv x t)

/-- `wbddReduceExhaustive x` preserves the invariant `WBDDStateInv x`. -/
theorem wbddReduceExhaustive_inv (x : WBDDInstance) :
    WBDDStateInv x (wbddReduceExhaustive x) :=
  wbddReduceStep_iterate_inv x _

private lemma wbddReduceStep_iterate_preserves_reduced {x : WBDDInstance} :
    ∀ (t : ℕ) {st : WBDDState}, WBDDStateInv x st → WBDDReduced st →
      WBDDReduced (wbddReduceStep^[t] st)
  | 0, _, _, hred => hred
  | t + 1, st, hinv, hred => by
    rw [Function.iterate_succ_apply]
    exact wbddReduceStep_iterate_preserves_reduced t (wbddReduceStep_inv hinv)
      (wbddReduceStep_preserves_reduced (wbddStateInv_iff.mp hinv).2.1 hred)

private lemma wbddReduceStep_iterate_reduced {x : WBDDInstance} :
    ∀ (n : ℕ) {st : WBDDState}, WBDDStateInv x st → wbddPotential st ≤ n →
      WBDDReduced (wbddReduceStep^[n + 1] st)
  | 0, st, hinv, hpot => by
    rcases wbddReduceStep_progress hinv with hred | hlt
    · exact hred
    · omega
  | n + 1, st, hinv, hpot => by
    rw [Function.iterate_succ_apply]
    rcases wbddReduceStep_progress hinv with hred | hlt
    · exact wbddReduceStep_iterate_preserves_reduced (n + 1) (wbddReduceStep_inv hinv) hred
    · exact wbddReduceStep_iterate_reduced n (wbddReduceStep_inv hinv) (by omega)

/-- `wbddReduceExhaustive x` reaches a `WBDDReduced` state. -/
theorem wbddReduceExhaustive_reduced (x : WBDDInstance) :
    WBDDReduced (wbddReduceExhaustive x) := by
  unfold wbddReduceExhaustive
  refine wbddReduceStep_iterate_reduced (x.graph.distinctVertices.length + 1) (wbddInit_inv x) ?_
  rw [wbddPotential_eq, wbddInit_eq]
  simp

/-- When `(wbddReduceExhaustive x).ok = true`, the reduced graph has at most `30 · fen(x)` edges
and at most `30 · fen(x)` vertices. -/
theorem wbddReduceExhaustive_card_le {x : WBDDInstance}
    (hok : (wbddReduceExhaustive x).ok = true) :
    (wbddReduceExhaustive x).graph.vertices.length ≤
      (wbddReduceExhaustive x).graph.induced.edgeFinset.card ∧
    (wbddReduceExhaustive x).graph.induced.edgeFinset.card ≤ 30 * graphFEN x.graph := by
  classical
  set st := wbddReduceExhaustive x
  have hinv := wbddStateInv_iff.mp (wbddReduceExhaustive_inv x)
  have hred := wbddReduced_iff.mp (wbddReduceExhaustive_reduced x)
  have hnd : st.graph.vertices.Nodup := hinv.2.1
  have hfen : graphFEN st.graph ≤ graphFEN x.graph := hinv.2.2.2.2.2.2.2.2.1
  rcases hred with hf | ⟨hall, hno11⟩
  · rw [hok] at hf; cases hf
  · have hmin : ∀ v : { u // u ∈ st.graph.vertices }, 2 ≤ st.graph.induced.degree v := fun v => by
      rw [← vertDeg_eq_degree hnd v.2]
      exact (hall v.1 v.2).2.2
    have hcard := card_le_of_no_long_deg2_path st.graph.induced hmin (L := 9) (by omega) hno11
    have hvcard : Fintype.card { u // u ∈ st.graph.vertices } = st.graph.vertices.length := by
      have h1 : Fintype.card { u // u ∈ st.graph.vertices } = st.graph.vertices.toFinset.card :=
        Fintype.card_of_subtype st.graph.vertices.toFinset fun _ => List.mem_toFinset
      rw [h1, List.toFinset_card_of_nodup hnd]
    rw [hvcard] at hcard
    rw [graphFEN_eq] at hfen
    exact ⟨hcard.1, hcard.2.trans (by omega)⟩

/-- `wbddReduceExhaustive` is computable in polynomial time. -/
theorem computableInPolyTime_wbddReduceExhaustive :
    ComputableInPolyTime wbddReduceExhaustive encWBDD encWBDDState := by
  have hcount : ComputableInPolyTime
      (fun x : WBDDInstance => x.graph.distinctVertices.length + 2) encWBDD encUnary :=
    unary_add'
      ((length_list encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp (encWBDD_graph_polyTime id')))
      (const (encOut := encUnary) 2)
  have hbound : PolyBounded (fun x : WBDDInstance => (encWBDD x).length)
      (fun x : WBDDInstance => 60 * ((encWBDD x).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 60 2 fun _ => le_rfl
  have hit := ComputableInPolyTime.iterate hcount computableInPolyTime_wbddInit
    computableInPolyTime_wbddReduceStep hbound
    (fun x i _ => length_encWBDDState_le (wbddReduceStep_iterate_inv x i))
  exact hit.of_enc_eq fun x => congrArg encWBDDState (wbddReduceExhaustive_eq x).symm

/-! ### Kernelization for `WBDDFixed r` (Proposition 21) -/

/-- Trivial YES-instance of `WBDDFixed r` (empty graph, `k = 0`, `fen = 0`). -/
def wbddTrivialYes (r : ℕ) : WBDDInstance :=
  ⟨⟨[], []⟩, 0, r, []⟩

/-- Trivial NO-instance of `WBDDFixed r` (isolated vertex `0` of weight `r + 1`, `k = 0`,
`fen = 0`). -/
def wbddTrivialNo (r : ℕ) : WBDDInstance :=
  ⟨⟨[0], []⟩, 0, r, [r + 1]⟩

private lemma graphFEN_empty_edges {vs : List ℕ} : graphFEN ⟨vs, []⟩ = 0 := by
  rw [graphFEN_eq, feedbackEdgeNum_eq]
  apply Nat.eq_zero_of_le_zero
  refine Nat.sInf_le ?_
  refine ⟨∅, isFeedbackEdgeSet_iff.mpr ⟨by simp, ?_⟩, by simp⟩
  intro v p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons hadj _ =>
    rw [SimpleGraph.deleteEdges_adj] at hadj
    have h1 := hadj.1
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at h1
    simp at h1

private lemma wbddTrivialYes_mem (r : ℕ) : wbddTrivialYes r ∈ WBDDFixed r := by
  rw [mem_WBDDFixed_iff, mem_WBDD_iff, hasWBDDSolution_iff]
  refine ⟨rfl, ⟨∅, isWBDDSolution_iff.mpr ⟨by simp, fun v _ => ?_⟩⟩⟩
  exact (List.not_mem_nil v.2).elim

private lemma wbddTrivialNo_not_mem (r : ℕ) : wbddTrivialNo r ∉ WBDDFixed r := by
  rw [mem_WBDDFixed_iff, mem_WBDD_iff, hasWBDDSolution_iff]
  rintro ⟨_, S, hS⟩
  rw [isWBDDSolution_iff] at hS
  have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS.1)
  have hv : (⟨0, by simp [wbddTrivialNo]⟩ : { u // u ∈ (wbddTrivialNo r).graph.vertices }) ∉ S := by
    rw [hSempty]; exact Finset.notMem_empty _
  have hbd := hS.2 ⟨0, by simp [wbddTrivialNo]⟩ hv
  have hw : colorOf (wbddTrivialNo r).graph (wbddTrivialNo r).weights 0 = r + 1 := by
    simp [wbddTrivialNo, colorOf]
  rw [hw] at hbd
  have hle : ((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := le_trans le_add_self hbd
  have hnat : r + 1 ≤ r := Nat.cast_le.mp hle
  omega

/-- Kernelization map for `WBDDFixed r` (`prop:wbdd_kernel`). -/
def wbddKernel (r : ℕ) (x : WBDDInstance) : WBDDInstance :=
  if x.r = r then
    let st := wbddReduceExhaustive x
    if st.ok then
      if st.graph.vertices.length ≤ st.k then wbddTrivialYes r
      else ⟨relabelGraph st.graph, st.k, r, st.weights⟩
    else wbddTrivialNo r
  else wbddTrivialNo r

/-- Unfolding characterization of `wbddKernel`. -/
theorem wbddKernel_eq (r : ℕ) (x : WBDDInstance) :
    wbddKernel r x =
      if x.r = r then
        let st := wbddReduceExhaustive x
        if st.ok then
          if st.graph.vertices.length ≤ st.k then wbddTrivialYes r
          else ⟨relabelGraph st.graph, st.k, r, st.weights⟩
        else wbddTrivialNo r
      else wbddTrivialNo r := by
  exact (rfl : _ = wbddKernel r x).symm

/-- `wbddKernel r` preserves membership in `WBDDFixed r`. -/
theorem wbddKernel_mem_iff (r : ℕ) (x : WBDDInstance) :
    wbddKernel r x ∈ WBDDFixed r ↔ x ∈ WBDDFixed r := by
  rw [wbddKernel_eq]
  by_cases hxr : x.r = r
  · simp only [hxr, ↓reduceIte]
    set st := wbddReduceExhaustive x
    have hinv := wbddStateInv_iff.mp (wbddReduceExhaustive_inv x)
    have hstr : st.r = r := hinv.1.trans hxr
    have hnd : st.graph.vertices.Nodup := hinv.2.1
    have hsol := hinv.2.2.2.2.2.2.2.2.2
    by_cases hok : st.ok = true
    · simp only [hok, ↓reduceIte]
      by_cases hvk : st.graph.vertices.length ≤ st.k
      · simp only [hvk, ↓reduceIte]
        have hall : HasWBDDSolution st.graph.induced st.r st.k
            (fun v => colorOf st.graph st.weights v.1) := by
          classical
          rw [hasWBDDSolution_iff]
          refine ⟨Finset.univ, isWBDDSolution_iff.mpr
            ⟨?_, fun v hv => (hv (Finset.mem_univ v)).elim⟩⟩
          have h1 : (Finset.univ : Finset { u // u ∈ st.graph.vertices }).card =
              st.graph.vertices.toFinset.card :=
            Fintype.card_of_subtype st.graph.vertices.toFinset fun _ => List.mem_toFinset
          rw [h1, List.toFinset_card_of_nodup hnd]
          exact hvk
        exact ⟨fun _ => mem_WBDDFixed_iff.mpr ⟨hxr, mem_WBDD_iff.mpr (hsol.mp ⟨hok, hall⟩)⟩,
          fun _ => wbddTrivialYes_mem r⟩
      · simp only [hvk, ↓reduceIte]
        rw [mem_WBDDFixed_iff, mem_WBDD_iff, mem_WBDDFixed_iff, mem_WBDD_iff]
        dsimp only
        rw [← hsol]
        change (r = r ∧ HasWBDDSolution (relabelGraph st.graph).induced r st.k
          (fun v => colorOf (relabelGraph st.graph) st.weights v.1)) ↔
          (x.r = r ∧ st.ok = true ∧ HasWBDDSolution st.graph.induced st.r st.k
            (fun v => colorOf st.graph st.weights v.1))
        simp only [hxr, hok, true_and, hstr]
        exact hasWBDDSolution_iso_iff (relabelGraph_induced_iso hnd) fun v =>
          (colorOf_relabelGraph hnd st.weights v).symm
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
      have hno_iff : x ∉ WBDDFixed r := by
        rw [mem_WBDDFixed_iff, mem_WBDD_iff, ← hsol]
        rintro ⟨_, hok', _⟩; exact hok hok'
      exact ⟨fun h => (wbddTrivialNo_not_mem r h).elim, fun h => (hno_iff h).elim⟩
  · simp only [hxr, ↓reduceIte]
    exact ⟨fun h => (wbddTrivialNo_not_mem r h).elim,
      fun h => (hxr (mem_WBDDFixed_iff.mp h).1).elim⟩

/-- Linear vertex and edge bounds for `wbddKernel r x`:
`|V(G')| ≤ 30 · fen(G) + 1`, `|E(G')| ≤ 30 · fen(G)`, and `fen(G') ≤ fen(G)`. -/
theorem wbddKernel_graph_bounds (r : ℕ) (x : WBDDInstance) :
    (wbddKernel r x).graph.vertices.length ≤ 30 * graphFEN x.graph + 1 ∧
    (wbddKernel r x).graph.edges.length ≤ 30 * graphFEN x.graph ∧
    graphFEN (wbddKernel r x).graph ≤ graphFEN x.graph := by
  rw [wbddKernel_eq]
  by_cases hxr : x.r = r
  · simp only [hxr, ↓reduceIte]
    set st := wbddReduceExhaustive x
    have hinv := wbddStateInv_iff.mp (wbddReduceExhaustive_inv x)
    have hnd : st.graph.vertices.Nodup := hinv.2.1
    have hfen : graphFEN st.graph ≤ graphFEN x.graph := hinv.2.2.2.2.2.2.2.2.1
    by_cases hok : st.ok = true
    · simp only [hok, ↓reduceIte]
      by_cases hvk : st.graph.vertices.length ≤ st.k
      · simp only [hvk, ↓reduceIte, wbddTrivialYes, List.length_nil]
        exact ⟨by omega, by omega, by rw [graphFEN_empty_edges]; exact Nat.zero_le _⟩
      · simp only [hvk, ↓reduceIte]
        obtain ⟨hVE, hE⟩ := wbddReduceExhaustive_card_le hok
        refine ⟨?_, ?_, ?_⟩
        · rw [relabelGraph_vertices, List.length_range]
          exact (hVE.trans hE).trans (Nat.le_succ _)
        · rw [relabelGraph_edges_length hnd]
          exact hE
        · rw [relabelGraph_graphFEN_eq hnd]
          exact hfen
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, wbddTrivialNo, List.length_singleton,
        List.length_nil]
      exact ⟨by omega, by omega, by rw [graphFEN_empty_edges]; exact Nat.zero_le _⟩
  · simp only [hxr, ↓reduceIte, wbddTrivialNo, List.length_singleton, List.length_nil]
    exact ⟨by omega, by omega, by rw [graphFEN_empty_edges]; exact Nat.zero_le _⟩

/-- Quadratic bit-length bound for `encWBDD (wbddKernel r x)` as a function of `graphFEN x.graph`
(with constant depending only on fixed `r`). -/
theorem wbddKernel_enc_length_le (r : ℕ) (x : WBDDInstance) :
    (encWBDD (wbddKernel r x)).length ≤
      (20000 + 200 * r + (encWBDD (wbddTrivialYes r)).length +
        (encWBDD (wbddTrivialNo r)).length) * (graphFEN x.graph + 1) ^ 2 := by
  set C := 20000 + 200 * r + (encWBDD (wbddTrivialYes r)).length +
    (encWBDD (wbddTrivialNo r)).length
  set f := graphFEN x.graph
  have h1sq : 1 ≤ (f + 1) ^ 2 := Nat.one_le_pow 2 (f + 1) (by omega)
  have hyes_C : (encWBDD (wbddTrivialYes r)).length ≤ C := by dsimp [C]; omega
  have hno_C : (encWBDD (wbddTrivialNo r)).length ≤ C := by dsimp [C]; omega
  have hyes : (encWBDD (wbddTrivialYes r)).length ≤ C * (f + 1) ^ 2 :=
    hyes_C.trans (Nat.le_mul_of_pos_right C h1sq)
  have hno : (encWBDD (wbddTrivialNo r)).length ≤ C * (f + 1) ^ 2 :=
    hno_C.trans (Nat.le_mul_of_pos_right C h1sq)
  rw [wbddKernel_eq]
  by_cases hxr : x.r = r
  · simp only [hxr, ↓reduceIte]
    set st := wbddReduceExhaustive x
    have hinv := wbddStateInv_iff.mp (wbddReduceExhaustive_inv x)
    have hred := wbddReduced_iff.mp (wbddReduceExhaustive_reduced x)
    have hstr : st.r = r := hinv.1.trans hxr
    have hnd : st.graph.vertices.Nodup := hinv.2.1
    have hwl : st.weights.length = st.graph.vertices.length := hinv.2.2.1
    by_cases hok : st.ok = true
    · simp only [hok, ↓reduceIte]
      by_cases hvk : st.graph.vertices.length ≤ st.k
      · simp only [hvk, ↓reduceIte]; exact hyes
      · simp only [hvk, ↓reduceIte]
        obtain ⟨hVE, hE⟩ := wbddReduceExhaustive_card_le hok
        rcases hred with hf | ⟨hall, _⟩
        · rw [hok] at hf; cases hf
        · set n := st.graph.vertices.length
          have hn : n ≤ 30 * f := hVE.trans hE
          have hm : (relabelGraph st.graph).edges.length ≤ 30 * f := by
            rw [relabelGraph_edges_length hnd]; exact hE
          have hG_enc : (encGraph (relabelGraph st.graph)).length ≤
              2 * (n * (2 * n + 1)) + (relabelGraph st.graph).edges.length * (6 * n + 5) + 4 :=
            length_encGraph_relabelGraph_le st.graph
          have hk_enc : (encNat st.k).length ≤ 30 * f :=
            (length_encNat_le_self' st.k).trans (by omega)
          have hr_enc : (encNat r).length ≤ r := length_encNat_le_self' r
          have hws_enc : (encList encNat st.weights).length ≤ n * (2 * r + 1) := by
            have h1 := length_encList_bound encNat (l := st.weights) (M := r) fun w hw => by
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
              have hidxv : idx < st.graph.vertices.length := by omega
              have hcol : colorOf st.graph st.weights st.graph.vertices[idx] = st.weights[idx] := by
                simp only [colorOf, hnd.idxOf_getElem idx hidxv]
                simp [List.getD_eq_getElem?_getD, hidx]
              have hle := (hall st.graph.vertices[idx] (List.getElem_mem hidxv)).2.1
              rw [hcol, hstr] at hle
              exact (length_encNat_le_self' _).trans hle
            simpa [hwl, n] using h1
          have htot : (encWBDD ⟨relabelGraph st.graph, st.k, r, st.weights⟩).length =
              2 * (encGraph (relabelGraph st.graph)).length + 1 +
              (2 * (encNat st.k).length + 1 +
              (2 * (encNat r).length + 1 + (encList encNat st.weights).length)) := by
            rw [encWBDD_apply, length_encPair, length_encPair, length_encPair]
          have hG_le : (encGraph (relabelGraph st.graph)).length ≤
              9000 * f ^ 2 + 210 * f + 4 := by
            have hnm : (relabelGraph st.graph).edges.length * (6 * n + 5) ≤
                30 * f * (6 * (30 * f) + 5) :=
              Nat.mul_le_mul hm (by omega)
            have hnn : n * (2 * n + 1) ≤ 30 * f * (2 * (30 * f) + 1) :=
              Nat.mul_le_mul hn (by omega)
            nlinarith
          have hws_le : (encList encNat st.weights).length ≤ 30 * f * (2 * r + 1) :=
            hws_enc.trans (Nat.mul_le_mul_right _ hn)
          have hC_ge : 20000 + 200 * r ≤ C := by omega
          nlinarith
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact hno
  · simp only [hxr, ↓reduceIte]; exact hno

/-- `wbddKernel r` is computable in polynomial time. -/
theorem computableInPolyTime_wbddKernel (r : ℕ) :
    ComputableInPolyTime (wbddKernel r) encWBDD encWBDD := by
  have hxr : ComputableInPolyTime (fun x : WBDDInstance => decide (x.r = r)) encWBDD encBool :=
    (ComputableInPolyTime.beq (encWBDD_r_polyTime id') (const (encOut := encNat) r)).of_enc_eq
      fun _ => congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hst := computableInPolyTime_wbddReduceExhaustive
  have hok := encWBDDState_ok_polyTime hst
  have hG := encWBDDState_graph_polyTime hst
  have hk := encWBDDState_k_polyTime hst
  have hws := encWBDDState_weights_polyTime hst
  have hnv : ComputableInPolyTime
      (fun x : WBDDInstance => (wbddReduceExhaustive x).graph.vertices.length) encWBDD encNat :=
    unary_to_binary.comp ((length_list encNat).comp (encGraph_vertices_polyTime hG))
  have hvk : ComputableInPolyTime
      (fun x : WBDDInstance =>
        decide ((wbddReduceExhaustive x).graph.vertices.length ≤ (wbddReduceExhaustive x).k))
      encWBDD encBool :=
    binary_le' hnv hk
  have hrel : ComputableInPolyTime
      (fun x : WBDDInstance => relabelGraph (wbddReduceExhaustive x).graph) encWBDD encGraph :=
    (computableInPolyTime_relabelGraph.comp hG).of_enc_eq fun _ => rfl
  have hmain := encWBDD_mk_polyTime hrel hk (const (encOut := encNat) r) hws
  have hbr1 := ComputableInPolyTime.ite hvk (const (encOut := encWBDD) (wbddTrivialYes r)) hmain
  have hbr2 := ComputableInPolyTime.ite hok hbr1 (const (encOut := encWBDD) (wbddTrivialNo r))
  have hbr3 := ComputableInPolyTime.ite hxr hbr2 (const (encOut := encWBDD) (wbddTrivialNo r))
  exact hbr3.of_enc_eq fun x => congrArg encWBDD (by rw [wbddKernel_eq]; simp)

/-- **Proposition 21 (`prop:wbdd_kernel`, `main.tex:966–980`)**:
For constant `r`, **Weighted Bounded-Degree Deletion** (\textsc{WBDD}) parameterized by the
feedback edge number $\mathrm{fen}$ admits a polynomial-time kernelization `wbddKernel r` whose
output graph has at most `30 · fen(G) + 1` vertices, at most `30 · fen(G)` edges, and feedback edge
number at most `fen(G)`. -/
theorem prop_wbdd_kernel (r : ℕ) :
    ComputableInPolyTime (wbddKernel r) encWBDD encWBDD ∧
    (∀ x, wbddKernel r x ∈ WBDDFixed r ↔ x ∈ WBDDFixed r) ∧
    (∀ x, (wbddKernel r x).graph.vertices.length ≤ 30 * graphFEN x.graph + 1 ∧
      (wbddKernel r x).graph.edges.length ≤ 30 * graphFEN x.graph ∧
      graphFEN (wbddKernel r x).graph ≤ graphFEN x.graph) :=
  ⟨computableInPolyTime_wbddKernel r, wbddKernel_mem_iff r, wbddKernel_graph_bounds r⟩

/-- **Proposition 21 (`prop:wbdd_kernel`), `HasPolyKernel` form**:
For every constant `r : ℕ`, `(WBDDFixed r, graphFEN)` admits a polynomial kernel. -/
theorem prop_wbdd_kernel_hasPolyKernel (r : ℕ) :
    HasPolyKernel encWBDD (fun x => graphFEN x.graph) (WBDDFixed r) := by
  let C := 20000 + 200 * r + (encWBDD (wbddTrivialYes r)).length +
    (encWBDD (wbddTrivialNo r)).length
  refine ⟨wbddKernel r, fun f => C * (f + 1) ^ 2, ?_, ?_⟩
  · fun_prop
  · refine ⟨computableInPolyTime_wbddKernel r, wbddKernel_mem_iff r,
      wbddKernel_enc_length_le r, fun x => ?_⟩
    have hfen := (wbddKernel_graph_bounds r x).2.2
    have hC1 : 1 ≤ C := by dsimp [C]; omega
    nlinarith

end Papers.arxiv_2308_00501
