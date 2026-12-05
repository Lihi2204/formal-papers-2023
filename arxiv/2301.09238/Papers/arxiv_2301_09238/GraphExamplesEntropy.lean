module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gonçalves, Danilo Royer, Felipe
   Augusto Tasca, "Entropy of Local Homeomorphisms With Applications to Infinite Alphabet Shift
   Spaces", arXiv:2301.09238, https://arxiv.org/abs/2301.09238, DOI:
   https://doi.org/10.1093/imrn/rnad205. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.DeaconuRenault.DirectedGraph
public import PaperLib.Dynamics.Topological.DeaconuRenault.Shift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2301_09238.FactorAndRestriction
public import Papers.arxiv_2301_09238.GraphSubgraphEntropy
public import Papers.arxiv_2301_09238.GurevichSubgraphEntropy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Explicit Locally Finite Graph Entropy Computations (Examples 7.23 and 7.24)

This module completes Section 7.3 (`\subsection{The entropy of a row-finite graph.}`) of
`arXiv:2301.09238` (`main.tex:1371–1536`) with the two worked graph-entropy examples:

1. **Two-way infinite ladder graph (`\label{ex2}`, Example 7.23)**:
   * `twoWayLadderGraph : DirectedGraph ℕ (Bool × ℕ)` with forward edges `(true, k) : k → k + 1`
     and backward edges `(false, k) : k + 1 → k`, proved locally finite without sinks.
   * Exhausting finite subgraphs `twoWayLadderSub m` on vertices `{0, …, m}` whose exact
     topological entropy for `m ≥ 1` is `ENNReal.ofReal (Real.log (2 * Real.cos (π / (m + 2))))`
     (`twoWayLadderSub_subgraphTopologicalEntropy`), proved via the positive sine eigenvector
     `w u = Real.sin ((u + 1) * π / (m + 2))`.
   * Explicit `m = 1` check `twoWayLadderSub_one_entropy_eq_zero` showing `h(H₁) = 0 ≠ log 2`, and
     evaluation `twoWayLadderGraph_entropy_eq_log_two` giving `h = log 2` across topological,
     ultragraph metric, and Gurevich metric entropies.
2. **Disjoint union of the two-way ladder and the 3-petal rose (Example 7.24)**:
   * `rose3Graph : DirectedGraph Unit (Fin 3)` (`3^n` paths of length `n`, entropy `log 3`).
   * `ladderDisjointRose : DirectedGraph (ℕ ⊕ Unit) ((Bool × ℕ) ⊕ Fin 3)`, evaluated to `log 3`
     (`ladderDisjointRose_entropy_eq_log_three`) via Gurevich-metric isometries onto the two clopen
     invariant pieces and Proposition 5.3 (`DR.metricEntropy_eq_iSup_restrict_of_pairwiseDisjoint`)
     together with `\label{andorinha}`.

## Main declarations

* `Papers.arxiv_2301_09238.GraphShift.twoWayLadderGraph`,
  `Papers.arxiv_2301_09238.GraphShift.twoWayLadderGraph_hasNoSinks`,
  `Papers.arxiv_2301_09238.GraphShift.twoWayLadderGraph_isLocallyFinite`,
  `Papers.arxiv_2301_09238.GraphShift.twoWayLadderSub`,
  `Papers.arxiv_2301_09238.GraphShift.twoWayLadderSub_isFinite`,
  `Papers.arxiv_2301_09238.GraphShift.twoWayLadderSub_hasNoSinks`,
  `Papers.arxiv_2301_09238.GraphShift.twoWayLadderSub_subgraphTopologicalEntropy`,
  `Papers.arxiv_2301_09238.GraphShift.twoWayLadderSub_one_entropy_eq_zero`,
  `Papers.arxiv_2301_09238.GraphShift.twoWayLadderGraph_entropy_eq_log_two`.
* `Papers.arxiv_2301_09238.GraphShift.rose3Graph`,
  `Papers.arxiv_2301_09238.GraphShift.rose3Graph_hasNoSinks`,
  `Papers.arxiv_2301_09238.GraphShift.rose3Graph_isFinite`,
  `Papers.arxiv_2301_09238.GraphShift.rose3Graph_entropy_eq_log_three`.
* `Papers.arxiv_2301_09238.GraphShift.ladderDisjointRose`,
  `Papers.arxiv_2301_09238.GraphShift.ladderDisjointRose_hasNoSinks`,
  `Papers.arxiv_2301_09238.GraphShift.ladderDisjointRose_isLocallyFinite`,
  `Papers.arxiv_2301_09238.GraphShift.ladderDisjointRose_entropy_eq_log_three`.

## Source correspondence

Section 7.3 (`main.tex:1371–1536`) of `arXiv:2301.09238`:

* Example 7.23 (`\label{ex2}`, lines 1371–1443): `twoWayLadderGraph`, `twoWayLadderSub`,
  `twoWayLadderSub_subgraphTopologicalEntropy`, `twoWayLadderSub_one_entropy_eq_zero`,
  `twoWayLadderGraph_entropy_eq_log_two`.
* Example 7.24 (lines 1445–1536): `rose3Graph`, `rose3Graph_entropy_eq_log_three`,
  `ladderDisjointRose`, `ladderDisjointRose_entropy_eq_log_three`.

## Formalization Notes

* In Example 7.23 (`main.tex:1441–1442`), the finite subgraph $H_1$ on vertices $\{v_0, v_1\}$ has
  only out-degree $1$ at each vertex (`twoWayLadderSub_one_entropy_eq_zero`), so $h(\sigma_{H_1}) =
  0 = \log(2 \cos(\pi / 3)) \neq \log 2$, and similarly $h(\sigma_{H_m}) = \log(2\cos(\pi/(m+2)))
  < \log 2$ for every $m \ge 1$; taking $\sup_{m \ge 1}$ (`m → ∞`) nevertheless yields $\log 2$.
-/

@[expose] public section

open ENNReal Filter Function Set TopologicalSpace Topology

namespace Papers.arxiv_2301_09238

open Dynamics PaperLib.Dynamics PaperLib.Dynamics.DirectedGraph

namespace GraphShift

/-! ### 1. Asymptotic Log-Sandwich Helper -/

section Helpers

private lemma limsup_cardLog_div_eq_of_bounds {f : ℕ → ℕ} {c₁ c₂ r : ℝ}
    (hc₁ : 0 < c₁) (hr : 1 ≤ r)
    (hlow : ∀ n ≥ 1, c₁ * r ^ n ≤ (f n : ℝ))
    (hupp : ∀ n ≥ 1, (f n : ℝ) ≤ c₂ * r ^ n) :
    Filter.limsup (fun n : ℕ ↦ cardLog (f n : ℕ∞) / (n : ℝ≥0∞)) Filter.atTop =
      ENNReal.ofReal (Real.log r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hc₂ : 0 < c₂ := by
    have h1 := hlow 1 le_rfl; have h2 := hupp 1 le_rfl; nlinarith [pow_one r]
  have hlog_r_nn : 0 ≤ Real.log r := Real.log_nonneg hr
  have hbound_low : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.log c₁ / (n : ℝ) + Real.log r))
      atTop (𝓝 (ENNReal.ofReal (Real.log r))) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.log c₁ / (n : ℝ) + Real.log r) atTop
        (𝓝 (0 + Real.log r)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at h0; exact ENNReal.tendsto_ofReal h0
  have hbound_upp : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.log c₂ / (n : ℝ) + Real.log r))
      atTop (𝓝 (ENNReal.ofReal (Real.log r))) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.log c₂ / (n : ℝ) + Real.log r) atTop
        (𝓝 (0 + Real.log r)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at h0; exact ENNReal.tendsto_ofReal h0
  have htend : Tendsto (fun n : ℕ ↦ cardLog (f n : ℕ∞) / (n : ℝ≥0∞))
      atTop (𝓝 (ENNReal.ofReal (Real.log r))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound_low hbound_upp ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hf_pos : (0 : ℝ) < f n := lt_of_lt_of_le (by positivity) (hlow n hn)
      have hlog : Real.log c₁ + (n : ℝ) * Real.log r ≤ Real.log (f n : ℝ) := by
        rw [← Real.log_pow, ← Real.log_mul hc₁.ne' (pow_pos hr_pos n).ne']
        exact Real.log_le_log (by positivity) (hlow n hn)
      have hdiv : Real.log c₁ / (n : ℝ) + Real.log r ≤ Real.log (f n : ℝ) / (n : ℝ) := by
        rw [div_add' _ _ _ hn_pos.ne', mul_comm (Real.log r) (n : ℝ)]
        exact div_le_div_of_nonneg_right hlog hn_pos.le
      rw [cardLog_coe, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hn_pos]
      exact ENNReal.ofReal_le_ofReal hdiv
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hf_pos : (0 : ℝ) < f n := lt_of_lt_of_le (by positivity) (hlow n hn)
      have hlog : Real.log (f n : ℝ) ≤ Real.log c₂ + (n : ℝ) * Real.log r := by
        rw [← Real.log_pow, ← Real.log_mul hc₂.ne' (pow_pos hr_pos n).ne']
        exact Real.log_le_log hf_pos (hupp n hn)
      have hdiv : Real.log (f n : ℝ) / (n : ℝ) ≤ Real.log c₂ / (n : ℝ) + Real.log r := by
        rw [div_add' _ _ _ hn_pos.ne', mul_comm (Real.log r) (n : ℝ)]
        exact div_le_div_of_nonneg_right hlog hn_pos.le
      rw [cardLog_coe, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hn_pos]
      exact ENNReal.ofReal_le_ofReal hdiv
  exact htend.limsup_eq

private lemma finite_finitePaths_local {V E : Type*} (G : DirectedGraph V E) [Finite E] (n : ℕ) :
    (finitePaths G n).Finite :=
  (Set.finite_range (List.ofFn : (Fin n → E) → List E)).subset fun α ⟨hlen, _⟩ ↦
    ⟨fun i ↦ α[i.1]'(hlen ▸ i.2), List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp⟩

end Helpers

/-! ### 2. Two-Way Infinite Ladder Graph and Finite Subgraphs (Example 7.23) -/

section TwoWayLadder

/-- The two-way infinite ladder graph on `ℕ`: `(true, k)` goes `k → k + 1` and `(false, k)`
goes `k + 1 → k`. -/
def twoWayLadderGraph : DirectedGraph ℕ (Bool × ℕ) where
  source e := if e.1 then e.2 else e.2 + 1
  range e := if e.1 then e.2 + 1 else e.2

@[simp, grind =] theorem twoWayLadderGraph_source_true (k : ℕ) :
    twoWayLadderGraph.source (true, k) = k := rfl
@[simp, grind =] theorem twoWayLadderGraph_source_false (k : ℕ) :
    twoWayLadderGraph.source (false, k) = k + 1 := rfl
@[simp, grind =] theorem twoWayLadderGraph_range_true (k : ℕ) :
    twoWayLadderGraph.range (true, k) = k + 1 := rfl
@[simp, grind =] theorem twoWayLadderGraph_range_false (k : ℕ) :
    twoWayLadderGraph.range (false, k) = k := rfl

private lemma twoWayLadderGraph_eq_of_source {e : Bool × ℕ} {v : ℕ}
    (hs : twoWayLadderGraph.source e = v) :
    e = if e.1 then (true, v) else (false, v - 1) := by
  rcases e with ⟨_ | _, k⟩
  · change k + 1 = v at hs; simp [← hs]
  · change k = v at hs; simp [← hs]

/-- `twoWayLadderGraph` has no sinks (`e_{v+1} = (true, v)` leaves `v`). -/
theorem twoWayLadderGraph_hasNoSinks : twoWayLadderGraph.HasNoSinks := fun v ↦
  ⟨(true, v), rfl⟩

/-- `twoWayLadderGraph` is locally finite (hence row-finite): every vertex has at most two
outgoing and two incoming edges. -/
theorem twoWayLadderGraph_isLocallyFinite : twoWayLadderGraph.IsLocallyFinite := by
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · refine (({(true, v), (false, v - 1)} : Finset (Bool × ℕ)).finite_toSet).subset fun e he ↦ ?_
    rcases e with ⟨_ | _, k⟩
    · change k + 1 = v at he; simp [← he]
    · change k = v at he; simp [← he]
  · refine (({(false, v), (true, v - 1)} : Finset (Bool × ℕ)).finite_toSet).subset fun e he ↦ ?_
    rcases e with ⟨_ | _, k⟩
    · change k = v at he; simp [← he]
    · change k + 1 = v at he; simp [← he]

/-- The finite subgraph $H_m$ of `twoWayLadderGraph` on vertices `{0, …, m}` and edges with
second coordinate `< m`. -/
def twoWayLadderSub (m : ℕ) : twoWayLadderGraph.Subgraph where
  verts := {v : ℕ | v ≤ m}
  edges := {e : Bool × ℕ | e.2 < m}
  source_mem {e} he := by
    rcases e with ⟨_ | _, k⟩ <;> change k < m at he <;> change _ ≤ m <;>
      dsimp [twoWayLadderGraph] <;> omega
  range_mem {e} he := by
    rcases e with ⟨_ | _, k⟩ <;> change k < m at he <;> change _ ≤ m <;>
      dsimp [twoWayLadderGraph] <;> omega

@[simp] theorem mem_twoWayLadderSub_verts {m v : ℕ} : v ∈ (twoWayLadderSub m).verts ↔ v ≤ m :=
  Iff.rfl
@[simp] theorem mem_twoWayLadderSub_edges {m : ℕ} {e : Bool × ℕ} :
    e ∈ (twoWayLadderSub m).edges ↔ e.2 < m := Iff.rfl

/-- `twoWayLadderSub m` is finite for every `m : ℕ`. -/
theorem twoWayLadderSub_isFinite (m : ℕ) : (twoWayLadderSub m).IsFinite := by
  refine ⟨(Set.finite_le_nat m).subset fun _ hv ↦ hv, ?_⟩
  exact (((Finset.univ : Finset Bool) ×ˢ Finset.range m).finite_toSet).subset fun e he ↦
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr he⟩

/-- For every `m ≥ 1`, `twoWayLadderSub m` has no sinks. -/
theorem twoWayLadderSub_hasNoSinks {m : ℕ} (hm : 1 ≤ m) :
    (twoWayLadderSub m).toDirectedGraph.HasNoSinks := fun ⟨v, hv⟩ ↦ by
  by_cases hlt : v < m
  · exact ⟨⟨(true, v), hlt⟩, Subtype.ext rfl⟩
  · have hvm : v = m := le_antisymm hv (not_lt.mp hlt)
    exact ⟨⟨(false, m - 1), Nat.sub_lt hm zero_lt_one⟩,
      Subtype.ext (by
        simp only [DirectedGraph.Subgraph.toDirectedGraph_source, twoWayLadderGraph_source_false,
          hvm]
        exact Nat.sub_add_cancel hm)⟩

private lemma twoWayLadderSub_core_eq {m : ℕ} (hm : 1 ≤ m) :
    Subgraph.core (twoWayLadderSub m) = twoWayLadderSub m := by
  have hcyc : ∀ v ∈ (twoWayLadderSub m).verts,
      ∃ γ : (twoWayLadderSub m).toDirectedGraph.toUltragraph.InfPath,
        ((twoWayLadderSub m).toDirectedGraph.source (γ.1 0)).1 = v := fun v hv ↦ by
    by_cases hlt : v < m
    · let e0 : (twoWayLadderSub m).edges := ⟨(true, v), hlt⟩
      let e1 : (twoWayLadderSub m).edges := ⟨(false, v), hlt⟩
      refine ⟨⟨fun k ↦ if Even k then e0 else e1, fun k ↦ ?_⟩, by simp [e0]⟩
      rw [(twoWayLadderSub m).toDirectedGraph.toUltragraph_source,
        (twoWayLadderSub m).toDirectedGraph.toUltragraph_range, mem_singleton_iff]
      apply Subtype.ext
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hk1, e0, e1]
      · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hk1, e0, e1]
    · have hvm : v = m := le_antisymm hv (not_lt.mp hlt)
      let e0 : (twoWayLadderSub m).edges := ⟨(false, m - 1), Nat.sub_lt hm zero_lt_one⟩
      let e1 : (twoWayLadderSub m).edges := ⟨(true, m - 1), Nat.sub_lt hm zero_lt_one⟩
      refine ⟨⟨fun k ↦ if Even k then e0 else e1, fun k ↦ ?_⟩,
        by simp [e0, hvm, Nat.sub_add_cancel hm]⟩
      rw [(twoWayLadderSub m).toDirectedGraph.toUltragraph_source,
        (twoWayLadderSub m).toDirectedGraph.toUltragraph_range, mem_singleton_iff]
      apply Subtype.ext
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hk1, e0, e1]
      · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp [hk, hk1, e0, e1, Nat.sub_add_cancel hm]
  ext x
  · exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hcyc x hx⟩⟩
  · exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx,
      ⟨(twoWayLadderSub m).source_mem hx, hcyc _ ((twoWayLadderSub m).source_mem hx)⟩,
      ⟨(twoWayLadderSub m).range_mem hx, hcyc _ ((twoWayLadderSub m).range_mem hx)⟩⟩⟩

private def ladderP (m : ℕ) : ℕ → Fin (m + 1) → ℕ
  | 0, _ => 1
  | n + 1, u =>
    (if h : u.1 + 1 ≤ m then ladderP m n ⟨u.1 + 1, by omega⟩ else 0) +
      (if h : 1 ≤ u.1 then ladderP m n ⟨u.1 - 1, by omega⟩ else 0)

private lemma ladderP_sum_eq_ncard {m n : ℕ} (hn : 1 ≤ n) :
    (finitePaths (twoWayLadderSub m).toDirectedGraph n).ncard =
      ∑ u : Fin (m + 1), ladderP m n u := by
  classical
  have : Finite (twoWayLadderSub m).edges := (twoWayLadderSub_isFinite m).2.to_subtype
  let P (k : ℕ) (u : Fin (m + 1)) : Set (List (twoWayLadderSub m).edges) :=
    {α ∈ finitePaths (twoWayLadderSub m).toDirectedGraph k |
      ∃ hne : α ≠ [], ((twoWayLadderSub m).toDirectedGraph.source (α.head hne)).1 = u.1}
  have hP_fin : ∀ k u, (P k u).Finite := fun k u ↦
    (finite_finitePaths_local _ k).subset fun _ h ↦ h.1
  have hcard_P : ∀ k ≥ 1, ∀ u : Fin (m + 1), (P k u).ncard = ladderP m k u := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base =>
      intro u
      have hcard_eq : (P 1 u).ncard =
          (if h : u.1 + 1 ≤ m then 1 else 0) + (if h : 1 ≤ u.1 then 1 else 0) := by
        let S_true : Set (List (twoWayLadderSub m).edges) :=
          if h : u.1 + 1 ≤ m then
            {[⟨(true, u.1), mem_twoWayLadderSub_edges.mpr (by omega)⟩]}
          else ∅
        let S_false : Set (List (twoWayLadderSub m).edges) :=
          if h : 1 ≤ u.1 then
            {[⟨(false, u.1 - 1), mem_twoWayLadderSub_edges.mpr (by have := u.isLt; omega)⟩]}
          else ∅
        have hP_union : P 1 u = S_true ∪ S_false := by
          ext α
          refine ⟨fun ⟨⟨hlen, _⟩, hne, hsrc⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases List.length_eq_one_iff.mp hlen with ⟨e, rfl⟩
            simp only [List.head_cons] at hsrc
            have heq := twoWayLadderGraph_eq_of_source (e := e.1) hsrc
            cases hb : e.1.1
            · rw [hb] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
              have h1 : 1 ≤ u.1 := by
                rcases e with ⟨⟨_ | _, k⟩, _⟩
                · simp only [DirectedGraph.Subgraph.toDirectedGraph_source,
                    twoWayLadderGraph_source_false] at hsrc
                  omega
                · simp at hb
              refine Or.inr ?_
              simp only [S_false, dite_eq_left h1, mem_singleton_iff]
              congr 1; exact Subtype.ext heq
            · rw [hb] at heq; simp only [↓reduceIte] at heq
              have hle : u.1 + 1 ≤ m := by
                have he := e.2
                simp only [mem_twoWayLadderSub_edges, heq] at he
                omega
              refine Or.inl ?_
              simp only [S_true, dite_eq_left hle, mem_singleton_iff]
              congr 1; exact Subtype.ext heq
          · rcases h with h | h
            · by_cases hle : u.1 + 1 ≤ m
              · simp only [S_true, dite_eq_left hle, mem_singleton_iff] at h; subst h
                exact ⟨⟨rfl, (twoWayLadderSub m).toDirectedGraph.toUltragraph.isPath_singleton _⟩,
                  List.cons_ne_nil _ _, rfl⟩
              · simp [S_true, hle] at h
            · by_cases h1 : 1 ≤ u.1
              · simp only [S_false, dite_eq_left h1, mem_singleton_iff] at h; subst h
                exact ⟨⟨rfl, (twoWayLadderSub m).toDirectedGraph.toUltragraph.isPath_singleton _⟩,
                  List.cons_ne_nil _ _, by simp [Nat.sub_add_cancel h1]⟩
              · simp [S_false, h1] at h
        have hdisj : Disjoint S_true S_false := by
          rw [Set.disjoint_iff]; intro α ⟨h1, h2⟩
          by_cases hle : u.1 + 1 ≤ m <;> by_cases h1u : 1 ≤ u.1
          · simp only [S_true, S_false, dite_eq_left hle, dite_eq_left h1u, mem_singleton_iff]
              at h1 h2
            rw [h1, List.cons.injEq, Subtype.ext_iff, Prod.mk.injEq] at h2; simp at h2
          · simp only [S_false, dite_eq_right h1u] at h2; exact h2
          · simp only [S_true, dite_eq_right hle] at h1; exact h1
          · simp only [S_true, dite_eq_right hle] at h1; exact h1
        have hS1 : S_true.ncard = if h : u.1 + 1 ≤ m then 1 else 0 := by
          by_cases hle : u.1 + 1 ≤ m <;> simp [S_true, hle]
        have hS2 : S_false.ncard = if h : 1 ≤ u.1 then 1 else 0 := by
          by_cases h1u : 1 ≤ u.1 <;> simp [S_false, h1u]
        have hfin1 : S_true.Finite := by
          by_cases hle : u.1 + 1 ≤ m <;> simp [S_true, hle]
        have hfin2 : S_false.Finite := by
          by_cases h1u : 1 ≤ u.1 <;> simp [S_false, h1u]
        rw [hP_union, Set.ncard_union_eq hdisj hfin1 hfin2, hS1, hS2]
      refine hcard_eq.trans ?_
      simp [ladderP]
    | succ k hk ih =>
      intro u
      let PT := {α ∈ P (k + 1) u | ∃ hne : α ≠ [], (α.head hne).1.1 = true}
      let PF := {α ∈ P (k + 1) u | ∃ hne : α ≠ [], (α.head hne).1.1 = false}
      have hunion : P (k + 1) u = PT ∪ PF := by
        ext α; refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ h'.1)⟩
        obtain ⟨hne, _⟩ := h.2
        cases hb : (α.head hne).1.1
        · exact Or.inr ⟨h, hne, hb⟩
        · exact Or.inl ⟨h, hne, hb⟩
      have hdisj : Disjoint PT PF := by
        rw [Set.disjoint_iff]; intro α ⟨h1, h2⟩
        obtain ⟨_, hne1, hb1⟩ := h1; obtain ⟨_, hne2, hb2⟩ := h2
        rw [hb1] at hb2; exact Bool.false_ne_true hb2.symm
      have hPT_eq : PT.ncard =
          if h : u.1 + 1 ≤ m then ladderP m k ⟨u.1 + 1, by omega⟩ else 0 := by
        by_cases hle : u.1 + 1 ≤ m
        · rw [dite_eq_left hle, ← ih ⟨u.1 + 1, by omega⟩]
          let eT : (twoWayLadderSub m).edges :=
            ⟨(true, u.1), mem_twoWayLadderSub_edges.mpr (by omega)⟩
          have heT_bij : P k ⟨u.1 + 1, by omega⟩ =
              List.tail '' PT ∧ Set.InjOn List.tail PT := by
            refine ⟨?_, ?_⟩
            · ext β; constructor
              · intro ⟨⟨hβ_len, hβ_path⟩, hβ_ne, hβ_src⟩
                refine ⟨eT :: β, ⟨⟨⟨by simp [hβ_len], ?_⟩,
                  List.cons_ne_nil _ _, rfl⟩, List.cons_ne_nil _ _, rfl⟩, rfl⟩
                rw [show eT :: β = [eT] ++ β from rfl,
                  (twoWayLadderSub m).toDirectedGraph.toUltragraph.isPath_append_iff]
                refine ⟨(twoWayLadderSub m).toDirectedGraph.toUltragraph.isPath_singleton _,
                  hβ_path, fun _ hne' ↦ ?_⟩
                rw [(twoWayLadderSub m).toDirectedGraph.toUltragraph_source,
                  (twoWayLadderSub m).toDirectedGraph.toUltragraph_range, mem_singleton_iff]
                exact Subtype.ext (by simpa [eT, List.head_eq_getElem_zero] using hβ_src)
              · rintro ⟨α, ⟨⟨⟨hα_len, hα_path⟩, hα_ne, hα_src⟩, _, hα_true⟩, htail⟩
                subst htail
                cases α with
                | nil => exact absurd rfl hα_ne
                | cons e tl =>
                  simp only [List.tail_cons, List.head_cons, List.length_cons,
                    Nat.add_right_cancel_iff] at hα_len hα_true hα_src ⊢
                  have htl_ne : tl ≠ [] := fun h0 ↦ by rw [h0] at hα_len; simp at hα_len; omega
                  have he_eq : e = eT := Subtype.ext (by
                    have heq := twoWayLadderGraph_eq_of_source (e := e.1) hα_src
                    simp only [hα_true, ↓reduceIte] at heq; exact heq)
                  refine ⟨⟨hα_len, (twoWayLadderSub m).toDirectedGraph.toUltragraph_isPath_iff.mpr
                    fun j hj ↦ ?_⟩, htl_ne, ?_⟩
                  · exact ((twoWayLadderSub m).toDirectedGraph.toUltragraph_isPath_iff.mp
                      hα_path) (j + 1) (by simp [hα_len] at hj ⊢; omega)
                  · have hstep :=
                      ((twoWayLadderSub m).toDirectedGraph.toUltragraph_isPath_iff.mp hα_path) 0
                        (Nat.succ_lt_succ (List.length_pos_of_ne_nil htl_ne))
                    have hstep' := congrArg Subtype.val hstep
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ, he_eq, eT,
                      DirectedGraph.Subgraph.toDirectedGraph_source,
                      DirectedGraph.Subgraph.toDirectedGraph_range,
                      twoWayLadderGraph_range_true] at hstep'
                    simpa [List.head_eq_getElem_zero] using hstep'
            · intro α₁ h₁ α₂ h₂ htl
              obtain ⟨⟨⟨_, _⟩, hne1, hs1⟩, _, ht1⟩ := h₁
              obtain ⟨⟨⟨_, _⟩, hne2, hs2⟩, _, ht2⟩ := h₂
              cases α₁ with
              | nil => exact absurd rfl hne1
              | cons e1 tl1 => cases α₂ with
                | nil => exact absurd rfl hne2
                | cons e2 tl2 =>
                  simp only [List.head_cons] at ht1 ht2 hs1 hs2
                  have he1 : e1 = eT := Subtype.ext (by
                    have heq := twoWayLadderGraph_eq_of_source (e := e1.1) hs1
                    simp only [ht1, ↓reduceIte] at heq; exact heq)
                  have he2 : e2 = eT := Subtype.ext (by
                    have heq := twoWayLadderGraph_eq_of_source (e := e2.1) hs2
                    simp only [ht2, ↓reduceIte] at heq; exact heq)
                  simp only [List.tail_cons] at htl; rw [he1, he2, htl]
          rw [heT_bij.1, heT_bij.2.ncard_image]
        · rw [dite_eq_right hle]
          have hemp : PT = ∅ := by
            ext α; simp only [PT, P, mem_empty_iff_false, iff_false, mem_sep_iff]
            rintro ⟨⟨_, ⟨hne, hsrc⟩⟩, _, htrue⟩
            have he := (α.head hne).2
            have heq := twoWayLadderGraph_eq_of_source (e := (α.head hne).1) hsrc
            rw [htrue] at heq; simp only [mem_twoWayLadderSub_edges, heq, ↓reduceIte] at he; omega
          rw [hemp, Set.ncard_empty]
      have hPF_eq : PF.ncard =
          if h : 1 ≤ u.1 then ladderP m k ⟨u.1 - 1, by omega⟩ else 0 := by
        by_cases h1 : 1 ≤ u.1
        · rw [dite_eq_left h1, ← ih ⟨u.1 - 1, by omega⟩]
          let eF : (twoWayLadderSub m).edges :=
            ⟨(false, u.1 - 1), mem_twoWayLadderSub_edges.mpr (by have := u.isLt; omega)⟩
          have heF_bij : P k ⟨u.1 - 1, by omega⟩ =
              List.tail '' PF ∧ Set.InjOn List.tail PF := by
            refine ⟨?_, ?_⟩
            · ext β; constructor
              · intro ⟨⟨hβ_len, hβ_path⟩, hβ_ne, hβ_src⟩
                refine ⟨eF :: β, ⟨⟨⟨by simp [hβ_len], ?_⟩,
                  List.cons_ne_nil _ _, by simp [eF, Nat.sub_add_cancel h1]⟩,
                  List.cons_ne_nil _ _, rfl⟩, rfl⟩
                rw [show eF :: β = [eF] ++ β from rfl,
                  (twoWayLadderSub m).toDirectedGraph.toUltragraph.isPath_append_iff]
                refine ⟨(twoWayLadderSub m).toDirectedGraph.toUltragraph.isPath_singleton _,
                  hβ_path, fun _ hne' ↦ ?_⟩
                rw [(twoWayLadderSub m).toDirectedGraph.toUltragraph_source,
                  (twoWayLadderSub m).toDirectedGraph.toUltragraph_range, mem_singleton_iff]
                exact Subtype.ext (by simpa [eF, List.head_eq_getElem_zero] using hβ_src)
              · rintro ⟨α, ⟨⟨⟨hα_len, hα_path⟩, hα_ne, hα_src⟩, _, hα_false⟩, htail⟩
                subst htail
                cases α with
                | nil => exact absurd rfl hα_ne
                | cons e tl =>
                  simp only [List.tail_cons, List.head_cons, List.length_cons,
                    Nat.add_right_cancel_iff] at hα_len hα_false hα_src ⊢
                  have htl_ne : tl ≠ [] := fun h0 ↦ by rw [h0] at hα_len; simp at hα_len; omega
                  have he_eq : e = eF := Subtype.ext (by
                    have heq := twoWayLadderGraph_eq_of_source (e := e.1) hα_src
                    simp only [hα_false, Bool.false_eq_true, ↓reduceIte] at heq; exact heq)
                  refine ⟨⟨hα_len, (twoWayLadderSub m).toDirectedGraph.toUltragraph_isPath_iff.mpr
                    fun j hj ↦ ?_⟩, htl_ne, ?_⟩
                  · exact ((twoWayLadderSub m).toDirectedGraph.toUltragraph_isPath_iff.mp
                      hα_path) (j + 1) (by simp [hα_len] at hj ⊢; omega)
                  · have hstep :=
                      ((twoWayLadderSub m).toDirectedGraph.toUltragraph_isPath_iff.mp hα_path) 0
                        (Nat.succ_lt_succ (List.length_pos_of_ne_nil htl_ne))
                    have hstep' := congrArg Subtype.val hstep
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ, he_eq, eF,
                      DirectedGraph.Subgraph.toDirectedGraph_source,
                      DirectedGraph.Subgraph.toDirectedGraph_range,
                      twoWayLadderGraph_range_false] at hstep'
                    simpa [List.head_eq_getElem_zero] using hstep'
            · intro α₁ h₁ α₂ h₂ htl
              obtain ⟨⟨⟨_, _⟩, hne1, hs1⟩, _, hf1⟩ := h₁
              obtain ⟨⟨⟨_, _⟩, hne2, hs2⟩, _, hf2⟩ := h₂
              cases α₁ with
              | nil => exact absurd rfl hne1
              | cons e1 tl1 => cases α₂ with
                | nil => exact absurd rfl hne2
                | cons e2 tl2 =>
                  simp only [List.head_cons] at hf1 hf2 hs1 hs2
                  have he1 : e1 = eF := Subtype.ext (by
                    have heq := twoWayLadderGraph_eq_of_source (e := e1.1) hs1
                    simp only [hf1, Bool.false_eq_true, ↓reduceIte] at heq; exact heq)
                  have he2 : e2 = eF := Subtype.ext (by
                    have heq := twoWayLadderGraph_eq_of_source (e := e2.1) hs2
                    simp only [hf2, Bool.false_eq_true, ↓reduceIte] at heq; exact heq)
                  simp only [List.tail_cons] at htl; rw [he1, he2, htl]
          rw [heF_bij.1, heF_bij.2.ncard_image]
        · rw [dite_eq_right h1]
          have hemp : PF = ∅ := by
            ext α; simp only [PF, P, mem_empty_iff_false, iff_false, mem_sep_iff]
            rintro ⟨⟨_, ⟨hne, hsrc⟩⟩, hne', hfalse⟩
            cases h0 : (α.head hne).1 with
            | mk b j =>
              cases b
              · simp only [DirectedGraph.Subgraph.toDirectedGraph_source, h0,
                  twoWayLadderGraph_source_false] at hsrc
                omega
              · have h0' : (α.head hne').1 = (true, j) := h0
                rw [h0'] at hfalse; cases hfalse
          rw [hemp, Set.ncard_empty]
      have hfinT : PT.Finite := (hP_fin (k + 1) u).subset fun _ h ↦ h.1
      have hfinF : PF.Finite := (hP_fin (k + 1) u).subset fun _ h ↦ h.1
      rw [hunion, Set.ncard_union_eq hdisj hfinT hfinF, hPT_eq, hPF_eq]
      rfl
  have hpart_fin : (finite_finitePaths_local (twoWayLadderSub m).toDirectedGraph n).toFinset =
      Finset.univ.biUnion fun u : Fin (m + 1) ↦ (hP_fin n u).toFinset := by
    ext α
    simp only [Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun hα ↦ ?_, fun ⟨_, hu⟩ ↦ hu.1⟩
    have hne : α ≠ [] := fun h0 ↦ by have := hα.1; rw [h0] at this; simp at this; omega
    have hsrc := (twoWayLadderSub m).source_mem (α.head hne).2
    exact ⟨⟨_, Nat.lt_succ_of_le hsrc⟩, hα, hne, rfl⟩
  have hdisj_P : ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint
      fun u ↦ (hP_fin n u).toFinset := fun u₁ _ u₂ _ hne ↦ by
    change Disjoint (hP_fin n u₁).toFinset (hP_fin n u₂).toFinset
    rw [Finset.disjoint_left]; intro α h1 h2
    simp only [Finite.mem_toFinset] at h1 h2
    obtain ⟨_, hs1⟩ := h1.2; obtain ⟨_, hs2⟩ := h2.2
    exact hne (Fin.ext (hs1.symm.trans hs2))
  rw [Set.ncard_eq_toFinset_card _ (finite_finitePaths_local _ n), hpart_fin,
    Finset.card_biUnion hdisj_P]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Set.ncard_eq_toFinset_card _ (hP_fin n u), hcard_P n hn u]

/-- Exact topological entropy of the finite subgraph `twoWayLadderSub m` for `m ≥ 1`:
`ENNReal.ofReal (Real.log (2 * Real.cos (Real.pi / ((m : ℝ) + 2))))`. -/
theorem twoWayLadderSub_subgraphTopologicalEntropy {m : ℕ} (hm : 1 ≤ m) :
    Subgraph.subgraphTopologicalEntropy (twoWayLadderSub m) (twoWayLadderSub_isFinite m) =
      ENNReal.ofReal (Real.log (2 * Real.cos (Real.pi / ((m : ℝ) + 2)))) := by
  let hfin := twoWayLadderSub_isFinite m
  have hcore_eq := twoWayLadderSub_core_eq hm
  rw [Subgraph.subgraphTopologicalEntropy_def, Subgraph.coreShiftMap_def]
  have htop_eq := topologicalEntropy_eq_limsup_finitePaths (Subgraph.core_hasNoSinks _)
    (Subgraph.core_isFinite _ hfin).toDirectedGraph_isFinite
  have hcore_paths : ∀ n : ℕ,
      (finitePaths (Subgraph.core (twoWayLadderSub m)).toDirectedGraph n).ncard =
        (finitePaths (twoWayLadderSub m).toDirectedGraph n).ncard := by
    rw [hcore_eq]; intro _; rfl
  rw [htop_eq]
  simp_rw [hcore_paths]
  let θ : ℝ := Real.pi / ((m : ℝ) + 2)
  let lam : ℝ := 2 * Real.cos θ
  let w : Fin (m + 1) → ℝ := fun u ↦ Real.sin (((u.1 : ℝ) + 1) * θ)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ m + 2)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_le : θ ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm3
  have hθ_lt_half : θ < Real.pi / 2 := hθ_le.trans_lt (by linarith [Real.pi_pos])
  have hcos_ge : 1 / 2 ≤ Real.cos θ := by
    have hcos_mono : Real.cos (Real.pi / 3) ≤ Real.cos θ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hθ_pos.le, hθ_lt_half.le.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_le
    simpa [Real.cos_pi_div_three] using hcos_mono
  have hlam_ge : 1 ≤ lam := by dsimp only [lam]; linarith
  have hw_pos : ∀ u : Fin (m + 1), 0 < w u := fun u ↦ by
    have h1 : 0 < ((u.1 : ℝ) + 1) * θ := by positivity
    have h2 : ((u.1 : ℝ) + 1) * θ < Real.pi := by
      have hu : ((u.1 : ℝ) + 1) < (m : ℝ) + 2 := by exact_mod_cast (by omega : u.1 + 1 < m + 2)
      calc ((u.1 : ℝ) + 1) * θ < ((m : ℝ) + 2) * θ := mul_lt_mul_of_pos_right hu hθ_pos
        _ = Real.pi := by dsimp only [θ]; field_simp
    exact Real.sin_pos_of_pos_of_lt_pi h1 h2
  let T : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun f u ↦
    (if h : u.1 + 1 ≤ m then f ⟨u.1 + 1, by omega⟩ else 0) +
      (if h : 1 ≤ u.1 then f ⟨u.1 - 1, by omega⟩ else 0)
  have hTw : ∀ u : Fin (m + 1), T w u = lam * w u := fun u ↦ by
    dsimp only [T, w]
    have hright : (if h : u.1 + 1 ≤ m then Real.sin (((⟨u.1 + 1, by omega⟩ : Fin (m + 1)).1 : ℝ)
        * θ + θ) else 0) = Real.sin (((u.1 : ℝ) + 1) * θ + θ) := by
      by_cases hle : u.1 + 1 ≤ m
      · rw [dite_eq_left hle]; congr 1; simp only [Nat.cast_add, Nat.cast_one]
      · rw [dite_eq_right hle]
        have hum : u.1 = m := by omega
        rw [hum, show (((m : ℝ) + 1) * θ + θ) = ((m : ℝ) + 2) * θ by ring,
          show ((m : ℝ) + 2) * θ = Real.pi by dsimp only [θ]; field_simp, Real.sin_pi]
    have hleft : (if h : 1 ≤ u.1 then Real.sin (((⟨u.1 - 1, by omega⟩ : Fin (m + 1)).1 : ℝ)
        * θ + θ) else 0) = Real.sin (((u.1 : ℝ) + 1) * θ - θ) := by
      by_cases h1 : 1 ≤ u.1
      · rw [dite_eq_left h1]; congr 1; simp only [Nat.cast_sub h1, Nat.cast_one]; ring
      · rw [dite_eq_right h1]
        have hu0 : u.1 = 0 := by omega
        rw [hu0]; simp
    have hr' : (if h : u.1 + 1 ≤ m then Real.sin ((((⟨u.1 + 1, by omega⟩ : Fin (m + 1)).1 : ℝ)
        + 1) * θ) else 0) = Real.sin (((u.1 : ℝ) + 1) * θ + θ) := by
      simpa only [add_mul, one_mul] using hright
    have hl' : (if h : 1 ≤ u.1 then Real.sin ((((⟨u.1 - 1, by omega⟩ : Fin (m + 1)).1 : ℝ)
        + 1) * θ) else 0) = Real.sin (((u.1 : ℝ) + 1) * θ - θ) := by
      simpa only [add_mul, one_mul] using hleft
    rw [hr', hl', Real.sin_add, Real.sin_sub]
    dsimp only [lam]; ring
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  let c_max : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff _).mpr fun u _ ↦ hw_pos u
  have hc_bnd : ∀ u : Fin (m + 1), c_min ≤ w u ∧ w u ≤ c_max := fun u ↦
    ⟨Finset.inf'_le w (Finset.mem_univ u), Finset.le_sup' w (Finset.mem_univ u)⟩
  have hsand : ∀ n : ℕ, ∀ u : Fin (m + 1),
      c_min * (ladderP m n u : ℝ) ≤ lam ^ n * w u ∧
        lam ^ n * w u ≤ c_max * (ladderP m n u : ℝ) := fun n ↦ by
    induction n with
    | zero =>
      intro u; simp only [pow_zero, one_mul, ladderP, Nat.cast_one, mul_one]; exact hc_bnd u
    | succ n ih =>
      intro u
      have hs1 :
          c_min * ((if h : u.1 + 1 ≤ m then (ladderP m n ⟨u.1 + 1, by omega⟩ : ℝ) else 0) +
            (if h : 1 ≤ u.1 then (ladderP m n ⟨u.1 - 1, by omega⟩ : ℝ) else 0)) ≤
          lam ^ n * T w u := by
        dsimp only [T]; rw [mul_add, mul_add]
        have ht1 : c_min * (if h : u.1 + 1 ≤ m then (ladderP m n ⟨u.1 + 1, by omega⟩ : ℝ) else 0) ≤
            lam ^ n * (if h : u.1 + 1 ≤ m then w ⟨u.1 + 1, by omega⟩ else 0) := by
          split_ifs with h
          · exact (ih ⟨u.1 + 1, by omega⟩).1
          · simp
        have ht2 : c_min * (if h : 1 ≤ u.1 then (ladderP m n ⟨u.1 - 1, by omega⟩ : ℝ) else 0) ≤
            lam ^ n * (if h : 1 ≤ u.1 then w ⟨u.1 - 1, by omega⟩ else 0) := by
          split_ifs with h
          · exact (ih ⟨u.1 - 1, by omega⟩).1
          · simp
        exact add_le_add ht1 ht2
      have hs2 : lam ^ n * T w u ≤
          c_max * ((if h : u.1 + 1 ≤ m then (ladderP m n ⟨u.1 + 1, by omega⟩ : ℝ) else 0) +
            (if h : 1 ≤ u.1 then (ladderP m n ⟨u.1 - 1, by omega⟩ : ℝ) else 0)) := by
        dsimp only [T]
        have ht1 : lam ^ n * (if h : u.1 + 1 ≤ m then w ⟨u.1 + 1, by omega⟩ else 0) ≤
            c_max * (if h : u.1 + 1 ≤ m then (ladderP m n ⟨u.1 + 1, by omega⟩ : ℝ) else 0) := by
          split_ifs with h
          · exact (ih ⟨u.1 + 1, by omega⟩).2
          · simp
        have ht2 : lam ^ n * (if h : 1 ≤ u.1 then w ⟨u.1 - 1, by omega⟩ else 0) ≤
            c_max * (if h : 1 ≤ u.1 then (ladderP m n ⟨u.1 - 1, by omega⟩ : ℝ) else 0) := by
          split_ifs with h
          · exact (ih ⟨u.1 - 1, by omega⟩).2
          · simp
        rw [mul_add, mul_add]; exact add_le_add ht1 ht2
      rw [hTw u, show lam ^ n * (lam * w u) = lam ^ (n + 1) * w u by rw [pow_succ']; ring]
        at hs1 hs2
      have hcast : (ladderP m (n + 1) u : ℝ) =
          (if h : u.1 + 1 ≤ m then (ladderP m n ⟨u.1 + 1, by omega⟩ : ℝ) else 0) +
            (if h : 1 ≤ u.1 then (ladderP m n ⟨u.1 - 1, by omega⟩ : ℝ) else 0) := by
        simp only [ladderP, Nat.cast_add]; split_ifs <;> simp
      rw [hcast]; exact ⟨hs1, hs2⟩
  let W : ℝ := ∑ u : Fin (m + 1), w u
  have hW_pos : 0 < W := Finset.sum_pos (fun u _ ↦ hw_pos u) Finset.univ_nonempty
  have hc_max_pos : 0 < c_max := lt_of_lt_of_le hc_min_pos (hc_bnd 0).1 |>.trans_le (hc_bnd 0).2
  change _ = ENNReal.ofReal (Real.log lam)
  refine limsup_cardLog_div_eq_of_bounds
    (f := fun n ↦ (finitePaths (twoWayLadderSub m).toDirectedGraph n).ncard) (c₂ := W / c_min)
    (div_pos hW_pos hc_max_pos) hlam_ge ?_ ?_
  · intro n hn
    rw [ladderP_sum_eq_ncard hn, Nat.cast_sum]
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ (hsand n u).2
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change lam ^ n * W ≤ c_max * ∑ u : Fin (m + 1), (ladderP m n u : ℝ) at hsum
    rw [mul_comm (lam ^ n) W] at hsum
    exact (div_mul_eq_mul_div _ _ _).trans_le ((div_le_iff₀' hc_max_pos).mpr hsum)
  · intro n hn
    rw [ladderP_sum_eq_ncard hn, Nat.cast_sum]
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ (hsand n u).1
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change c_min * ∑ u : Fin (m + 1), (ladderP m n u : ℝ) ≤ lam ^ n * W at hsum
    rw [mul_comm (lam ^ n) W] at hsum
    exact ((le_div_iff₀' hc_min_pos).mpr hsum).trans_eq (div_mul_eq_mul_div _ _ _).symm

/-- For `m = 1`, `twoWayLadderSub 1` has topological entropy `0 ≠ ENNReal.ofReal (Real.log 2)`. -/
theorem twoWayLadderSub_one_entropy_eq_zero :
    Subgraph.subgraphTopologicalEntropy (twoWayLadderSub 1) (twoWayLadderSub_isFinite 1) = 0 ∧
      Subgraph.subgraphTopologicalEntropy (twoWayLadderSub 1) (twoWayLadderSub_isFinite 1) ≠
        ENNReal.ofReal (Real.log 2) := by
  have h1 : Subgraph.subgraphTopologicalEntropy (twoWayLadderSub 1)
      (twoWayLadderSub_isFinite 1) = 0 := by
    rw [twoWayLadderSub_subgraphTopologicalEntropy (le_rfl : 1 ≤ 1)]
    have hcos : 2 * Real.cos (Real.pi / (((1 : ℕ) : ℝ) + 2)) = 1 := by
      rw [Nat.cast_one, show (1 : ℝ) + 2 = 3 by norm_num, Real.cos_pi_div_three]; norm_num
    rw [hcos, Real.log_one, ENNReal.ofReal_zero]
  refine ⟨h1, ?_⟩
  rw [h1]
  exact ne_of_lt (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two))

private lemma twoWayLadderGraph_subgraph_le_log_two (H : twoWayLadderGraph.Subgraph)
    (hH : H.IsFinite) :
    Subgraph.subgraphTopologicalEntropy H hH ≤ ENNReal.ofReal (Real.log 2) := by
  classical
  let Hc := Subgraph.core H
  have hHc_fin : Hc.IsFinite := Subgraph.core_isFinite H hH
  have hHc_ns : Hc.toDirectedGraph.HasNoSinks := Subgraph.core_hasNoSinks H
  rw [Subgraph.subgraphTopologicalEntropy_def, Subgraph.coreShiftMap_def,
    topologicalEntropy_eq_limsup_finitePaths hHc_ns hHc_fin.toDirectedGraph_isFinite]
  have : Finite Hc.verts := hHc_fin.1.to_subtype
  cases nonempty_fintype Hc.verts
  have : Finite Hc.edges := hHc_fin.2.to_subtype
  have hbound : ∀ n ≥ 1,
      (finitePaths Hc.toDirectedGraph n).ncard ≤ Fintype.card Hc.verts * 2 ^ n := fun n hn ↦ by
    have hp_fin := finite_finitePaths_local Hc.toDirectedGraph n
    have : Finite (finitePaths Hc.toDirectedGraph n) := hp_fin.to_subtype
    cases nonempty_fintype (finitePaths Hc.toDirectedGraph n)
    let enc : finitePaths Hc.toDirectedGraph n → Hc.verts × (Fin n → Bool) := fun α ↦
      (Hc.toDirectedGraph.source (α.1[0]'(α.2.1.symm ▸ hn)),
        fun i ↦ (α.1[i.1]'(α.2.1.symm ▸ i.2)).1.1)
    have hinj : Function.Injective enc := fun α β heq ↦ Subtype.ext <| by
      refine List.ext_getElem (α.2.1.trans β.2.1.symm) fun j hj1 hj2 ↦ ?_
      have hj : j < n := α.2.1 ▸ hj1
      have hbool : ∀ k (hk : k < n),
          (α.1[k]'(α.2.1.symm ▸ hk)).1.1 = (β.1[k]'(β.2.1.symm ▸ hk)).1.1 := fun k hk ↦
        congrFun (congrArg Prod.snd heq) ⟨k, hk⟩
      have hstep : ∀ k (hk : k < n),
          α.1[k]'(α.2.1.symm ▸ hk) = β.1[k]'(β.2.1.symm ▸ hk) := fun k ↦ by
        induction k with
        | zero =>
          intro hk0
          have hs_eq : twoWayLadderGraph.source (α.1[0]'(α.2.1.symm ▸ hk0)).1 =
              twoWayLadderGraph.source (β.1[0]'(β.2.1.symm ▸ hk0)).1 :=
            congrArg Subtype.val (congrArg Prod.fst heq)
          apply Subtype.ext
          rw [twoWayLadderGraph_eq_of_source (e := (α.1[0]'(α.2.1.symm ▸ hk0)).1) rfl,
            twoWayLadderGraph_eq_of_source (e := (β.1[0]'(β.2.1.symm ▸ hk0)).1) hs_eq.symm,
            hbool 0 hk0]
        | succ k ih =>
          intro hk1
          have hprev := ih (Nat.lt_of_succ_lt hk1)
          have hpa := (Hc.toDirectedGraph.toUltragraph_isPath_iff.mp α.2.2) k (by rw [α.2.1]; omega)
          have hpb := (Hc.toDirectedGraph.toUltragraph_isPath_iff.mp β.2.2) k (by rw [β.2.1]; omega)
          have hs_eq : twoWayLadderGraph.source (α.1[k + 1]'(α.2.1.symm ▸ hk1)).1 =
              twoWayLadderGraph.source (β.1[k + 1]'(β.2.1.symm ▸ hk1)).1 := by
            have ha := congrArg Subtype.val hpa
            have hb := congrArg Subtype.val hpb
            have hr := congrArg (fun e : Hc.edges ↦ twoWayLadderGraph.range e.1) hprev
            exact ha.trans (hr.trans hb.symm)
          apply Subtype.ext
          rw [twoWayLadderGraph_eq_of_source (e := (α.1[k + 1]'(α.2.1.symm ▸ hk1)).1) rfl,
            twoWayLadderGraph_eq_of_source (e := (β.1[k + 1]'(β.2.1.symm ▸ hk1)).1) hs_eq.symm,
            hbool (k + 1) hk1]
      exact hstep j hj
    calc (finitePaths Hc.toDirectedGraph n).ncard
        = Fintype.card (finitePaths Hc.toDirectedGraph n) := (Set.fintypeCard_eq_ncard _).symm
      _ ≤ Fintype.card (Hc.verts × (Fin n → Bool)) := Fintype.card_le_of_injective enc hinj
      _ = Fintype.card Hc.verts * 2 ^ n := by simp
  have hc' : cardLog (Fintype.card Hc.verts : ℕ∞) ≠ ⊤ := by
    rw [cardLog_coe]; exact ENNReal.ofReal_ne_top
  have hconst0 : Filter.limsup (fun n : ℕ ↦
      cardLog (Fintype.card Hc.verts : ℕ∞) / (n : ℝ≥0∞)) atTop = 0 :=
    (by simpa only [div_eq_mul_inv, mul_zero] using
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hc') :
      Tendsto (fun n : ℕ ↦ cardLog (Fintype.card Hc.verts : ℕ∞) / (n : ℝ≥0∞))
        atTop (𝓝 0)).limsup_eq
  calc Filter.limsup
        (fun n : ℕ ↦ cardLog ((finitePaths Hc.toDirectedGraph n).ncard : ℕ∞) / (n : ℝ≥0∞)) atTop
      ≤ Filter.limsup (fun n : ℕ ↦
          cardLog (Fintype.card Hc.verts : ℕ∞) / (n : ℝ≥0∞) + ENNReal.ofReal (Real.log 2))
          atTop := by
        refine Filter.limsup_le_limsup ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hm := (cardLog_mono (by exact_mod_cast hbound n hn :
          ((finitePaths Hc.toDirectedGraph n).ncard : ℕ∞) ≤
            (Fintype.card Hc.verts : ℕ∞) * ((2 ^ n : ℕ) : ℕ∞))).trans (cardLog_mul_le _ _)
        rw [cardLog_coe (2 ^ n), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
          ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast n] at hm
        refine (ENNReal.div_le_div_right hm _).trans_eq ?_
        rw [ENNReal.add_div, mul_comm (n : ℝ≥0∞), mul_div_assoc,
          ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _), mul_one]
    _ = ENNReal.ofReal (Real.log 2) := by
        have ht0 : Tendsto (fun n : ℕ ↦ cardLog (Fintype.card Hc.verts : ℕ∞) / (n : ℝ≥0∞))
            atTop (𝓝 0) := by
          simpa only [div_eq_mul_inv, mul_zero] using
            ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hc')
        have ht := ht0.add (tendsto_const_nhds (x := ENNReal.ofReal (Real.log 2)))
        rw [zero_add] at ht
        exact ht.limsup_eq

/-- For the two-way infinite ladder graph `twoWayLadderGraph` and every edge numbering `h`, the
open-cover topological entropy, ultragraph metric entropy, Bowen–Gurevich metric entropy, and
finite-subgraph supremum all equal `ENNReal.ofReal (Real.log 2)`. -/
theorem twoWayLadderGraph_entropy_eq_log_two (h : Bool × ℕ ↪ ℕ+) :
    DR.topologicalEntropy
        (shiftDeaconuRenaultMap twoWayLadderGraph twoWayLadderGraph_hasNoSinks
          twoWayLadderGraph_isLocallyFinite.isRowFinite) = ENNReal.ofReal (Real.log 2) ∧
      gurevichMetricEntropy twoWayLadderGraph twoWayLadderGraph_hasNoSinks
          twoWayLadderGraph_isLocallyFinite.isRowFinite h = ENNReal.ofReal (Real.log 2) ∧
      UltragraphShift.topologicalEntropy twoWayLadderGraph.toUltragraph
          (twoWayLadderGraph.hasNoSinks_iff_toUltragraph.mp twoWayLadderGraph_hasNoSinks)
          (satisfiesRFUM_of_isRowFinite twoWayLadderGraph_isLocallyFinite.isRowFinite) =
        ENNReal.ofReal (Real.log 2) ∧
      UltragraphShift.metricEntropy twoWayLadderGraph.toUltragraph
          (twoWayLadderGraph.hasNoSinks_iff_toUltragraph.mp twoWayLadderGraph_hasNoSinks)
          (satisfiesRFUM_of_isRowFinite twoWayLadderGraph_isLocallyFinite.isRowFinite) =
        ENNReal.ofReal (Real.log 2) := by
  let S := shiftDeaconuRenaultMap twoWayLadderGraph twoWayLadderGraph_hasNoSinks
    twoWayLadderGraph_isLocallyFinite.isRowFinite
  let hSup := ⨆ (H : twoWayLadderGraph.Subgraph) (hH : H.IsFinite),
    Subgraph.subgraphTopologicalEntropy H hH
  have hSup_le : hSup ≤ ENNReal.ofReal (Real.log 2) :=
    iSup₂_le fun H hH ↦ twoWayLadderGraph_subgraph_le_log_two H hH
  have hSup_ge : ENNReal.ofReal (Real.log 2) ≤ hSup := by
    have hdiv : Tendsto (fun m : ℕ ↦ Real.pi / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcos : Tendsto (fun m : ℕ ↦ 2 * Real.cos (Real.pi / ((m : ℝ) + 2))) atTop
        (𝓝 (2 * Real.cos 0)) :=
      tendsto_const_nhds.mul (Real.continuous_cos.continuousAt.tendsto.comp hdiv)
    rw [Real.cos_zero, mul_one] at hcos
    have hlog : Tendsto (fun m : ℕ ↦ Real.log (2 * Real.cos (Real.pi / ((m : ℝ) + 2)))) atTop
        (𝓝 (Real.log 2)) := (Real.continuousAt_log (by norm_num)).tendsto.comp hcos
    have henn := ENNReal.tendsto_ofReal hlog
    refine le_of_tendsto henn ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [← twoWayLadderSub_subgraphTopologicalEntropy hm]
    exact le_iSup₂_of_le (twoWayLadderSub m) (twoWayLadderSub_isFinite m) le_rfl
  have hSup_eq : hSup = ENNReal.ofReal (Real.log 2) := le_antisymm hSup_le hSup_ge
  have hgur := gurevichMetricEntropy_eq_iSup_subgraph twoWayLadderGraph_hasNoSinks
    twoWayLadderGraph_isLocallyFinite.isRowFinite h
  have hand := andorinha_topologicalEntropy_eq_metricEntropy_of_isLocallyFinite
    twoWayLadderGraph_hasNoSinks twoWayLadderGraph_isLocallyFinite
  have htop_eq : DR.topologicalEntropy S = ENNReal.ofReal (Real.log 2) :=
    hgur.1.trans (hgur.2.trans hSup_eq)
  have hgur_eq : gurevichMetricEntropy twoWayLadderGraph twoWayLadderGraph_hasNoSinks
      twoWayLadderGraph_isLocallyFinite.isRowFinite h = ENNReal.ofReal (Real.log 2) :=
    hgur.2.trans hSup_eq
  have hutop_eq : UltragraphShift.topologicalEntropy twoWayLadderGraph.toUltragraph
      (twoWayLadderGraph.hasNoSinks_iff_toUltragraph.mp twoWayLadderGraph_hasNoSinks)
      (satisfiesRFUM_of_isRowFinite twoWayLadderGraph_isLocallyFinite.isRowFinite) =
      ENNReal.ofReal (Real.log 2) := by
    rw [UltragraphShift.topologicalEntropy_def,
      ← shiftDeaconuRenaultMap_def twoWayLadderGraph twoWayLadderGraph_hasNoSinks
        twoWayLadderGraph_isLocallyFinite.isRowFinite]
    exact htop_eq
  exact ⟨htop_eq, hgur_eq, hutop_eq, hand.symm.trans hutop_eq⟩

end TwoWayLadder

/-! ### 3. Three-Petal Rose and Disjoint Union Graph (Example 7.24) -/

section RoseAndUnion

/-- The `3`-petal rose directed graph on a single vertex `()` and edge alphabet `Fin 3`. -/
def rose3Graph : DirectedGraph Unit (Fin 3) where
  source _ := ()
  range _ := ()

/-- `rose3Graph` has no sinks. -/
theorem rose3Graph_hasNoSinks : rose3Graph.HasNoSinks := fun () ↦ ⟨0, rfl⟩

/-- `rose3Graph` is finite (hence locally finite and row-finite). -/
theorem rose3Graph_isFinite : rose3Graph.IsFinite := ⟨inferInstance, inferInstance⟩

/-- The topological, ultragraph metric, and Gurevich metric entropies of `rose3Graph` equal
`ENNReal.ofReal (Real.log 3)`. -/
theorem rose3Graph_entropy_eq_log_three (h : Fin 3 ↪ ℕ+) :
    DR.topologicalEntropy
        (shiftDeaconuRenaultMap rose3Graph rose3Graph_hasNoSinks
          rose3Graph_isFinite.isRowFinite) = ENNReal.ofReal (Real.log 3) ∧
      gurevichMetricEntropy rose3Graph rose3Graph_hasNoSinks
          rose3Graph_isFinite.isRowFinite h = ENNReal.ofReal (Real.log 3) := by
  have hncard : ∀ n : ℕ, (finitePaths rose3Graph n).ncard = 3 ^ n := fun n ↦ by
    have hall : finitePaths rose3Graph n = {α : List (Fin 3) | α.length = n} := by
      ext α; simp only [mem_finitePaths_iff, mem_ofPred_eq, and_iff_left_iff_imp]
      intro _; rw [rose3Graph.toUltragraph_isPath_iff]; intro _ _; rfl
    rw [hall]
    have hbij : {α : List (Fin 3) | α.length = n} =
        Set.range (List.ofFn : (Fin n → Fin 3) → _) := by
      ext α; simp only [mem_ofPred_eq, mem_range]
      exact ⟨fun hlen ↦ ⟨fun i ↦ α[i.1]'(hlen ▸ i.2), List.ext_getElem (by simp [hlen])
        fun _ _ _ ↦ by simp⟩, fun ⟨f, hf⟩ ↦ by rw [← hf]; simp⟩
    have hinj : Function.Injective (List.ofFn : (Fin n → Fin 3) → List (Fin 3)) :=
      fun f g hfg ↦ funext fun i ↦ by
        have := congrArg (fun l : List (Fin 3) ↦ l[i.1]?) hfg; simpa using this
    rw [hbij, ← Set.image_univ, hinj.injOn.ncard_image, Set.ncard_univ, Nat.card_fun]
    simp only [Nat.card_fin]
  have htop : DR.topologicalEntropy
      (shiftDeaconuRenaultMap rose3Graph rose3Graph_hasNoSinks
        rose3Graph_isFinite.isRowFinite) = ENNReal.ofReal (Real.log 3) := by
    rw [shiftDeaconuRenaultMap_def,
      topologicalEntropy_eq_limsup_finitePaths rose3Graph_hasNoSinks rose3Graph_isFinite]
    simp_rw [hncard]
    exact limsup_cardLog_div_eq_of_bounds (f := fun n ↦ (3 : ℕ) ^ n) (c₂ := (1 : ℝ)) zero_lt_one
      (by norm_num : (1 : ℝ) ≤ 3) (fun n _ ↦ by simp) (fun n _ ↦ by simp)
  have hgur := gurevichMetricEntropy_eq_iSup_subgraph rose3Graph_hasNoSinks
    rose3Graph_isFinite.isRowFinite h
  exact ⟨htop, hgur.1.symm.trans htop⟩

/-- The disjoint union directed graph of `twoWayLadderGraph` and `rose3Graph`. -/
def ladderDisjointRose : DirectedGraph (ℕ ⊕ Unit) ((Bool × ℕ) ⊕ Fin 3) where
  source := Sum.map twoWayLadderGraph.source rose3Graph.source
  range := Sum.map twoWayLadderGraph.range rose3Graph.range

@[simp, grind =] theorem ladderDisjointRose_source_inl (e : Bool × ℕ) :
    ladderDisjointRose.source (Sum.inl e) = Sum.inl (twoWayLadderGraph.source e) := rfl
@[simp, grind =] theorem ladderDisjointRose_source_inr (e : Fin 3) :
    ladderDisjointRose.source (Sum.inr e) = Sum.inr (rose3Graph.source e) := rfl
@[simp, grind =] theorem ladderDisjointRose_range_inl (e : Bool × ℕ) :
    ladderDisjointRose.range (Sum.inl e) = Sum.inl (twoWayLadderGraph.range e) := rfl
@[simp, grind =] theorem ladderDisjointRose_range_inr (e : Fin 3) :
    ladderDisjointRose.range (Sum.inr e) = Sum.inr (rose3Graph.range e) := rfl

/-- `ladderDisjointRose` has no sinks. -/
theorem ladderDisjointRose_hasNoSinks : ladderDisjointRose.HasNoSinks := by
  rintro (v | ⟨⟩)
  · obtain ⟨e, he⟩ := twoWayLadderGraph_hasNoSinks v
    exact ⟨Sum.inl e, by simp [he]⟩
  · obtain ⟨e, he⟩ := rose3Graph_hasNoSinks ()
    exact ⟨Sum.inr e, by simp [he]⟩

/-- `ladderDisjointRose` is locally finite (hence row-finite). -/
theorem ladderDisjointRose_isLocallyFinite : ladderDisjointRose.IsLocallyFinite := by
  refine ⟨?_, ?_⟩
  · rintro (v | ⟨⟩)
    · refine ((twoWayLadderGraph_isLocallyFinite.1 v).image Sum.inl).subset fun e he ↦ ?_
      rcases e with e | e
      · exact ⟨e, by simpa using he, rfl⟩
      · simp at he
    · refine ((rose3Graph_isFinite.isLocallyFinite.1 ()).image Sum.inr).subset fun e he ↦ ?_
      rcases e with e | e
      · simp at he
      · exact ⟨e, by simp, rfl⟩
  · rintro (v | ⟨⟩)
    · refine ((twoWayLadderGraph_isLocallyFinite.2 v).image Sum.inl).subset fun e he ↦ ?_
      rcases e with e | e
      · exact ⟨e, by simpa using he, rfl⟩
      · simp at he
    · refine ((rose3Graph_isFinite.isLocallyFinite.2 ()).image Sum.inr).subset fun e he ↦ ?_
      rcases e with e | e
      · simp at he
      · exact ⟨e, by simp, rfl⟩

private lemma ladderDisjointRose_edgeAt_isLeft_iff
    (y : ladderDisjointRose.toUltragraph.ShiftPoint) (n : ℕ) :
    (ladderDisjointRose.edgeAt ladderDisjointRose_isLocallyFinite.isRowFinite y n).isLeft =
      (ladderDisjointRose.edgeAt ladderDisjointRose_isLocallyFinite.isRowFinite y 0).isLeft := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep := ladderDisjointRose.edgeAt_step ladderDisjointRose_isLocallyFinite.isRowFinite y n
    rw [← ih]
    cases hn : ladderDisjointRose.edgeAt ladderDisjointRose_isLocallyFinite.isRowFinite y n <;>
      cases hn1 :
        ladderDisjointRose.edgeAt ladderDisjointRose_isLocallyFinite.isRowFinite y (n + 1) <;>
      rw [hn, hn1] at hstep <;> simp at hstep ⊢

/-- For the disjoint union `ladderDisjointRose` of the two-way ladder and the 3-petal rose, the
open-cover topological entropy, ultragraph metric entropy, and Bowen–Gurevich metric entropy (for
every edge numbering `h`) all equal `ENNReal.ofReal (Real.log 3)`. -/
theorem ladderDisjointRose_entropy_eq_log_three (h : ((Bool × ℕ) ⊕ Fin 3) ↪ ℕ+) :
    DR.topologicalEntropy
        (shiftDeaconuRenaultMap ladderDisjointRose ladderDisjointRose_hasNoSinks
          ladderDisjointRose_isLocallyFinite.isRowFinite) = ENNReal.ofReal (Real.log 3) ∧
      gurevichMetricEntropy ladderDisjointRose ladderDisjointRose_hasNoSinks
          ladderDisjointRose_isLocallyFinite.isRowFinite h = ENNReal.ofReal (Real.log 3) ∧
      UltragraphShift.topologicalEntropy ladderDisjointRose.toUltragraph
          (ladderDisjointRose.hasNoSinks_iff_toUltragraph.mp ladderDisjointRose_hasNoSinks)
          (satisfiesRFUM_of_isRowFinite ladderDisjointRose_isLocallyFinite.isRowFinite) =
        ENNReal.ofReal (Real.log 3) ∧
      UltragraphShift.metricEntropy ladderDisjointRose.toUltragraph
          (ladderDisjointRose.hasNoSinks_iff_toUltragraph.mp ladderDisjointRose_hasNoSinks)
          (satisfiesRFUM_of_isRowFinite ladderDisjointRose_isLocallyFinite.isRowFinite) =
        ENNReal.ofReal (Real.log 3) := by
  let hrf := ladderDisjointRose_isLocallyFinite.isRowFinite
  let hrfL := twoWayLadderGraph_isLocallyFinite.isRowFinite
  let hrfR := rose3Graph_isFinite.isRowFinite
  let _ : MetricSpace ladderDisjointRose.toUltragraph.ShiftPoint :=
    ladderDisjointRose.gurevichMetricSpace hrf h
  let S := shiftDeaconuRenaultMap ladderDisjointRose ladderDisjointRose_hasNoSinks hrf
  let Y : Bool → Set ladderDisjointRose.toUltragraph.ShiftPoint
    | true => {y | (ladderDisjointRose.edgeAt hrf y 0).isLeft = true}
    | false => {y | (ladderDisjointRose.edgeAt hrf y 0).isLeft = false}
  have hopen : ∀ b : Bool, IsOpen (Y b) := fun b ↦ by
    cases b
    · have heq : Y false = ⋃ e : Fin 3, ladderDisjointRose.edgeCylinder [Sum.inr e] := by
        ext y; simp only [Y, mem_ofPred_eq, mem_iUnion, mem_edgeCylinder, List.length_singleton]
        constructor
        · intro hy
          cases h0 : ladderDisjointRose.edgeAt hrf y 0 with
          | inl e => rw [h0] at hy; simp at hy
          | inr e =>
            refine ⟨e, ?_⟩
            rw [ladderDisjointRose.prefixList_eq_ofFn_edgeAt hrf y 1]
            exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [h0]
        · rintro ⟨e, he⟩
          have h0 := congrArg (fun l : List ((Bool × ℕ) ⊕ Fin 3) ↦ l[0]?) he
          rw [ladderDisjointRose.prefixList_eq_ofFn_edgeAt hrf y 1] at h0
          simp only [List.getElem?_ofFn, Nat.lt_one_iff, ↓reduceDIte,
            List.getElem?_cons_zero, Option.some.injEq] at h0
          rw [h0]; rfl
      rw [heq]; exact isOpen_iUnion fun e ↦ ladderDisjointRose.isOpen_edgeCylinder _
    · have heq : Y true = ⋃ e : Bool × ℕ, ladderDisjointRose.edgeCylinder [Sum.inl e] := by
        ext y; simp only [Y, mem_ofPred_eq, mem_iUnion, mem_edgeCylinder, List.length_singleton]
        constructor
        · intro hy
          cases h0 : ladderDisjointRose.edgeAt hrf y 0 with
          | inl e =>
            refine ⟨e, ?_⟩
            rw [ladderDisjointRose.prefixList_eq_ofFn_edgeAt hrf y 1]
            exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [h0]
          | inr e => rw [h0] at hy; simp at hy
        · rintro ⟨e, he⟩
          have h0 := congrArg (fun l : List ((Bool × ℕ) ⊕ Fin 3) ↦ l[0]?) he
          rw [ladderDisjointRose.prefixList_eq_ofFn_edgeAt hrf y 1] at h0
          simp only [List.getElem?_ofFn, Nat.lt_one_iff, ↓reduceDIte,
            List.getElem?_cons_zero, Option.some.injEq] at h0
          rw [h0]; rfl
      rw [heq]; exact isOpen_iUnion fun e ↦ ladderDisjointRose.isOpen_edgeCylinder _
  have hdisj : Pairwise (Disjoint on Y) := fun b₁ b₂ hne ↦ by
    change Disjoint (Y b₁) (Y b₂)
    rw [Set.disjoint_iff]; intro y ⟨h1, h2⟩
    cases b₁ <;> cases b₂ <;> simp only [Y, mem_ofPred_eq] at h1 h2
    · exact hne rfl
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · exact hne rfl
  have hinv : ∀ b : Bool, S.IsInvariant (Y b) := fun b ↦
    DeaconuRenaultMap.isInvariant_iff.mpr fun y _ hy ↦ by
      have h0 := ladderDisjointRose_edgeAt_isLeft_iff y 1
      have hsh : ladderDisjointRose.edgeAt hrf (ladderDisjointRose.toUltragraph.shiftFun y) 0 =
          ladderDisjointRose.edgeAt hrf y 1 := by
        simpa using edgeAt_iterate_shiftFun ladderDisjointRose hrf 1 y 0
      cases b
      · change
          (ladderDisjointRose.edgeAt hrf (ladderDisjointRose.toUltragraph.shiftFun y) 0).isLeft =
            false
        change (ladderDisjointRose.edgeAt hrf y 0).isLeft = false at hy
        rw [hsh, h0, hy]
      · change
          (ladderDisjointRose.edgeAt hrf (ladderDisjointRose.toUltragraph.shiftFun y) 0).isLeft =
            true
        change (ladderDisjointRose.edgeAt hrf y 0).isLeft = true at hy
        rw [hsh, h0, hy]
  have hcover : ⋃ b : Bool, Y b = Set.univ := by
    ext y; simp only [mem_iUnion, mem_univ, iff_true]
    cases h0 : ladderDisjointRose.edgeAt hrf y 0
    · exact ⟨true, by simp [Y, h0]⟩
    · exact ⟨false, by simp [Y, h0]⟩
  let hL : Bool × ℕ ↪ ℕ+ := Function.Embedding.inl.trans h
  let hR : Fin 3 ↪ ℕ+ := Function.Embedding.inr.trans h
  have hL_ent : DR.metricEntropy (S.restrict (hopen true) (hinv true)) =
      ENNReal.ofReal (Real.log 2) := by
    let SL := shiftDeaconuRenaultMap twoWayLadderGraph twoWayLadderGraph_hasNoSinks hrfL
    let toL : twoWayLadderGraph.toUltragraph.ShiftPoint → Y true := fun x ↦
      ⟨.inf ⟨fun n ↦ Sum.inl (twoWayLadderGraph.edgeAt hrfL x n), fun n ↦ by
        rw [ladderDisjointRose.toUltragraph_source, ladderDisjointRose.toUltragraph_range,
          mem_singleton_iff]
        exact congrArg Sum.inl (twoWayLadderGraph.edgeAt_step hrfL x n)⟩, rfl⟩
    let ofL : Y true → twoWayLadderGraph.toUltragraph.ShiftPoint := fun y ↦
      .inf ⟨fun n ↦ match ladderDisjointRose.edgeAt hrf y.1 n with
        | Sum.inl e => e
        | Sum.inr _ => (true, 0), fun n ↦ by
          have hy0 : (ladderDisjointRose.edgeAt hrf y.1 0).isLeft = true := y.2
          have hstep := ladderDisjointRose.edgeAt_step hrf y.1 n
          have hn1 := ladderDisjointRose_edgeAt_isLeft_iff y.1 (n + 1)
          have hnn := ladderDisjointRose_edgeAt_isLeft_iff y.1 n
          rw [hy0] at hn1 hnn
          cases ha : ladderDisjointRose.edgeAt hrf y.1 n with
          | inr _ => rw [ha] at hnn; simp at hnn
          | inl ea => cases hb : ladderDisjointRose.edgeAt hrf y.1 (n + 1) with
            | inr _ => rw [hb] at hn1; simp at hn1
            | inl eb =>
              dsimp only
              rw [ha, hb] at hstep ⊢
              simpa [twoWayLadderGraph.toUltragraph_source, twoWayLadderGraph.toUltragraph_range]
                using Sum.inl.inj hstep⟩
    have hleft_inv : ∀ x, ofL (toL x) = x := fun x ↦
      twoWayLadderGraph.edgeAt_ext hrfL fun n ↦ rfl
    have hright_inv : ∀ y, toL (ofL y) = y := fun ⟨y, hy⟩ ↦ Subtype.ext <|
      ladderDisjointRose.edgeAt_ext hrf fun n ↦ by
        have hnn := ladderDisjointRose_edgeAt_isLeft_iff y n
        rw [(show (ladderDisjointRose.edgeAt hrf y 0).isLeft = true from hy)] at hnn
        dsimp only [toL, ofL]
        simp only [edgeAt_inf]
        cases ha : ladderDisjointRose.edgeAt hrf y n with
        | inr _ => rw [ha] at hnn; simp at hnn
        | inl ea => rfl
    have hdist_eq : ∀ x₁ x₂ : twoWayLadderGraph.toUltragraph.ShiftPoint,
        @dist (Y true) inferInstance (toL x₁) (toL x₂) =
          @dist _ (twoWayLadderGraph.gurevichMetricSpace hrfL hL).toDist x₁ x₂ := fun x₁ x₂ ↦ by
      change ladderDisjointRose.gurevichDist hrf h (toL x₁).1 (toL x₂).1 =
        twoWayLadderGraph.gurevichDist hrfL hL x₁ x₂
      rw [gurevichDist_def, gurevichDist_def]; rfl
    have hdist_inv : ∀ y₁ y₂ : Y true,
        @dist _ (twoWayLadderGraph.gurevichMetricSpace hrfL hL).toDist (ofL y₁) (ofL y₂) =
          @dist (Y true) inferInstance y₁ y₂ := fun y₁ y₂ ↦ by
      simpa only [hright_inv] using (hdist_eq (ofL y₁) (ofL y₂)).symm
    have huc1 : @UniformContinuous _ _
        (twoWayLadderGraph.gurevichMetricSpace hrfL hL).toUniformSpace inferInstance toL :=
      (@Metric.uniformContinuous_iff _ _
        (twoWayLadderGraph.gurevichMetricSpace hrfL hL).toPseudoMetricSpace inferInstance toL).mpr
        fun ε hε ↦ ⟨ε, hε, by intro _ _ hlt; simpa only [hdist_eq] using hlt⟩
    have huc2 : @UniformContinuous _ _ inferInstance
        (twoWayLadderGraph.gurevichMetricSpace hrfL hL).toUniformSpace ofL :=
      (@Metric.uniformContinuous_iff _ _ inferInstance
        (twoWayLadderGraph.gurevichMetricSpace hrfL hL).toPseudoMetricSpace ofL).mpr
        fun ε hε ↦ ⟨ε, hε, by intro _ _ hlt; simpa only [hdist_inv] using hlt⟩
    let φ : @Homeomorph twoWayLadderGraph.toUltragraph.ShiftPoint (Y true)
        twoWayLadderGraph.toUltragraph.instTopologicalSpaceShiftPoint inferInstance :=
      { toFun := toL, invFun := ofL, left_inv := hleft_inv, right_inv := hright_inv
        continuous_toFun := @UniformContinuous.continuous _ _
          (twoWayLadderGraph.gurevichMetricSpace hrfL hL).toUniformSpace inferInstance toL huc1
        continuous_invFun := @UniformContinuous.continuous _ _ inferInstance
          (twoWayLadderGraph.gurevichMetricSpace hrfL hL).toUniformSpace ofL huc2 }
    have hcomm : ∀ x,
        (S.restrict (hopen true) (hinv true)).toFun (φ x) = φ (SL.toFun x) := fun x ↦
      Subtype.ext <| by
        rw [S.restrict_toFun_of_mem (hopen true) (hinv true)
          (by rw [shiftDeaconuRenaultMap_dom_eq_univ]; trivial)]
        refine ladderDisjointRose.edgeAt_ext hrf fun n ↦ ?_
        have hl : ladderDisjointRose.edgeAt hrf (S.toFun (φ x).1) n =
            Sum.inl (twoWayLadderGraph.edgeAt hrfL x (n + 1)) := by
          change ladderDisjointRose.edgeAt hrf
              (ladderDisjointRose.toUltragraph.shiftFun^[1] (toL x).1) n = _
          rw [edgeAt_iterate_shiftFun ladderDisjointRose hrf 1 (toL x).1 n]; rfl
        have hr : ladderDisjointRose.edgeAt hrf (φ (SL.toFun x)).1 n =
            Sum.inl (twoWayLadderGraph.edgeAt hrfL x (n + 1)) := by
          change Sum.inl (twoWayLadderGraph.edgeAt hrfL
              (twoWayLadderGraph.toUltragraph.shiftFun^[1] x) n) = _
          rw [edgeAt_iterate_shiftFun twoWayLadderGraph hrfL 1 x n]
        exact hl.trans hr.symm
    have hconj : IsConjugacy SL (S.restrict (hopen true) (hinv true)) φ :=
      ⟨fun x _ ↦ ⟨(S.mem_restrict_dom (hopen true) (hinv true)).mpr
          (by rw [shiftDeaconuRenaultMap_dom_eq_univ]; trivial), hcomm x⟩,
        fun y _ ↦ ⟨by rw [shiftDeaconuRenaultMap_dom_eq_univ]; trivial, by
          calc SL.toFun (φ.symm y)
              = φ.symm (φ (SL.toFun (φ.symm y))) := (φ.symm_apply_apply _).symm
            _ = φ.symm ((S.restrict (hopen true) (hinv true)).toFun (φ (φ.symm y))) := by
                rw [← hcomm]
            _ = φ.symm ((S.restrict (hopen true) (hinv true)).toFun y) := by
                rw [φ.apply_symm_apply]⟩⟩
    have heq := @DR.metricEntropy_eq_of_uniformConjugacy _ _
      (twoWayLadderGraph.gurevichMetricSpace hrfL hL) inferInstance
      SL (S.restrict (hopen true) (hinv true)) φ hconj huc1 huc2
    rw [← heq]
    exact (twoWayLadderGraph_entropy_eq_log_two hL).2.1
  have hR_ent : DR.metricEntropy (S.restrict (hopen false) (hinv false)) =
      ENNReal.ofReal (Real.log 3) := by
    let SR := shiftDeaconuRenaultMap rose3Graph rose3Graph_hasNoSinks hrfR
    let toR : rose3Graph.toUltragraph.ShiftPoint → Y false := fun x ↦
      ⟨.inf ⟨fun n ↦ Sum.inr (rose3Graph.edgeAt hrfR x n), fun n ↦ by
        rw [ladderDisjointRose.toUltragraph_source, ladderDisjointRose.toUltragraph_range,
          mem_singleton_iff]
        exact congrArg Sum.inr (rose3Graph.edgeAt_step hrfR x n)⟩, rfl⟩
    let ofR : Y false → rose3Graph.toUltragraph.ShiftPoint := fun y ↦
      .inf ⟨fun n ↦ match ladderDisjointRose.edgeAt hrf y.1 n with
        | Sum.inr e => e
        | Sum.inl _ => 0, fun n ↦ by
          rw [rose3Graph.toUltragraph_source, rose3Graph.toUltragraph_range, mem_singleton_iff]⟩
    have hleft_inv : ∀ x, ofR (toR x) = x := fun x ↦ rose3Graph.edgeAt_ext hrfR fun n ↦ rfl
    have hright_inv : ∀ y, toR (ofR y) = y := fun ⟨y, hy⟩ ↦ Subtype.ext <|
      ladderDisjointRose.edgeAt_ext hrf fun n ↦ by
        have hnn := ladderDisjointRose_edgeAt_isLeft_iff y n
        rw [(show (ladderDisjointRose.edgeAt hrf y 0).isLeft = false from hy)] at hnn
        dsimp only [toR, ofR]
        simp only [edgeAt_inf]
        cases ha : ladderDisjointRose.edgeAt hrf y n with
        | inl _ => rw [ha] at hnn; simp at hnn
        | inr ea => rfl
    have hdist_eq : ∀ x₁ x₂ : rose3Graph.toUltragraph.ShiftPoint,
        @dist (Y false) inferInstance (toR x₁) (toR x₂) =
          @dist _ (rose3Graph.gurevichMetricSpace hrfR hR).toDist x₁ x₂ := fun x₁ x₂ ↦ by
      change ladderDisjointRose.gurevichDist hrf h (toR x₁).1 (toR x₂).1 =
        rose3Graph.gurevichDist hrfR hR x₁ x₂
      rw [gurevichDist_def, gurevichDist_def]; rfl
    have hdist_inv : ∀ y₁ y₂ : Y false,
        @dist _ (rose3Graph.gurevichMetricSpace hrfR hR).toDist (ofR y₁) (ofR y₂) =
          @dist (Y false) inferInstance y₁ y₂ := fun y₁ y₂ ↦ by
      simpa only [hright_inv] using (hdist_eq (ofR y₁) (ofR y₂)).symm
    have huc1 : @UniformContinuous _ _
        (rose3Graph.gurevichMetricSpace hrfR hR).toUniformSpace inferInstance toR :=
      (@Metric.uniformContinuous_iff _ _
        (rose3Graph.gurevichMetricSpace hrfR hR).toPseudoMetricSpace inferInstance toR).mpr
        fun ε hε ↦ ⟨ε, hε, by intro _ _ hlt; simpa only [hdist_eq] using hlt⟩
    have huc2 : @UniformContinuous _ _ inferInstance
        (rose3Graph.gurevichMetricSpace hrfR hR).toUniformSpace ofR :=
      (@Metric.uniformContinuous_iff _ _ inferInstance
        (rose3Graph.gurevichMetricSpace hrfR hR).toPseudoMetricSpace ofR).mpr
        fun ε hε ↦ ⟨ε, hε, by intro _ _ hlt; simpa only [hdist_inv] using hlt⟩
    let φ : @Homeomorph rose3Graph.toUltragraph.ShiftPoint (Y false)
        rose3Graph.toUltragraph.instTopologicalSpaceShiftPoint inferInstance :=
      { toFun := toR, invFun := ofR, left_inv := hleft_inv, right_inv := hright_inv
        continuous_toFun := @UniformContinuous.continuous _ _
          (rose3Graph.gurevichMetricSpace hrfR hR).toUniformSpace inferInstance toR huc1
        continuous_invFun := @UniformContinuous.continuous _ _ inferInstance
          (rose3Graph.gurevichMetricSpace hrfR hR).toUniformSpace ofR huc2 }
    have hcomm : ∀ x,
        (S.restrict (hopen false) (hinv false)).toFun (φ x) = φ (SR.toFun x) := fun x ↦
      Subtype.ext <| by
        rw [S.restrict_toFun_of_mem (hopen false) (hinv false)
          (by rw [shiftDeaconuRenaultMap_dom_eq_univ]; trivial)]
        refine ladderDisjointRose.edgeAt_ext hrf fun n ↦ ?_
        have hl : ladderDisjointRose.edgeAt hrf (S.toFun (φ x).1) n =
            Sum.inr (rose3Graph.edgeAt hrfR x (n + 1)) := by
          change ladderDisjointRose.edgeAt hrf
              (ladderDisjointRose.toUltragraph.shiftFun^[1] (toR x).1) n = _
          rw [edgeAt_iterate_shiftFun ladderDisjointRose hrf 1 (toR x).1 n]; rfl
        have hr : ladderDisjointRose.edgeAt hrf (φ (SR.toFun x)).1 n =
            Sum.inr (rose3Graph.edgeAt hrfR x (n + 1)) := by
          change Sum.inr (rose3Graph.edgeAt hrfR
              (rose3Graph.toUltragraph.shiftFun^[1] x) n) = _
          rw [edgeAt_iterate_shiftFun rose3Graph hrfR 1 x n]
        exact hl.trans hr.symm
    have hconj : IsConjugacy SR (S.restrict (hopen false) (hinv false)) φ :=
      ⟨fun x _ ↦ ⟨(S.mem_restrict_dom (hopen false) (hinv false)).mpr
          (by rw [shiftDeaconuRenaultMap_dom_eq_univ]; trivial), hcomm x⟩,
        fun y _ ↦ ⟨by rw [shiftDeaconuRenaultMap_dom_eq_univ]; trivial, by
          calc SR.toFun (φ.symm y)
              = φ.symm (φ (SR.toFun (φ.symm y))) := (φ.symm_apply_apply _).symm
            _ = φ.symm ((S.restrict (hopen false) (hinv false)).toFun (φ (φ.symm y))) := by
                rw [← hcomm]
            _ = φ.symm ((S.restrict (hopen false) (hinv false)).toFun y) := by
                rw [φ.apply_symm_apply]⟩⟩
    have heq := @DR.metricEntropy_eq_of_uniformConjugacy _ _
      (rose3Graph.gurevichMetricSpace hrfR hR) inferInstance
      SR (S.restrict (hopen false) (hinv false)) φ hconj huc1 huc2
    rw [← heq]
    exact (rose3Graph_entropy_eq_log_three hR).2
  have hgur_eq : gurevichMetricEntropy ladderDisjointRose ladderDisjointRose_hasNoSinks hrf h =
      ENNReal.ofReal (Real.log 3) := by
    rw [gurevichMetricEntropy_def, DR.metricEntropy_eq_iSup_restrict_of_pairwiseDisjoint
      S hopen hdisj hinv hcover]
    have hle23 : ENNReal.ofReal (Real.log 2) ≤ ENNReal.ofReal (Real.log 3) :=
      ENNReal.ofReal_le_ofReal (Real.log_le_log (by norm_num) (by norm_num))
    refine le_antisymm (iSup_le fun b ↦ ?_) (le_iSup_of_le false hR_ent.ge)
    cases b <;> [exact hR_ent.le; exact hL_ent.le.trans hle23]
  have hgur := gurevichMetricEntropy_eq_iSup_subgraph ladderDisjointRose_hasNoSinks hrf h
  have hand := andorinha_topologicalEntropy_eq_metricEntropy_of_isLocallyFinite
    ladderDisjointRose_hasNoSinks ladderDisjointRose_isLocallyFinite
  have htop_eq : DR.topologicalEntropy S = ENNReal.ofReal (Real.log 3) := hgur.1.trans hgur_eq
  have hutop_eq : UltragraphShift.topologicalEntropy ladderDisjointRose.toUltragraph
      (ladderDisjointRose.hasNoSinks_iff_toUltragraph.mp ladderDisjointRose_hasNoSinks)
      (satisfiesRFUM_of_isRowFinite hrf) = ENNReal.ofReal (Real.log 3) := by
    rw [UltragraphShift.topologicalEntropy_def,
      ← shiftDeaconuRenaultMap_def ladderDisjointRose ladderDisjointRose_hasNoSinks hrf]
    exact htop_eq
  exact ⟨htop_eq, hgur_eq, hutop_eq, hand.symm.trans hutop_eq⟩

end RoseAndUnion

end GraphShift

end Papers.arxiv_2301_09238
