module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Bodwin, "An Alternate Proof of
   Near-Optimal Light Spanners", arXiv:2305.18647, https://arxiv.org/abs/2305.18647v6, DOI:
   https://doi.org/10.46298/theoretics.25.2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18647.SpanningCycleDefs

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth

/-!
# Closed-Walk Cycle Extraction and Maximum Edge-Weight Bounds

This module proves closed-walk single-edge cycle extraction, chord-plus-arc girth inequalities,
and the maximum edge-weight bounds from Section 3.2 of Greg Bodwin (`arXiv:2305.18647`):

1. **Closed-walk single-edge cycle extraction (`exists_isCycle_of_count_edges_eq_one`)**: any
   closed walk `W` traversing an undirected edge `e₀` with multiplicity `1` contains a simple
   cycle `C` through `e₀` whose edges all belong to `W.edges` and whose total edge weight under
   any symmetric nonnegative weight is at most `W.weight w`.
2. **Chord-plus-arc girth inequalities**: adjoining a non-spanning-cycle chord `(u, v)` to a
   simple path `p` along `c.edges` yields a simple cycle of normalized weight
   `1 + p.length / w u v`, giving `(t - 1) * w u v < p.length` whenever
   `(t : EReal) < H.weightedGirth w`, with forward and backward step-walk specializations.
3. **Maximum edge-weight bounds, erratum counterexample, and chorded witness**: sharp chord bound
   `2 * (t - 1) * w u v < |V|` (`w u v < |V| / (2 * (t - 1))` for `1 < t` and
   `s(u, v) ∉ c.edges`), unconditional all-edge bound `w u v ≤ max 1 (|V| / (2 * (t - 1)))`, a
   counterexample on `cycleGraph 6` at `t = 28 / 5` refuting the unrestricted strict inequality
   on cycle edges, and a non-degenerate chorded witness on `Fin 6` satisfying all chord
   hypotheses jointly.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_18647.exists_isCycle_of_count_edges_eq_one`
* `Papers.arxiv_2305_18647.isCycle_cons_reverse`,
  `Papers.arxiv_2305_18647.IsUnitWeightSpanningCycle.normalizedWeight_cons_reverse_eq`,
  `Papers.arxiv_2305_18647.IsUnitWeightSpanningCycle.lt_one_add_length_div_weight`,
  `Papers.arxiv_2305_18647.IsUnitWeightSpanningCycle.sub_one_mul_weight_lt_length`
* `Papers.arxiv_2305_18647.IsUnitWeightSpanningCycle.two_mul_sub_one_mul_weight_lt_card`,
  `Papers.arxiv_2305_18647.IsUnitWeightSpanningCycle.weight_lt_div_of_notMem`,
  `Papers.arxiv_2305_18647.IsUnitWeightSpanningCycle.weight_le_max_div`,
  `Papers.arxiv_2305_18647.IsUnitWeightSpanningCycle.weight_lt_div_of_two_mul_sub_one_lt_card`
* `Papers.arxiv_2305_18647.not_forall_edge_weight_lt_div_of_unitWeightSpanningCycle`,
  `Papers.arxiv_2305_18647.exists_chorded_unitWeightSpanningCycle_fin_six`

## Source correspondence

Corresponds to `final-theoretics.tex`, Section 3.2
(`\label{sec:utmst}`, lines 535–549), and closed-walk simple-cycle extraction
used in Sections 3.2, 4, and 5.

## Formalization Notes

In `final-theoretics.tex`, lines 535–548, the
lemma asserts `w(u, v) < n / (2 * (t - 1))` for *all* edges `(u, v)` of `H`. Its proof
concatenates `(u, v)` with the shorter spanning-cycle path between `u` and `v`; when
`(u, v) ∈ E(C)` is itself a spanning-cycle edge, that shorter path is `(u, v)` itself, yielding a
backtracking `2`-walk rather than a simple cycle. For `V = Fin 6`, `H = cycleGraph 6`, unit weight
`w = 1`, and `t = 28 / 5` (`= (1 + 4 * (1 / 10)) * (2 * 2)`), `H` has a unit-weight spanning
cycle and weighted girth `6 > 28 / 5`, yet every edge has
`w(u, v) = 1 > 6 / (2 * (28 / 5 - 1)) = 15 / 23`
(`not_forall_edge_weight_lt_div_of_unitWeightSpanningCycle`). The strict bound
`w(u, v) < n / (2 * (t - 1))` holds for every non-spanning-cycle chord `s(u, v) ∉ c.edges` when
`1 < t` (`IsUnitWeightSpanningCycle.weight_lt_div_of_notMem`), and
`w(u, v) ≤ max 1 (n / (2 * (t - 1)))` holds for all edges
(`IsUnitWeightSpanningCycle.weight_le_max_div`).
-/

public section

namespace Papers.arxiv_2305_18647

open SimpleGraph

/-! ### Part 1: Closed-walk single-edge simple-cycle extraction -/

private lemma split_of_count_edges_eq_one {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {e₀ : Sym2 V} :
    ∀ {a b : V} (W : H.Walk a b), W.edges.count e₀ = 1 →
      ∃ (u v : V) (hadj : H.Adj u v) (W₁ : H.Walk a u) (W₂ : H.Walk v b),
        s(u, v) = e₀ ∧ e₀ ∉ W₁.edges ∧ e₀ ∉ W₂.edges ∧
        W = W₁.append (Walk.cons hadj W₂)
  | _, _, .nil, hcount => by simp at hcount
  | a, b, @Walk.cons _ _ _ z _ hadj W', hcount => by
    rw [Walk.edges_cons] at hcount
    by_cases heq : s(a, z) = e₀
    · subst heq
      rw [List.count_cons_self] at hcount
      have hnot₂ : s(a, z) ∉ W'.edges := List.count_eq_zero.mp (by omega)
      exact ⟨a, z, hadj, .nil, W', rfl, by simp, hnot₂, rfl⟩
    · rw [List.count_cons_of_ne heq] at hcount
      obtain ⟨u, v, hadj₀, W₁', W₂, he₀, hnot₁', hnot₂, rfl⟩ :=
        split_of_count_edges_eq_one W' hcount
      refine ⟨u, v, hadj₀, .cons hadj W₁', W₂, he₀, ?_, hnot₂, rfl⟩
      rw [Walk.edges_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm heq, hnot₁'⟩

/-- If an undirected edge `e₀` appears with multiplicity `1` in a closed walk `W`, then `H`
contains a simple cycle `C` traversing `e₀` whose edges form a subset of `W.edges` and whose edge
weight under any symmetric nonnegative weight function is at most `W.weight w`. -/
theorem exists_isCycle_of_count_edges_eq_one {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {x₀ : V} (W : H.Walk x₀ x₀) {e₀ : Sym2 V} (hcount : W.edges.count e₀ = 1) :
    ∃ (u : V) (C : H.Walk u u), C.IsCycle ∧ e₀ ∈ C.edges ∧ (∀ f ∈ C.edges, f ∈ W.edges) ∧
      ∀ {w : V → V → ℝ}, (∀ x y, w x y = w y x) → (∀ ⦃x y⦄, H.Adj x y → 0 ≤ w x y) →
        C.weight w ≤ W.weight w := by
  obtain ⟨u, v, hadj, W₁, W₂, rfl, hnot₁, hnot₂, rfl⟩ := split_of_count_edges_eq_one W hcount
  let q : H.Walk v u := (W₂.append W₁).bypass
  have hnot_q : s(u, v) ∉ q.edges := fun hmem ↦ by
    have hmem' := (W₂.append W₁).edges_bypass_subset_edges hmem
    rw [Walk.edges_append, List.mem_append] at hmem'
    exact hmem'.elim hnot₂ hnot₁
  refine ⟨u, Walk.cons hadj q, (Walk.cons_isCycle_iff q hadj).mpr ⟨(W₂.append W₁).bypass_isPath,
    hnot_q⟩, List.mem_cons_self, fun f hf ↦ ?_, fun {_w} _ hw_nn ↦ ?_⟩
  · rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
    rw [Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hfq
    · exact Or.inr (Or.inl rfl)
    · have hmem' := (W₂.append W₁).edges_bypass_subset_edges hfq
      rw [Walk.edges_append, List.mem_append] at hmem'
      exact hmem'.elim (fun h₂ ↦ Or.inr (Or.inr h₂)) Or.inl
  · have hq_wt : q.weight _w ≤ (W₂.append W₁).weight _w := (W₂.append W₁).weight_bypass_le hw_nn
    rw [Walk.weight_append] at hq_wt
    rw [Walk.weight_cons, Walk.weight_append, Walk.weight_cons]
    linarith

/-! ### Part 2: Chord-plus-arc simple cycles and girth inequalities -/

/-- Adjoining a non-cycle chord `hadj : H.Adj x y` (`s(x, y) ∉ c.edges`) to the reverse of any
simple path `q : H.Walk x y` contained in `c.edges` produces a simple cycle. -/
theorem isCycle_cons_reverse {V : Type*} {H : SimpleGraph V} {u₀ x y : V} (c : H.Walk u₀ u₀)
    (hadj : H.Adj x y) (hnot : s(x, y) ∉ c.edges) {q : H.Walk x y} (hq : q.IsPath)
    (hqe : ∀ e ∈ q.edges, e ∈ c.edges) : (Walk.cons hadj q.reverse).IsCycle :=
  (Walk.cons_isCycle_iff q.reverse hadj).mpr ⟨hq.reverse, fun hmem ↦
    hnot (hqe _ (by simpa using hmem))⟩

section General
variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ} {u₀ : V}
  {c : H.Walk u₀ u₀}

/-- Exact normalized weight `1 + p.length / w u v` of the cycle formed by a chord `(u, v)` and a
cycle-edge path `p : H.Walk u v`. -/
theorem IsUnitWeightSpanningCycle.normalizedWeight_cons_reverse_eq
    (hc : IsUnitWeightSpanningCycle w c) {u v : V} (hadj : H.Adj u v) {p : H.Walk u v}
    (hpe : ∀ e ∈ p.edges, e ∈ c.edges) :
    Walk.normalizedWeight w (Walk.cons hadj p.reverse) = 1 + (p.length : ℝ) / w u v := by
  have hpe_rev : ∀ e ∈ p.reverse.edges, e ∈ c.edges := fun e he ↦ hpe e (by simpa using he)
  have hwt : p.reverse.weight w = p.length := by
    rw [hc.weight_eq_length_of_edges_subset hpe_rev, Walk.length_reverse]
  have hmax : Walk.maxEdgeWeight w (Walk.cons hadj p.reverse) = w u v :=
    Walk.maxEdgeWeight_cons w hadj p.reverse ▸ max_eq_left
      ((hc.maxEdgeWeight_le_one_of_edges_subset hpe_rev).trans (hc.one_le_weight hadj))
  have hpos : 0 < w u v := hc.isPosEdgeWeight.pos hadj
  rw [Walk.normalizedWeight_def, Walk.weight_cons, hwt, hmax, add_div, div_self hpos.ne']

/-- **Chord-plus-arc girth inequality**: for any non-cycle chord `(u, v)` and simple path
`p : H.Walk u v` along `c.edges`, `(t : EReal) < H.weightedGirth w` implies
`t < 1 + p.length / w u v`. -/
theorem IsUnitWeightSpanningCycle.lt_one_add_length_div_weight
    (hc : IsUnitWeightSpanningCycle w c) {t : ℝ} (ht : (t : EReal) < H.weightedGirth w)
    {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) {p : H.Walk u v} (hp : p.IsPath)
    (hpe : ∀ e ∈ p.edges, e ∈ c.edges) : t < 1 + (p.length : ℝ) / w u v := by
  have := hc.isHamiltonianCycle.finite
  have hlt := (H.coe_lt_weightedGirth_iff w t).mp ht u _ (isCycle_cons_reverse c hadj hnot hp hpe)
  rwa [hc.normalizedWeight_cons_reverse_eq hadj hpe] at hlt

/-- Multiplicative form `(t - 1) * w u v < p.length` of the chord-plus-arc girth inequality. -/
theorem IsUnitWeightSpanningCycle.sub_one_mul_weight_lt_length
    (hc : IsUnitWeightSpanningCycle w c) {t : ℝ} (ht : (t : EReal) < H.weightedGirth w)
    {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) {p : H.Walk u v} (hp : p.IsPath)
    (hpe : ∀ e ∈ p.edges, e ∈ c.edges) : (t - 1) * w u v < (p.length : ℝ) :=
  (lt_div_iff₀ (hc.isPosEdgeWeight.pos hadj)).mp
    (by linarith [hc.lt_one_add_length_div_weight ht hadj hnot hp hpe])

end General

/-! ### Part 3: Step-walk specializations and maximum edge-weight bounds -/

section Fintype
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {w : V → V → ℝ}
  {u₀ : V} {c : H.Walk u₀ u₀}

/-- Along a unit-weight spanning cycle `c`, `s` forward steps have total edge weight `s`. -/
@[grind =] theorem IsUnitWeightSpanningCycle.weight_cycFwdWalk
    (hc : IsUnitWeightSpanningCycle w c) (x : V) (s : ℕ) :
    (hc.cycFwdWalk x s).weight w = s := by
  rw [hc.weight_eq_length_of_edges_subset
    (fun _ he ↦ edges_cycFwdWalk_subset hc.isHamiltonianCycle x s he),
    length_cycFwdWalk hc.isHamiltonianCycle]

/-- Along a unit-weight spanning cycle `c`, `s` backward steps have total edge weight `s`. -/
@[grind =] theorem IsUnitWeightSpanningCycle.weight_cycBwdWalk
    (hc : IsUnitWeightSpanningCycle w c) (x : V) (s : ℕ) :
    (hc.cycBwdWalk x s).weight w = s := by
  rw [hc.weight_eq_length_of_edges_subset
    (fun _ he ↦ edges_cycBwdWalk_subset hc.isHamiltonianCycle x s he),
    length_cycBwdWalk hc.isHamiltonianCycle]

/-- Specialization of the chord-plus-arc girth inequality when `v` is `s < |V|` forward steps
from `u`. -/
theorem IsUnitWeightSpanningCycle.lt_one_add_div_weight_of_cycFwd_iterate
    (hc : IsUnitWeightSpanningCycle w c) {t : ℝ} (ht : (t : EReal) < H.weightedGirth w)
    {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) {s : ℕ} (hs : s < Fintype.card V)
    (huv : (hc.cycFwdEquiv^[s]) u = v) : t < 1 + (s : ℝ) / w u v := by
  have h := hc.lt_one_add_length_div_weight ht hadj hnot
    ((Walk.isPath_copy ..).mpr (isPath_cycFwdWalk hc.isHamiltonianCycle u hs))
    (fun e he ↦ edges_cycFwdWalk_subset hc.isHamiltonianCycle u s (by simpa using he) :
      ∀ e ∈ ((hc.cycFwdWalk u s).copy rfl huv).edges, e ∈ c.edges)
  simpa using h

/-- Multiplicative chord-plus-arc bound `(t - 1) * w u v < s` when `v` is `s < |V|` forward steps
from `u`. -/
theorem IsUnitWeightSpanningCycle.sub_one_mul_weight_lt_of_cycFwd_iterate
    (hc : IsUnitWeightSpanningCycle w c) {t : ℝ} (ht : (t : EReal) < H.weightedGirth w)
    {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) {s : ℕ} (hs : s < Fintype.card V)
    (huv : (hc.cycFwdEquiv^[s]) u = v) : (t - 1) * w u v < (s : ℝ) :=
  (lt_div_iff₀ (hc.isPosEdgeWeight.pos hadj)).mp
    (by linarith [hc.lt_one_add_div_weight_of_cycFwd_iterate ht hadj hnot hs huv])

/-- Specialization of the chord-plus-arc girth inequality when `v` is `s < |V|` backward steps
from `u`. -/
theorem IsUnitWeightSpanningCycle.lt_one_add_div_weight_of_cycBwd_iterate
    (hc : IsUnitWeightSpanningCycle w c) {t : ℝ} (ht : (t : EReal) < H.weightedGirth w)
    {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) {s : ℕ} (hs : s < Fintype.card V)
    (huv : (hc.cycFwdEquiv.symm^[s]) u = v) : t < 1 + (s : ℝ) / w u v := by
  have h := hc.lt_one_add_length_div_weight ht hadj hnot
    ((Walk.isPath_copy ..).mpr (isPath_cycBwdWalk hc.isHamiltonianCycle u hs))
    (fun e he ↦ edges_cycBwdWalk_subset hc.isHamiltonianCycle u s (by simpa using he) :
      ∀ e ∈ ((hc.cycBwdWalk u s).copy rfl huv).edges, e ∈ c.edges)
  simpa using h

/-- Multiplicative chord-plus-arc bound `(t - 1) * w u v < s` when `v` is `s < |V|` backward steps
from `u`. -/
theorem IsUnitWeightSpanningCycle.sub_one_mul_weight_lt_of_cycBwd_iterate
    (hc : IsUnitWeightSpanningCycle w c) {t : ℝ} (ht : (t : EReal) < H.weightedGirth w)
    {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) {s : ℕ} (hs : s < Fintype.card V)
    (huv : (hc.cycFwdEquiv.symm^[s]) u = v) : (t - 1) * w u v < (s : ℝ) :=
  (lt_div_iff₀ (hc.isPosEdgeWeight.pos hadj)).mp
    (by linarith [hc.lt_one_add_div_weight_of_cycBwd_iterate ht hadj hnot hs huv])

/-- **Maximum chord weight bound** (multiplicative form): every non-spanning-cycle chord
`s(u, v) ∉ c.edges` of a graph with weighted girth `> t` and unit-weight spanning cycle `c`
satisfies `2 * (t - 1) * w u v < |V|`. -/
theorem IsUnitWeightSpanningCycle.two_mul_sub_one_mul_weight_lt_card
    (hc : IsUnitWeightSpanningCycle w c) {t : ℝ} (ht : (t : EReal) < H.weightedGirth w)
    {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) :
    2 * (t - 1) * w u v < (Fintype.card V : ℝ) := by
  have hlt := hc.sub_one_mul_weight_lt_length ht hadj hnot
    (isPath_shortCycPath hc.isHamiltonianCycle u v)
    (edges_shortCycPath_subset hc.isHamiltonianCycle u v)
  have hlen : (2 * (hc.shortCycPath u v).length : ℝ) ≤ Fintype.card V := by
    exact_mod_cast two_mul_length_shortCycPath_le_card hc.isHamiltonianCycle u v
  linarith

/-- **Maximum chord weight bound** (division form): for `1 < t`, every non-spanning-cycle chord
`s(u, v) ∉ c.edges` satisfies `w u v < |V| / (2 * (t - 1))`. -/
theorem IsUnitWeightSpanningCycle.weight_lt_div_of_notMem
    (hc : IsUnitWeightSpanningCycle w c) {t : ℝ} (ht : (t : EReal) < H.weightedGirth w)
    (ht₁ : 1 < t) {u v : V} (hadj : H.Adj u v) (hnot : s(u, v) ∉ c.edges) :
    w u v < (Fintype.card V : ℝ) / (2 * (t - 1)) :=
  (lt_div_iff₀' (by linarith)).mpr (hc.two_mul_sub_one_mul_weight_lt_card ht hadj hnot)

/-- **Unconditional maximum edge-weight bound**: for `1 < t`, every edge `(u, v)` of `H` (both
spanning-cycle and non-spanning-cycle) satisfies `w u v ≤ max 1 (|V| / (2 * (t - 1)))`. -/
theorem IsUnitWeightSpanningCycle.weight_le_max_div
    (hc : IsUnitWeightSpanningCycle w c) {t : ℝ} (ht : (t : EReal) < H.weightedGirth w)
    (ht₁ : 1 < t) {u v : V} (hadj : H.Adj u v) :
    w u v ≤ max 1 ((Fintype.card V : ℝ) / (2 * (t - 1))) := by
  by_cases hmem : s(u, v) ∈ c.edges
  · rw [hc.weight_eq_one_of_mem_edges hmem]; exact le_max_left _ _
  · exact (hc.weight_lt_div_of_notMem ht ht₁ hadj hmem).le.trans (le_max_right _ _)

/-- When `1 < t` and `2 * (t - 1) < |V|`, every edge `(u, v)` of `H` satisfies the strict bound
`w u v < |V| / (2 * (t - 1))`. -/
theorem IsUnitWeightSpanningCycle.weight_lt_div_of_two_mul_sub_one_lt_card
    (hc : IsUnitWeightSpanningCycle w c) {t : ℝ} (ht : (t : EReal) < H.weightedGirth w)
    (ht₁ : 1 < t) (hcard : 2 * (t - 1) < (Fintype.card V : ℝ)) {u v : V} (hadj : H.Adj u v) :
    w u v < (Fintype.card V : ℝ) / (2 * (t - 1)) := by
  by_cases hmem : s(u, v) ∈ c.edges
  · rw [hc.weight_eq_one_of_mem_edges hmem, one_lt_div (by linarith)]; exact hcard
  · exact hc.weight_lt_div_of_notMem ht ht₁ hadj hmem

end Fintype

/-! ### Part 4: Source erratum counterexample and chorded non-vacuity witness on `Fin 6` -/

/-- Counterexample showing that the strict upper bound `w u v < |V| / (2 * (t - 1))` fails on
spanning-cycle edges when `2 * (t - 1) ≥ |V|`: on `V = Fin 6`, `H = cycleGraph 6`, unit weight
`w = fun _ _ ↦ 1`, and `t = 28 / 5` (`= (1 + 4 * (1 / 10)) * (2 * 2)`), `cycleGraph.cycle 3` is a
unit-weight spanning cycle and `(28 / 5 : EReal) < (cycleGraph 6).weightedGirth w`, yet the edge
`0 ~ 1` has `w 0 1 = 1 > 6 / (2 * (28 / 5 - 1)) = 15 / 23`. -/
theorem not_forall_edge_weight_lt_div_of_unitWeightSpanningCycle :
    let w : Fin 6 → Fin 6 → ℝ := fun _ _ ↦ 1
    ∃ c : (cycleGraph 6).Walk 0 0,
      IsUnitWeightSpanningCycle w c ∧
      (((28 / 5 : ℝ) : EReal) < (cycleGraph 6).weightedGirth w) ∧
      ∃ u v : Fin 6, (cycleGraph 6).Adj u v ∧
        ¬ w u v < (Fintype.card (Fin 6) : ℝ) / (2 * (28 / 5 - 1)) := by
  refine ⟨cycleGraph.cycle 3, ?_, ?_, 0, 1, by decide, ?_⟩
  · exact isUnitWeightSpanningCycle_iff.mpr ⟨Walk.IsHamiltonianCycle.cycleGraph_cycle 3,
      (cycleGraph 6).isPosEdgeWeight_const zero_lt_one,
      fun _ _ ↦ rfl, fun _ _ _ ↦ le_rfl⟩
  · rw [(cycleGraph 6).weightedGirth_const_pos_eq_egirth zero_lt_one,
      egirth_cycleGraph_of_three_le (by omega)]
    change ((28 / 5 : ℝ) : EReal) < ((6 : ℝ) : EReal)
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  · norm_num [Fintype.card_fin]

private def chordSixGraph : SimpleGraph (Fin 6) where
  Adj x y := (cycleGraph 6).Adj x y ∨ s(x, y) = s(0, 3)
  symm.symm _ _ h := h.elim (fun ha ↦ Or.inl ha.symm) (fun he ↦ Or.inr (Sym2.eq_swap.trans he))
  loopless.irrefl x h := h.elim ((cycleGraph 6).loopless.irrefl x) (by revert x; decide)

private instance instDecidableRelChordSixGraphAdj : DecidableRel chordSixGraph.Adj := fun x y ↦
  inferInstanceAs (Decidable ((cycleGraph 6).Adj x y ∨ s(x, y) = s(0, 3)))

private def chordSixWeight (x y : Fin 6) : ℝ := if s(x, y) = s(0, 3) then 2 else 1

private lemma length_le_weight_chordSix :
    ∀ {x y : Fin 6} (p : chordSixGraph.Walk x y), (p.length : ℝ) ≤ p.weight chordSixWeight
  | _, _, .nil => by simp
  | x, _, @Walk.cons _ _ _ z _ _ q => by
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, Walk.weight_cons, add_comm (q.length : ℝ)]
    have h1 : (1 : ℝ) ≤ chordSixWeight x z := by dsimp [chordSixWeight]; split_ifs <;> norm_num
    linarith [length_le_weight_chordSix q]

/-- Non-vacuity witness on `Fin 6` with a genuine heavy non-spanning-cycle chord (`0 ~ 3` of
weight `2 > 1`) jointly satisfying `IsUnitWeightSpanningCycle`, `(t : EReal) < H.weightedGirth w`,
`1 < t`, `H.Adj u v`, `s(u, v) ∉ c.edges`, and `w u v < |V| / (2 * (t - 1))` at `t = 9 / 5`. -/
theorem exists_chorded_unitWeightSpanningCycle_fin_six :
    ∃ (H : SimpleGraph (Fin 6)) (w : Fin 6 → Fin 6 → ℝ) (c : H.Walk 0 0),
      IsUnitWeightSpanningCycle w c ∧
      (((9 / 5 : ℝ) : EReal) < H.weightedGirth w) ∧
      ∃ u v : Fin 6, H.Adj u v ∧ s(u, v) ∉ c.edges ∧ 1 < w u v ∧
        w u v < (Fintype.card (Fin 6) : ℝ) / (2 * (9 / 5 - 1)) := by
  have htr : ∀ e ∈ (cycleGraph.cycle 3).edges, e ∈ chordSixGraph.edgeSet := fun e he ↦ by
    induction e using Sym2.ind with
    | _ x y => exact Or.inl ((cycleGraph.cycle 3).edges_subset_edgeSet he)
  let c₀ : chordSixGraph.Walk 0 0 := (cycleGraph.cycle 3).transfer chordSixGraph htr
  have hnot03 : s((0 : Fin 6), 3) ∉ c₀.edges := fun hmem ↦ by
    have hadj : (cycleGraph 6).Adj 0 3 :=
      (cycleGraph.cycle 3).edges_subset_edgeSet (by simpa [c₀] using hmem)
    exact absurd hadj (by decide)
  have hpos : chordSixGraph.IsPosEdgeWeight chordSixWeight :=
    ⟨fun x y _ ↦ by dsimp [chordSixWeight]; split_ifs <;> norm_num,
      fun x y ↦ by dsimp [chordSixWeight]; rw [Sym2.eq_swap]⟩
  have hc₀ : IsUnitWeightSpanningCycle chordSixWeight c₀ := by
    rw [isUnitWeightSpanningCycle_iff]
    refine ⟨(Walk.IsHamiltonianCycle.cycleGraph_cycle 3).transfer htr, hpos, fun e he ↦ ?_,
      fun x y _ ↦ by dsimp [chordSixWeight]; split_ifs <;> norm_num⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [hpos.sym2EdgeWeight_mk]
      have hne : s(x, y) ≠ s(0, 3) := fun heq ↦ hnot03 (heq ▸ he)
      simp [chordSixWeight, hne]
  have hgirth : (((9 / 5 : ℝ) : EReal) < chordSixGraph.weightedGirth chordSixWeight) := by
    rw [chordSixGraph.coe_lt_weightedGirth_iff]
    have hnotri : ∀ u a b : Fin 6,
        ¬ (chordSixGraph.Adj u a ∧ chordSixGraph.Adj a b ∧ chordSixGraph.Adj b u) := by decide
    intro u q hq
    have h4 : 4 ≤ q.length := by
      have h3 := hq.three_le_length
      match q with
      | .cons h1 (.cons h2 (.cons h3' .nil)) => exact (hnotri _ _ _ ⟨h1, h2, h3'⟩).elim
      | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp
    have hlen : (4 : ℝ) ≤ q.weight chordSixWeight :=
      (by exact_mod_cast h4 : (4 : ℝ) ≤ q.length).trans (length_le_weight_chordSix q)
    obtain ⟨e, he, hmax_eq⟩ := Walk.exists_mem_edges_eq_maxEdgeWeight hpos.symm
      (fun _ _ h ↦ hpos.nonneg h) hq.not_nil
    have hmax_pos : 0 < Walk.maxEdgeWeight chordSixWeight q := by
      rw [← hmax_eq]; exact lt_of_lt_of_le zero_lt_one (hc₀.one_le_sym2EdgeWeight
        (q.edges_subset_edgeSet he))
    have hmax_le : Walk.maxEdgeWeight chordSixWeight q ≤ 2 := by
      rw [← hmax_eq]
      induction e using Sym2.ind with
      | _ x y => rw [hpos.sym2EdgeWeight_mk]; dsimp [chordSixWeight]; split_ifs <;> norm_num
    rw [Walk.normalizedWeight_def, lt_div_iff₀ hmax_pos]
    linarith
  have hadj03 : chordSixGraph.Adj 0 3 := Or.inr rfl
  refine ⟨chordSixGraph, chordSixWeight, c₀, hc₀, hgirth, 0, 3, hadj03, hnot03, ?_,
    hc₀.weight_lt_div_of_notMem hgirth (by norm_num) hadj03 hnot03⟩
  simp [chordSixWeight]

end Papers.arxiv_2305_18647
