module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Zoltán L. Blázsik, "Improved
   upper bound on the Frank number of $3$-edge-connected graphs", arXiv:2305.19050 (v1),
   https://arxiv.org/abs/2305.19050, DOI: https://doi.org/10.1016/j.ejc.2023.103913. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.NowhereZeroFlow.EightFlow
public import Papers.arxiv_2305_19050.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Flow Lemmas, Deletability of Value-1 Arcs, and the 4-Flow Frank Bound

This module formalizes the flow-based tools and corollaries of János Barát and Zoltán L.
Blázsik, *"Improved upper bound on the Frank number of $3$-edge-connected graphs"*
(`arXiv:2305.19050v1`), under standard Lean axioms.

## Source correspondence
- Lines 103–104 (`toAllPositiveOrientation`, `toAllPositiveVal`, `isAllPositiveKFlow_toAllPositive`,
  `exists_isAllPositiveKFlow_iff_exists_isNowhereZeroKFlow`): reversing negative-flow edges turns
  any nowhere-zero integer `k`-flow into an all-positive nowhere-zero `k`-flow.
- Lines 110, 262–264 (`\label{r:flow}`, `cut_balance_of_isFlow`,
  `exists_out_and_in_of_isAllPositiveKFlow`,
  `IsAllPositiveKFlow.isStronglyConnectedOrientation_of_connected`,
  `IsAllPositiveKFlow.isStronglyConnectedOrientation_of_isEdgeConnected_two`,
  `IsAllPositiveKFlow.isStronglyConnectedOrientation_of_isEdgeConnected_three`): cut-balance for
  integer flows, absence of directed cuts in all-positive flows, and strong connectivity.
- Lines 106–110 (`\label{l:1del}`, `IsAllPositiveKFlow.isDeletable_of_eq_one`,
  `isDeletable_of_isAllPositiveKFlow_eq_one`,
  `isFrankFamily_of_forall_exists_isAllPositiveKFlow_eq_one`,
  `frankNumber_le_of_forall_exists_isAllPositiveKFlow_eq_one`): edges carrying value `1` in an
  all-positive flow on a `3`-edge-connected graph are deletable, yielding general value-`1`
  covering bridges to `IsFrankFamily` and `frankNumber`.
- Lines 116, 127–145 (`\label{t:8flow}`, `\label{t:6flow}`, `\label{f:Abel}`): `SimpleGraph`
  bridges for Jaeger's `8`-flow theorem, Seymour's `6`-flow theorem, Tutte's Abelian-group flow
  invariance, and the Tait–Tutte `3`-edge-coloring equivalence.
- Lines 112–114, 118–123 (`\label{4ff2}`, `\label{Tutte}`,
  `frankNumber_le_two_of_isNowhereZeroKFlow_four`, `frankNumber_eq_two_of_isNowhereZeroKFlow_four`,
  `frankNumber_eq_two_of_isRegularOfDegree_three_coloring`,
  `frankNumber_le_two_of_tutteFourFlowConjecture`, `frankNumber_eq_two_of_tutteFourFlowConjecture`,
  `isMinor_petersenGraph_of_tutteFourFlowConjecture_of_three_le_frankNumber`,
  `frankNumber_completeGraph_four`): direct proof of Theorem 2.2 (`F(G) = 2` for nowhere-zero
  `4`-flows), conditional consequences of Tutte's `4`-flow conjecture, and the exact witness
  `F(K₄) = 2`.
-/

public section

namespace Papers.arxiv_2305_19050

open Finset Set TauCeti TauCeti.DoubledQuiver
open scoped Graph Sym2

universe u v w w'

/-! ### 1. Sign-Flip to All-Positive `k`-Flows -/

section SignFlip

variable {V : Type u}

/-- Reverse the orientation of edges carrying a negative integer flow value. -/
def toAllPositiveOrientation (G : SimpleGraph V) (O : Orientation G)
    (v : G.edgeSet → ℤ) : Orientation G where
  carrier := {d | if 0 ≤ v ⟨d.edge, d.edge_mem⟩ then d ∈ O else d ∉ O}
  symm_mem_iff_notMem d := by
    change (if 0 ≤ v ⟨d.symm.edge, d.symm.edge_mem⟩ then d.symm ∈ O else d.symm ∉ O) ↔
      ¬ (if 0 ≤ v ⟨d.edge, d.edge_mem⟩ then d ∈ O else d ∉ O)
    have hedge : (⟨d.symm.edge, d.symm.edge_mem⟩ : G.edgeSet) = ⟨d.edge, d.edge_mem⟩ :=
      Subtype.ext d.edge_symm
    rw [hedge]
    split_ifs
    · exact O.symm_mem_iff_notMem d
    · exact not_congr (O.symm_mem_iff_notMem d)

theorem toAllPositiveOrientation_def (G : SimpleGraph V) (O : Orientation G)
    (v : G.edgeSet → ℤ) :
    (toAllPositiveOrientation G O v : Set G.Dart) =
      {d | if 0 ≤ v ⟨d.edge, d.edge_mem⟩ then d ∈ O else d ∉ O} := by rfl

@[simp, grind =]
theorem mem_toAllPositiveOrientation_iff (G : SimpleGraph V) (O : Orientation G)
    (v : G.edgeSet → ℤ) (d : G.Dart) :
    d ∈ toAllPositiveOrientation G O v ↔
      (if 0 ≤ v ⟨d.edge, d.edge_mem⟩ then d ∈ O else d ∉ O) := Iff.rfl

/-- Replace flow values by their absolute values to make an all-positive valuation. -/
def toAllPositiveVal (G : SimpleGraph V) (v : G.edgeSet → ℤ) : G.edgeSet → ℤ :=
  fun e ↦ |v e|

theorem toAllPositiveVal_def (G : SimpleGraph V) (v : G.edgeSet → ℤ) :
    toAllPositiveVal G v = fun e ↦ |v e| := by rfl

@[simp, grind =]
theorem toAllPositiveVal_apply (G : SimpleGraph V) (v : G.edgeSet → ℤ) (e : G.edgeSet) :
    toAllPositiveVal G v e = |v e| := by rfl

private theorem relSign_toGraphOrientation_toAllPositive (G : SimpleGraph V) (O : Orientation G)
    (v : G.edgeSet → ℤ) (e : E(Graph.ofSimpleGraph G)) :
    (toGraphOrientation G O).relSign (toGraphOrientation G (toAllPositiveOrientation G O v)) e =
      if 0 ≤ v ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩ then 1 else -1 := by
  classical
  rw [Graph.Orientation.relSign_def]
  let o₁ := toGraphOrientation G O
  let o₂ := toGraphOrientation G (toAllPositiveOrientation G O v)
  let d := o₁.dart e
  have hd_mem : d ∈ O := dart_toGraphOrientation_mem G O e
  have hd_edge : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) =
      ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩ :=
    Subtype.ext (Graph.Orientation.dart_edge o₁ e)
  have htail₁ : (o₁.tail e).1 = d.fst := (Graph.Orientation.dart_fst o₁ e).symm
  by_cases hv : 0 ≤ v ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]
    have hd_mem2 : d ∈ toAllPositiveOrientation G O v :=
      (mem_toAllPositiveOrientation_iff G O v d).mpr (by
        rw [hd_edge, ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]; exact hd_mem)
    have htail₂ : (o₂.tail e).1 = d.fst := by
      have h := tail_toGraphOrientation_of_mem G (toAllPositiveOrientation G O v) hd_mem2
      have heq : (⟨d.edge, (Graph.edgeSet_ofSimpleGraph G).symm.subset d.edge_mem⟩ :
          E(Graph.ofSimpleGraph G)) = e := Subtype.ext (Graph.Orientation.dart_edge o₁ e)
      rwa [heq] at h
    have hteq : o₁.tail e = o₂.tail e := Subtype.ext (htail₁.trans htail₂.symm)
    exact ite_eq_left_iff.mpr (fun h ↦ absurd hteq h)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
    have hd_symm_mem : d.symm ∈ toAllPositiveOrientation G O v := by
      rw [mem_toAllPositiveOrientation_iff]
      have hedge_symm : (⟨d.symm.edge, d.symm.edge_mem⟩ : G.edgeSet) =
          ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩ := by
        rw [← hd_edge]; exact Subtype.ext d.edge_symm
      rw [hedge_symm, ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
      exact fun hmem ↦ (O.symm_mem_iff_notMem d).mp hmem hd_mem
    have htail₂ : (o₂.tail e).1 = d.snd := by
      have h := tail_toGraphOrientation_of_mem G (toAllPositiveOrientation G O v) hd_symm_mem
      have heq : (⟨d.symm.edge, (Graph.edgeSet_ofSimpleGraph G).symm.subset d.symm.edge_mem⟩ :
          E(Graph.ofSimpleGraph G)) = e :=
        Subtype.ext (d.edge_symm.trans (Graph.Orientation.dart_edge o₁ e))
      rwa [heq] at h
    have htne : o₁.tail e ≠ o₂.tail e := fun hteq ↦
      d.snd_ne_fst (htail₂.symm.trans ((congrArg Subtype.val hteq).symm.trans htail₁))
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h htne)

private theorem transportFlow_toAllPositive (G : SimpleGraph V) (O : Orientation G)
    (v : G.edgeSet → ℤ) :
    (toGraphOrientation G O).transportFlow
      (toGraphOrientation G (toAllPositiveOrientation G O v)) (toEdgeFn G v) =
        toEdgeFn G (toAllPositiveVal G v) := by
  ext e
  rw [Graph.Orientation.transportFlow_def, toEdgeFn_apply, toEdgeFn_apply, toAllPositiveVal_apply,
    relSign_toGraphOrientation_toAllPositive, zsmul_eq_mul]
  split_ifs with hv
  · simp [abs_of_nonneg hv]
  · simp [abs_of_neg (lt_of_not_ge hv)]

/-- Reversing negative-flow edges converts any nowhere-zero `k`-flow into an all-positive
nowhere-zero `k`-flow. -/
theorem isAllPositiveKFlow_toAllPositive [Finite V] {G : SimpleGraph V} {k : ℕ}
    {O : Orientation G} {v : G.edgeSet → ℤ} (hv : IsNowhereZeroKFlow G k O v) :
    IsAllPositiveKFlow G k (toAllPositiveOrientation G O v) (toAllPositiveVal G v) := by
  rw [isNowhereZeroKFlow_iff_isKFlow_and_ne_zero, isKFlow_iff] at hv
  rcases hv with ⟨⟨hflow, hbd⟩, hnz⟩
  rw [isAllPositiveKFlow_iff, isNowhereZeroKFlow_iff_isKFlow_and_ne_zero, isKFlow_iff]
  have hflow' : (toGraphOrientation G (toAllPositiveOrientation G O v)).IsFlow
      (toEdgeFn G (toAllPositiveVal G v)) := by
    rw [← transportFlow_toAllPositive G O v, Graph.Orientation.isFlow_transportFlow_iff]
    exact hflow
  refine ⟨⟨⟨hflow', fun e ↦ ?_⟩, fun e ↦ ?_⟩, fun e ↦ ?_⟩
  · simpa [toAllPositiveVal_apply] using hbd e
  · simpa [toAllPositiveVal_apply] using hnz e
  · simpa [toAllPositiveVal_apply] using abs_pos.mpr (hnz e)

/-- A finite simple graph admits an all-positive nowhere-zero `k`-flow iff it admits a nowhere-zero
`k`-flow. -/
theorem exists_isAllPositiveKFlow_iff_exists_isNowhereZeroKFlow [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    (∃ (O : Orientation G) (v : G.edgeSet → ℤ), IsAllPositiveKFlow G k O v) ↔
      (∃ (O : Orientation G) (v : G.edgeSet → ℤ), IsNowhereZeroKFlow G k O v) :=
  ⟨fun ⟨O, v, hv⟩ ↦ ⟨O, v, ((isAllPositiveKFlow_iff G k O v).mp hv).1⟩,
    fun ⟨O, v, hv⟩ ↦ ⟨toAllPositiveOrientation G O v, toAllPositiveVal G v,
      isAllPositiveKFlow_toAllPositive hv⟩⟩

end SignFlip

/-! ### 2. Cut-Balance, Strong Connectivity (Remark 3.1), and Value-1 Deletability (Lemma 2.1) -/

section CutBalanceAndDeletability

variable {V : Type u}

private theorem sum_outwardVal_over_cut_eq_zero [Fintype V] (G : SimpleGraph V)
    {O : Orientation G} {v : G.edgeSet → ℤ}
    (hflow : (toGraphOrientation G O).IsFlow (toEdgeFn G v)) (S : Finset V) :
    ∑ x ∈ S, ∑ e : E(Graph.ofSimpleGraph G),
      (toGraphOrientation G O).outwardVal (toEdgeFn G v)
        ⟨x, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ x)⟩ e = 0 := by
  classical
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Graph.Orientation.sum_outwardVal_eq_neg_boundary]
  have hb := (Graph.Orientation.isFlow_def (toGraphOrientation G O) (toEdgeFn G v)).mp hflow
    ⟨x, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ x)⟩
  rw [hb, neg_zero]

private theorem sum_outwardVal_edge [DecidableEq V] (G : SimpleGraph V)
    (O : Orientation G) (v : G.edgeSet → ℤ) (S : Finset V) (e : E(Graph.ofSimpleGraph G)) :
    (∑ x ∈ S, (toGraphOrientation G O).outwardVal (toEdgeFn G v)
        ⟨x, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ x)⟩ e) =
      if ((toGraphOrientation G O).tail e).1 ∈ S ∧ ((toGraphOrientation G O).head e).1 ∉ S then
        toEdgeFn G v e
      else if ((toGraphOrientation G O).head e).1 ∈ S ∧ ((toGraphOrientation G O).tail e).1 ∉ S
        then -toEdgeFn G v e
      else 0 := by
  classical
  let o := toGraphOrientation G O
  have hne : o.tail e ≠ o.head e := fun h ↦
    (Graph.ofSimpleGraph G).not_isLoopAt e.1 (o.tail e).1
      ((o.tail_eq_head_iff_isLoopAt e).mp h)
  have hout : ∀ x : V, o.outwardVal (toEdgeFn G v)
        ⟨x, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ x)⟩ e =
      (if x = (o.tail e).1 then toEdgeFn G v e else 0) -
        (if x = (o.head e).1 then toEdgeFn G v e else 0) := by
    intro x
    rw [Graph.Orientation.outwardVal_def]
    have hxt : o.tail e = ⟨x, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ x)⟩ ↔
        x = (o.tail e).1 := ⟨fun h ↦ (congrArg Subtype.val h).symm, fun h ↦ Subtype.ext h.symm⟩
    have hxh : o.head e = ⟨x, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ x)⟩ ↔
        x = (o.head e).1 := ⟨fun h ↦ (congrArg Subtype.val h).symm, fun h ↦ Subtype.ext h.symm⟩
    simp only [hxt, hxh]
    split_ifs with h1 h2 _
    · exact absurd (Subtype.ext (h1.symm.trans h2)) hne
    · rw [sub_zero]
    · rw [zero_sub]
    · rw [sub_zero]
  have hsum : (∑ x ∈ S, o.outwardVal (toEdgeFn G v)
      ⟨x, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ x)⟩ e) =
      (if (o.tail e).1 ∈ S then toEdgeFn G v e else 0) -
        (if (o.head e).1 ∈ S then toEdgeFn G v e else 0) := by
    rw [Finset.sum_congr rfl fun x _ ↦ hout x, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq']
  rw [hsum]
  dsimp only [o]
  by_cases ht : ((toGraphOrientation G O).tail e).1 ∈ S <;>
    by_cases hh : ((toGraphOrientation G O).head e).1 ∈ S <;> simp [ht, hh]

private theorem mem_edgeBoundaryFinset_iff_crosses_orientation [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O : Orientation G) (S : Finset V)
    (e : E(Graph.ofSimpleGraph G)) :
    e.1 ∈ G.edgeBoundaryFinset S ↔
      (((toGraphOrientation G O).tail e).1 ∈ S ∧ ((toGraphOrientation G O).head e).1 ∉ S) ∨
      (((toGraphOrientation G O).head e).1 ∈ S ∧ ((toGraphOrientation G O).tail e).1 ∉ S) := by
  let o := toGraphOrientation G O
  have hlink := o.isLink e
  have hadj : G.Adj (o.tail e).1 (o.head e).1 :=
    (Graph.ofSimpleGraph_adj_iff _ _).mp hlink.adj
  have he_eq : e.1 = s((o.tail e).1, (o.head e).1) :=
    ((Graph.ofSimpleGraph_isLink G e.1 (o.tail e).1 (o.head e).1).mp hlink).1
  rw [he_eq, SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]
  exact and_iff_right hadj

/-- **Cut-balance for integer flows**: for any vertex subset `S` and any integer flow on `G`,
the total flow along edges oriented out of `S` equals the total flow along edges oriented into
`S`. -/
theorem cut_balance_of_isFlow [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {O : Orientation G} {v : G.edgeSet → ℤ}
    (hflow : (toGraphOrientation G O).IsFlow (toEdgeFn G v)) (S : Finset V) :
    (∑ e : E(Graph.ofSimpleGraph G) with
        ((toGraphOrientation G O).tail e).1 ∈ S ∧ ((toGraphOrientation G O).head e).1 ∉ S,
        toEdgeFn G v e) =
      ∑ e : E(Graph.ofSimpleGraph G) with
        ((toGraphOrientation G O).head e).1 ∈ S ∧ ((toGraphOrientation G O).tail e).1 ∉ S,
        toEdgeFn G v e := by
  classical
  have hsum := sum_outwardVal_over_cut_eq_zero G hflow S
  rw [Finset.sum_comm] at hsum
  simp_rw [sum_outwardVal_edge G O v S] at hsum
  have hsplit : ∀ e : E(Graph.ofSimpleGraph G),
      (if ((toGraphOrientation G O).tail e).1 ∈ S ∧
          ((toGraphOrientation G O).head e).1 ∉ S then toEdgeFn G v e
        else if ((toGraphOrientation G O).head e).1 ∈ S ∧
          ((toGraphOrientation G O).tail e).1 ∉ S then -toEdgeFn G v e else 0) =
      (if ((toGraphOrientation G O).tail e).1 ∈ S ∧
          ((toGraphOrientation G O).head e).1 ∉ S then toEdgeFn G v e else 0) -
        (if ((toGraphOrientation G O).head e).1 ∈ S ∧
          ((toGraphOrientation G O).tail e).1 ∉ S then toEdgeFn G v e else 0) := by
    intro e
    by_cases ht : ((toGraphOrientation G O).tail e).1 ∈ S <;>
      by_cases hh : ((toGraphOrientation G O).head e).1 ∈ S <;> simp [ht, hh]
  simp_rw [hsplit, Finset.sum_sub_distrib, sub_eq_zero] at hsum
  rw [Finset.sum_filter, Finset.sum_filter]
  exact hsum

/-- **Remark 3.1 (no directed cuts)**: in an all-positive nowhere-zero `k`-flow on `G`, every
nonempty edge cut contains at least one arc leaving `S` and at least one arc entering `S`. -/
theorem exists_out_and_in_of_isAllPositiveKFlow [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {O : Orientation G} {v : G.edgeSet → ℤ}
    (hv : IsAllPositiveKFlow G k O v) {S : Finset V} (hS : (G.edgeBoundaryFinset S).Nonempty) :
    (∃ e : E(Graph.ofSimpleGraph G),
        ((toGraphOrientation G O).tail e).1 ∈ S ∧ ((toGraphOrientation G O).head e).1 ∉ S) ∧
      (∃ e : E(Graph.ofSimpleGraph G),
        ((toGraphOrientation G O).head e).1 ∈ S ∧ ((toGraphOrientation G O).tail e).1 ∉ S) := by
  classical
  obtain ⟨hflow, hbd⟩ := (isAllPositiveKFlow_iff_isFlow_and_bounds G k O v).mp hv
  have hbal := cut_balance_of_isFlow G hflow S
  obtain ⟨e₀, he₀⟩ := hS
  have he₀G : e₀ ∈ (Graph.ofSimpleGraph G).edgeSet :=
    (Graph.edgeSet_ofSimpleGraph G).symm.subset (SimpleGraph.mem_edgeBoundaryFinset_iff.mp he₀).1
  let e' : E(Graph.ofSimpleGraph G) := ⟨e₀, he₀G⟩
  have hcross := (mem_edgeBoundaryFinset_iff_crosses_orientation G O S e').mp he₀
  have hpos_val : ∀ e : E(Graph.ofSimpleGraph G), 1 ≤ toEdgeFn G v e := fun e ↦ by
    rw [toEdgeFn_apply]
    exact (hbd ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩).1
  have h_out_pos : ∀ E : Finset (E(Graph.ofSimpleGraph G)),
      (∃ e ∈ E, True) → 0 < ∑ e ∈ E, toEdgeFn G v e := by
    rintro E ⟨e, he, -⟩
    have h1 : 1 ≤ toEdgeFn G v e := hpos_val e
    have hle : toEdgeFn G v e ≤ ∑ x ∈ E, toEdgeFn G v x :=
      Finset.single_le_sum (fun x _ ↦ by linarith [hpos_val x]) he
    linarith
  have h_sum_pos : 0 < ∑ e : E(Graph.ofSimpleGraph G) with
      ((toGraphOrientation G O).tail e).1 ∈ S ∧ ((toGraphOrientation G O).head e).1 ∉ S,
      toEdgeFn G v e := by
    rcases hcross with h1 | h2
    · exact h_out_pos _ ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, trivial⟩
    · rw [hbal]
      exact h_out_pos _ ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, trivial⟩
  have h_in_pos : 0 < ∑ e : E(Graph.ofSimpleGraph G) with
      ((toGraphOrientation G O).head e).1 ∈ S ∧ ((toGraphOrientation G O).tail e).1 ∉ S,
      toEdgeFn G v e := by
    rw [← hbal]
    exact h_sum_pos
  constructor
  · by_contra hno
    push Not at hno
    have hemp : (Finset.univ.filter fun e : E(Graph.ofSimpleGraph G) ↦
        ((toGraphOrientation G O).tail e).1 ∈ S ∧ ((toGraphOrientation G O).head e).1 ∉ S) =
        ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro ⟨ht, hh⟩
      exact hh (hno e ht)
    rw [hemp, Finset.sum_empty] at h_sum_pos
    omega
  · by_contra hno
    push Not at hno
    have hemp : (Finset.univ.filter fun e : E(Graph.ofSimpleGraph G) ↦
        ((toGraphOrientation G O).head e).1 ∈ S ∧ ((toGraphOrientation G O).tail e).1 ∉ S) =
        ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro ⟨hh, ht⟩
      exact ht (hno e hh)
    rw [hemp, Finset.sum_empty] at h_in_pos
    omega

/-- **Remark 3.1**: any orientation supporting an all-positive nowhere-zero `k`-flow on a finite
connected simple graph is strongly connected. -/
theorem IsAllPositiveKFlow.isStronglyConnectedOrientation_of_connected [Finite V]
    {G : SimpleGraph V} {k : ℕ} {O : Orientation G} {v : G.edgeSet → ℤ}
    (hv : IsAllPositiveKFlow G k O v) (hG : G.Connected) :
    IsStronglyConnectedOrientation G O := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  rw [← isKArcConnectedOrientation_one_iff,
    isKArcConnectedOrientation_iff_toGraphOrientation,
    Graph.Orientation.isArcStrong_iff_forall_finset_cut]
  intro SG hSG hSGc
  let S : Finset V := Finset.univ.filter fun x ↦
    (⟨x, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ x)⟩ :
      V(Graph.ofSimpleGraph G)) ∈ SG
  have hS : S.Nonempty := by
    obtain ⟨⟨x, _⟩, hxSG⟩ := hSG
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxSG⟩⟩
  have hSc : Sᶜ.Nonempty := by
    obtain ⟨⟨y, _⟩, hySG⟩ := hSGc
    rw [Finset.mem_compl] at hySG
    exact ⟨y, Finset.mem_compl.mpr fun hmem ↦ hySG (Finset.mem_filter.mp hmem).2⟩
  have h1 : G.IsEdgeConnected 1 := SimpleGraph.isEdgeConnected_one.mpr hG.preconnected
  have hcut : 1 ≤ (G.edgeBoundaryFinset S).card := h1.le_card_edgeBoundaryFinset hS hSc
  obtain ⟨⟨e, htail, hhead⟩, -⟩ :=
    exists_out_and_in_of_isAllPositiveKFlow G hv (Finset.card_pos.mp hcut)
  refine Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · simpa [S] using htail
  · simpa [S] using hhead

/-- **Remark 3.1** (`2`-edge-connected specialization): any orientation supporting an all-positive
nowhere-zero `k`-flow on a finite `2`-edge-connected simple graph is strongly connected. -/
theorem IsAllPositiveKFlow.isStronglyConnectedOrientation_of_isEdgeConnected_two [Finite V]
    {G : SimpleGraph V} {k : ℕ} {O : Orientation G} {v : G.edgeSet → ℤ}
    (hv : IsAllPositiveKFlow G k O v) (hG : G.IsEdgeConnected 2) :
    IsStronglyConnectedOrientation G O := by
  by_cases hV : Nonempty V
  · exact hv.isStronglyConnectedOrientation_of_connected (hG.connected (by decide))
  · rw [not_nonempty_iff] at hV
    rw [isStronglyConnectedOrientation_iff]
    exact fun x _ ↦ False.elim (hV.false x)

/-- **Remark 3.1** (`3`-edge-connected specialization): any orientation supporting an all-positive
nowhere-zero `k`-flow on a finite `3`-edge-connected simple graph is strongly connected. -/
theorem IsAllPositiveKFlow.isStronglyConnectedOrientation_of_isEdgeConnected_three [Finite V]
    {G : SimpleGraph V} {k : ℕ} {O : Orientation G} {v : G.edgeSet → ℤ}
    (hv : IsAllPositiveKFlow G k O v) (hG : G.IsEdgeConnected 3) :
    IsStronglyConnectedOrientation G O :=
  hv.isStronglyConnectedOrientation_of_isEdgeConnected_two (fun u v ↦ (hG u v).anti (by norm_num))

/-- **Lemma 2.1 (`\label{l:1del}`)**: if `G` is finite and `3`-edge-connected and `(O, v)` is an
all-positive nowhere-zero `k`-flow on `G`, then every edge `e` with `v e = 1` is deletable in
`O`. -/
theorem IsAllPositiveKFlow.isDeletable_of_eq_one [Finite V] {G : SimpleGraph V} {k : ℕ}
    {O : Orientation G} {v : G.edgeSet → ℤ} (hv : IsAllPositiveKFlow G k O v)
    (hG : G.IsEdgeConnected 3) {e : G.edgeSet} (hv1 : v e = 1) :
    IsDeletable G O e.1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  let _ : Fintype E(Graph.ofSimpleGraph (G.deleteEdges {e.1})) := Fintype.ofFinite _
  rw [isDeletable_iff, deleteEdgeOrientation_def, ← isKArcConnectedOrientation_one_iff,
    isKArcConnectedOrientation_iff_toGraphOrientation,
    Graph.Orientation.isArcStrong_iff_forall_finset_cut]
  intro SG hSG hSGc
  let S : Finset V := Finset.univ.filter fun x ↦
    (⟨x, (Graph.vertexSet_ofSimpleGraph (G.deleteEdges {e.1})).symm.subset
      (Set.mem_univ x)⟩ : V(Graph.ofSimpleGraph (G.deleteEdges {e.1}))) ∈ SG
  have hS : S.Nonempty := by
    obtain ⟨⟨x, _⟩, hxSG⟩ := hSG
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxSG⟩⟩
  have hSc : Sᶜ.Nonempty := by
    obtain ⟨⟨y, _⟩, hySG⟩ := hSGc
    rw [Finset.mem_compl] at hySG
    exact ⟨y, Finset.mem_compl.mpr fun hmem ↦ hySG (Finset.mem_filter.mp hmem).2⟩
  have hcut3 : 3 ≤ (G.edgeBoundaryFinset S).card := hG.le_card_edgeBoundaryFinset hS hSc
  let o := toGraphOrientation G O
  let E_out : Finset E(Graph.ofSimpleGraph G) := Finset.univ.filter fun e' ↦
    (o.tail e').1 ∈ S ∧ (o.head e').1 ∉ S
  let E_in : Finset E(Graph.ofSimpleGraph G) := Finset.univ.filter fun e' ↦
    (o.head e').1 ∈ S ∧ (o.tail e').1 ∉ S
  obtain ⟨hflow, hbd⟩ := (isAllPositiveKFlow_iff_isFlow_and_bounds G k O v).mp hv
  have hbal := cut_balance_of_isFlow G hflow S
  have hpart : E_out.card + E_in.card = (G.edgeBoundaryFinset S).card := by
    have hdisj : Disjoint E_out E_in := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [E_out, E_in, Finset.mem_filter] at hx1 hx2
      exact hx1.2.2 hx2.2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro x hx
      rw [Finset.mem_union] at hx
      refine (mem_edgeBoundaryFinset_iff_crosses_orientation G O S x).mpr ?_
      rcases hx with hx | hx <;> simp only [E_out, E_in, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx
      · exact Or.inl hx
      · exact Or.inr hx
    · intro b hb
      have hbG : b ∈ (Graph.ofSimpleGraph G).edgeSet :=
        (Graph.edgeSet_ofSimpleGraph G).symm.subset (SimpleGraph.mem_edgeBoundaryFinset_iff.mp hb).1
      refine ⟨⟨b, hbG⟩, Finset.mem_union.mpr ?_, rfl⟩
      rcases (mem_edgeBoundaryFinset_iff_crosses_orientation G O S ⟨b, hbG⟩).mp hb with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  by_contra hnot
  rw [Nat.not_le, Nat.lt_one_iff, Finset.card_eq_zero] at hnot
  have hEout_sub : ∀ e' ∈ E_out, e'.1 = e.1 := by
    intro e' he'
    by_contra hne
    have he'_del : e'.1 ∈ (Graph.ofSimpleGraph (G.deleteEdges {e.1})).edgeSet := by
      rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.edgeSet_deleteEdges]
      exact ⟨(Graph.edgeSet_ofSimpleGraph G).subset e'.2, hne⟩
    have htail : ((toGraphOrientation (G.deleteEdges {e.1})
        (restrictOrientation G O {e.1})).tail ⟨e'.1, he'_del⟩).1 = (o.tail e').1 := by
      simp [o]
    have hhead : ((toGraphOrientation (G.deleteEdges {e.1})
        (restrictOrientation G O {e.1})).head ⟨e'.1, he'_del⟩).1 = (o.head e').1 := by
      simp [o]
    simp only [E_out, Finset.mem_filter, Finset.mem_univ, true_and] at he'
    let e_del : E(Graph.ofSimpleGraph (G.deleteEdges {e.1})) := ⟨e'.1, he'_del⟩
    have hin_tail : (toGraphOrientation (G.deleteEdges {e.1})
        (restrictOrientation G O {e.1})).tail e_del ∈ SG := by
      have h1 : ((toGraphOrientation (G.deleteEdges {e.1})
          (restrictOrientation G O {e.1})).tail e_del).1 ∈ S := by
        rw [htail]; exact he'.1
      rw [Finset.mem_filter] at h1
      exact h1.2
    have hin_head : (toGraphOrientation (G.deleteEdges {e.1})
        (restrictOrientation G O {e.1})).head e_del ∉ SG := by
      have h2 : ((toGraphOrientation (G.deleteEdges {e.1})
          (restrictOrientation G O {e.1})).head e_del).1 ∉ S := by
        rw [hhead]; exact he'.2
      intro hmem
      exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    have hin : e_del ∈ Finset.univ.filter fun x : E(Graph.ofSimpleGraph (G.deleteEdges {e.1})) ↦
        (toGraphOrientation (G.deleteEdges {e.1}) (restrictOrientation G O {e.1})).tail x ∈ SG ∧
        (toGraphOrientation (G.deleteEdges {e.1}) (restrictOrientation G O {e.1})).head x ∉
          SG :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin_tail, hin_head⟩
    exact Finset.notMem_empty _ (hnot ▸ hin)
  have hEout_card : E_out.card ≤ 1 := by
    by_cases hemp : E_out = ∅
    · simp [hemp]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hsub : E_out ⊆ {a} := fun x hx ↦
        Finset.mem_singleton.mpr (Subtype.ext ((hEout_sub x hx).trans (hEout_sub a ha).symm))
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a)
  have hsum_out : ∑ x ∈ E_out, toEdgeFn G v x ≤ 1 := by
    by_cases hemp : E_out = ∅
    · simp [hemp]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hsub : E_out = {a} := Finset.Subset.antisymm
        (fun x hx ↦ Finset.mem_singleton.mpr (Subtype.ext ((hEout_sub x hx).trans
          (hEout_sub a ha).symm)))
        (Finset.singleton_subset_iff.mpr ha)
      rw [hsub, Finset.sum_singleton, toEdgeFn_apply]
      have ha_eq : (⟨a.1, (Graph.edgeSet_ofSimpleGraph G).subset a.2⟩ : G.edgeSet) = e :=
        Subtype.ext (hEout_sub a ha)
      rw [ha_eq, hv1]
  have hEin_card : 2 ≤ E_in.card := by omega
  have hsum_in : 2 ≤ ∑ x ∈ E_in, toEdgeFn G v x := by
    have h1 : ∀ x ∈ E_in, (1 : ℤ) ≤ toEdgeFn G v x := fun x _ ↦ by
      rw [toEdgeFn_apply]
      exact (hbd ⟨x.1, (Graph.edgeSet_ofSimpleGraph G).subset x.2⟩).1
    have hle : ∑ _ ∈ E_in, (1 : ℤ) ≤ ∑ x ∈ E_in, toEdgeFn G v x := Finset.sum_le_sum h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
    omega
  change (∑ x ∈ E_out, toEdgeFn G v x) = ∑ x ∈ E_in, toEdgeFn G v x at hbal
  omega

/-- **Lemma 2.1 (`\label{l:1del}`, `Sym2 V` form)**: an edge `e ∈ G.edgeSet` receiving value `1`
in an all-positive nowhere-zero `k`-flow on a finite `3`-edge-connected graph is deletable. -/
theorem isDeletable_of_isAllPositiveKFlow_eq_one [Finite V] {G : SimpleGraph V} {k : ℕ}
    {O : Orientation G} {v : G.edgeSet → ℤ} (hv : IsAllPositiveKFlow G k O v)
    (hG : G.IsEdgeConnected 3) {e : Sym2 V} (he : e ∈ G.edgeSet) (hv1 : v ⟨e, he⟩ = 1) :
    IsDeletable G O e :=
  hv.isDeletable_of_eq_one hG (e := ⟨e, he⟩) hv1

/-- A family of all-positive nowhere-zero flows covering every edge with value `1` on a finite
`3`-edge-connected graph yields a Frank family of the underlying orientations. -/
theorem isFrankFamily_of_forall_exists_isAllPositiveKFlow_eq_one [Finite V] {G : SimpleGraph V}
    {m : ℕ} (hm : 1 ≤ m) (hG : G.IsEdgeConnected 3) (O : Fin m → Orientation G)
    (k : Fin m → ℕ) (f : Fin m → G.edgeSet → ℤ)
    (hf : ∀ j, IsAllPositiveKFlow G (k j) (O j) (f j))
    (hcov : ∀ e : G.edgeSet, ∃ j, f j e = 1) :
    IsFrankFamily G O := by
  refine (isFrankFamily_iff G O).mpr ⟨hm, fun j ↦
    (hf j).isStronglyConnectedOrientation_of_isEdgeConnected_three hG, fun e he ↦ ?_⟩
  obtain ⟨j, hj⟩ := hcov ⟨e, he⟩
  exact ⟨j, (hf j).isDeletable_of_eq_one hG hj⟩

/-- A family of `m` all-positive nowhere-zero flows covering every edge with value `1` on a finite
`3`-edge-connected graph bounds `frankNumber G ≤ m`. -/
theorem frankNumber_le_of_forall_exists_isAllPositiveKFlow_eq_one [Finite V] {G : SimpleGraph V}
    {m : ℕ} (hm : 1 ≤ m) (hG : G.IsEdgeConnected 3) (O : Fin m → Orientation G)
    (k : Fin m → ℕ) (f : Fin m → G.edgeSet → ℤ)
    (hf : ∀ j, IsAllPositiveKFlow G (k j) (O j) (f j))
    (hcov : ∀ e : G.edgeSet, ∃ j, f j e = 1) :
    frankNumber G ≤ m :=
  HasFrankFamily.frankNumber_le
    ((hasFrankFamily_iff G m).mpr
      ⟨O, isFrankFamily_of_forall_exists_isAllPositiveKFlow_eq_one hm hG O k f hf hcov⟩)

end CutBalanceAndDeletability

/-! ### 3. Preliminaries Flow Bridges (`\label{t:8flow}`, `\label{t:6flow}`, `\label{f:Abel}`) -/

section FlowBridges

variable {V : Type u}

/-- **Jaeger's 8-Flow Theorem (`\label{t:8flow}`)**: every finite simple graph with no bridges
admits a nowhere-zero integer `8`-flow. -/
theorem exists_isNowhereZeroKFlow_eight_of_forall_not_isBridge [Finite V] (G : SimpleGraph V)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ (O : Orientation G) (v : G.edgeSet → ℤ), IsNowhereZeroKFlow G 8 O v :=
  (exists_isNowhereZeroKFlow_iff G 8).mpr (G.exists_isIntKFlow_eight_of_forall_not_isBridge hbr)

/-- **Jaeger's 8-Flow Theorem (`2`-edge-connected form)**: every finite `2`-edge-connected simple
graph admits a nowhere-zero integer `8`-flow. -/
theorem exists_isNowhereZeroKFlow_eight_of_isEdgeConnected_two [Finite V] (G : SimpleGraph V)
    (hG : G.IsEdgeConnected 2) :
    ∃ (O : Orientation G) (v : G.edgeSet → ℤ), IsNowhereZeroKFlow G 8 O v :=
  (exists_isNowhereZeroKFlow_iff G 8).mpr (G.exists_isIntKFlow_eight_of_isEdgeConnected_two hG)

/-- Every finite `2`-edge-connected simple graph admits an all-positive nowhere-zero `8`-flow. -/
theorem exists_isAllPositiveKFlow_eight_of_isEdgeConnected_two [Finite V] (G : SimpleGraph V)
    (hG : G.IsEdgeConnected 2) :
    ∃ (O : Orientation G) (v : G.edgeSet → ℤ), IsAllPositiveKFlow G 8 O v :=
  (exists_isAllPositiveKFlow_iff_exists_isNowhereZeroKFlow G 8).mpr
    (exists_isNowhereZeroKFlow_eight_of_isEdgeConnected_two G hG)

/-- **Seymour's 6-Flow Theorem (`\label{t:6flow}`)**: every finite simple graph with no bridges
admits a nowhere-zero integer `6`-flow. -/
theorem exists_isNowhereZeroKFlow_six_of_forall_not_isBridge [Finite V] (G : SimpleGraph V)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ (O : Orientation G) (v : G.edgeSet → ℤ), IsNowhereZeroKFlow G 6 O v :=
  (exists_isNowhereZeroKFlow_iff G 6).mpr (G.exists_isIntKFlow_six_of_forall_not_isBridge hbr)

/-- **Seymour's 6-Flow Theorem (`2`-edge-connected form)**: every finite `2`-edge-connected simple
graph admits a nowhere-zero integer `6`-flow. -/
theorem exists_isNowhereZeroKFlow_six_of_isEdgeConnected_two [Finite V] (G : SimpleGraph V)
    (hG : G.IsEdgeConnected 2) :
    ∃ (O : Orientation G) (v : G.edgeSet → ℤ), IsNowhereZeroKFlow G 6 O v :=
  (exists_isNowhereZeroKFlow_iff G 6).mpr (G.exists_isIntKFlow_six_of_isEdgeConnected_two hG)

/-- **Fact 2.3 (`\label{f:Abel}`, finite Abelian group order invariance)**: existence of a
nowhere-zero `H`-flow depends only on `Fintype.card H`. -/
theorem exists_isNowhereZeroGroupFlow_iff_of_card_eq [Finite V] (G : SimpleGraph V)
    {H : Type w} [AddCommGroup H] [Fintype H] {H' : Type w'} [AddCommGroup H'] [Fintype H']
    (hcard : Fintype.card H = Fintype.card H') :
    (∃ (O : Orientation G) (f : G.edgeSet → H), IsNowhereZeroGroupFlow G H O f) ↔
      (∃ (O : Orientation G) (g : G.edgeSet → H'), IsNowhereZeroGroupFlow G H' O g) := by
  rw [exists_isNowhereZeroGroupFlow_iff G H, exists_isNowhereZeroGroupFlow_iff G H']
  exact G.exists_isNowhereZeroFlow_iff_of_card_eq hcard

/-- **Tutte's group-flow / `k`-flow equivalence**: `G` admits a nowhere-zero `H`-flow iff it
admits a nowhere-zero integer `k`-flow, where `k = Fintype.card H ≥ 2`. -/
theorem exists_isNowhereZeroGroupFlow_iff_exists_isNowhereZeroKFlow [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) {H : Type w} [AddCommGroup H] [Fintype H]
    (hcard : Fintype.card H = k) :
    (∃ (O : Orientation G) (f : G.edgeSet → H), IsNowhereZeroGroupFlow G H O f) ↔
      (∃ (O : Orientation G) (v : G.edgeSet → ℤ), IsNowhereZeroKFlow G k O v) := by
  rw [exists_isNowhereZeroGroupFlow_iff G H, exists_isNowhereZeroKFlow_iff G k]
  exact G.exists_isNowhereZeroFlow_iff_exists_isIntKFlow hk hcard

/-- Every finite `2`-edge-connected simple graph admits a nowhere-zero `(Fin 3 → ZMod 2)`-flow. -/
theorem exists_isNowhereZeroGroupFlow_fin_three_zmod2_of_isEdgeConnected_two [Finite V]
    (G : SimpleGraph V) (hG : G.IsEdgeConnected 2) :
    ∃ (O : Orientation G) (f : G.edgeSet → Fin 3 → ZMod 2),
      IsNowhereZeroGroupFlow G (Fin 3 → ZMod 2) O f :=
  (exists_isNowhereZeroGroupFlow_iff G (Fin 3 → ZMod 2)).mpr
    (G.exists_isNowhereZeroFlow_fin_three_zmod2_of_isEdgeConnected_two hG)

/-- **Tait–Tutte Theorem**: a finite `3`-regular simple graph is properly `3`-edge-colorable iff it
admits a nowhere-zero integer `4`-flow. -/
theorem nonempty_lineGraph_coloring_fin3_iff_exists_isNowhereZeroKFlow_four [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) :
    Nonempty (G.lineGraph.Coloring (Fin 3)) ↔
      ∃ (O : Orientation G) (v : G.edgeSet → ℤ), IsNowhereZeroKFlow G 4 O v := by
  rw [exists_isNowhereZeroKFlow_iff G 4]
  exact G.nonempty_lineGraph_coloring_fin3_iff_exists_isIntKFlow_four hreg

end FlowBridges

/-! ### 4. Theorem 2.2 (`\label{4ff2}`), Tutte 4-Flow Corollaries (`\label{Tutte}`), and `K₄` -/

section FourFlowTheorem

variable {V : Type u}

private def coordSupportSubgraph (G : SimpleGraph V) (act : G.edgeSet → Prop) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, act ⟨s(u, v), G.mem_edgeSet.mpr h⟩
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

private theorem coordSupportSubgraph_le (G : SimpleGraph V) (act : G.edgeSet → Prop) :
    coordSupportSubgraph G act ≤ G := fun _ _ h ↦ h.1

private theorem isEven_coordSupportSubgraph [Finite V] (G : SimpleGraph V)
    {o : (Graph.ofSimpleGraph G).Orientation} {φ : E(Graph.ofSimpleGraph G) → ZMod 2}
    (hflow : o.IsFlow φ) :
    (Graph.ofSimpleGraph (coordSupportSubgraph G fun e ↦
      φ ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩ ≠ 0)).IsEven := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let act : G.edgeSet → Prop := fun e ↦
    φ ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩ ≠ 0
  let H := coordSupportSubgraph G act
  let _ : DecidableRel H.Adj := Classical.decRel _
  let _ : DecidableRel G.Adj := Classical.decRel _
  rw [Graph.isEven_iff_forall_even_degree]
  intro x _
  rw [Graph.degree_ofSimpleGraph]
  have hflow_x : (∑ e : E(Graph.ofSimpleGraph G) with (Graph.ofSimpleGraph G).Inc e.1 x,
      o.outwardVal φ
        ⟨x, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ x)⟩ e) = 0 :=
    (o.isFlow_iff_sum_outwardVal_inc_eq_zero φ).mp hflow
      ⟨x, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ x)⟩
  have hmod2 : ∀ a : ZMod 2, -a = a := by decide
  have hout_eq : ∀ e : E(Graph.ofSimpleGraph G),
      (Graph.ofSimpleGraph G).Inc e.1 x →
      o.outwardVal φ
        ⟨x, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ x)⟩ e = φ e := by
    intro e hinc
    have hne : o.tail e ≠ o.head e := fun h ↦
      (Graph.ofSimpleGraph G).not_isLoopAt e.1 (o.tail e).1
        ((o.tail_eq_head_iff_isLoopAt e).mp h)
    rcases hinc.eq_or_eq_of_isLink (o.isLink e) with ht | hh
    · exact o.outwardVal_eq_of_tail φ (Subtype.ext ht.symm)
        fun h ↦ hne ((Subtype.ext ht.symm).trans h.symm)
    · rw [o.outwardVal_eq_of_head φ
        (fun h ↦ hne (h.trans (Subtype.ext hh.symm).symm)) (Subtype.ext hh.symm), hmod2]
  have hsum_phi : (∑ e : E(Graph.ofSimpleGraph G) with (Graph.ofSimpleGraph G).Inc e.1 x,
      φ e) = 0 := by
    calc (∑ e : E(Graph.ofSimpleGraph G) with (Graph.ofSimpleGraph G).Inc e.1 x, φ e)
        = ∑ e : E(Graph.ofSimpleGraph G) with (Graph.ofSimpleGraph G).Inc e.1 x,
            o.outwardVal φ
              ⟨x, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ x)⟩ e :=
          Finset.sum_congr rfl fun e he ↦ (hout_eq e (Finset.mem_filter.mp he).2).symm
      _ = 0 := hflow_x
  let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  let I : Finset E(Graph.ofSimpleGraph G) :=
    Finset.univ.filter fun e ↦ (Graph.ofSimpleGraph G).Inc e.1 x ∧ φ e ≠ 0
  have hsum_I : (∑ _ ∈ I, (1 : ZMod 2)) = 0 := by
    have hsplit : (∑ e : E(Graph.ofSimpleGraph G) with (Graph.ofSimpleGraph G).Inc e.1 x, φ e) =
        ∑ e ∈ I, (1 : ZMod 2) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hinc : (Graph.ofSimpleGraph G).Inc e.1 x
      · by_cases hnz : φ e = 0
        · simp [hinc, hnz]
        · have hone : φ e = 1 := by
            rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (φ e) with h0 | h1
            · exact False.elim (hnz h0)
            · exact h1
          simp [hinc, hone]
      · simp [hinc]
    rw [← hsplit, hsum_phi]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hsum_I
  have hcard_eq : H.degree x = I.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y hy ↦ ⟨s(x, y), ?_⟩) ?_ ?_ ?_
    · rw [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet]
      exact coordSupportSubgraph_le G act ((SimpleGraph.mem_neighborFinset H x y).mp hy)
    · intro y hy
      obtain ⟨hxy, hact⟩ := (SimpleGraph.mem_neighborFinset H x y).mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(Graph.inc_ofSimpleGraph G).mpr ⟨hxy, Sym2.mem_mk_left x y⟩, hact⟩⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have hs : s(x, y₁) = s(x, y₂) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · exfalso
        have hadj : G.Adj x y₂ :=
          coordSupportSubgraph_le G act ((SimpleGraph.mem_neighborFinset H x y₂).mp hy₂)
        rw [← h1] at hadj
        exact G.loopless.irrefl x hadj
    · intro e he
      have he_fil := Finset.mem_filter.mp he
      have hinc : (Graph.ofSimpleGraph G).Inc e.1 x := he_fil.2.1
      rw [Graph.inc_ofSimpleGraph] at hinc
      obtain ⟨he_edge, hx_mem⟩ := hinc
      rcases e with ⟨d, hd⟩
      induction d using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := he_edge
        rcases Sym2.mem_iff.mp hx_mem with hxa | hxb
        · subst hxa
          refine ⟨b, (SimpleGraph.mem_neighborFinset H x b).mpr ⟨hadj, he_fil.2.2⟩, rfl⟩
        · subst hxb
          refine ⟨a, (SimpleGraph.mem_neighborFinset H x a).mpr ⟨hadj.symm, ?_⟩,
            Subtype.ext Sym2.eq_swap⟩
          simpa [act, Sym2.eq_swap] using he_fil.2.2
  rw [hcard_eq]
  exact even_iff_two_dvd.mpr hsum_I

private theorem exists_unit_flow_on_coordSupport [Finite V] (G : SimpleGraph V)
    (o₀ : (Graph.ofSimpleGraph G).Orientation) {φ : E(Graph.ofSimpleGraph G) → ZMod 2}
    (hflow : o₀.IsFlow φ) :
    ∃ δ : E(Graph.ofSimpleGraph G) → ℤ,
      o₀.IsFlow δ ∧ ∀ e, (φ e = 0 → δ e = 0) ∧ (φ e ≠ 0 → δ e = 1 ∨ δ e = -1) := by
  classical
  let act : G.edgeSet → Prop := fun e ↦
    φ ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩ ≠ 0
  let H := coordSupportSubgraph G act
  have heven := isEven_coordSupportSubgraph G hflow
  obtain ⟨oH, hoH⟩ := heven.exists_eulerian_orientation
  have hmemH : ∀ e : E(Graph.ofSimpleGraph G), φ e ≠ 0 →
      e.1 ∈ E(Graph.ofSimpleGraph H) := by
    intro e hnz
    rw [Graph.edgeSet_ofSimpleGraph]
    rcases e with ⟨d, hd⟩
    induction d using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := (Graph.edgeSet_ofSimpleGraph G).subset hd
      exact ⟨hadj, hnz⟩
  let δ : E(Graph.ofSimpleGraph G) → ℤ := fun e ↦
    if h : φ e ≠ 0 then
      if (oH.tail ⟨e.1, hmemH e h⟩).1 = (o₀.tail e).1 then 1 else -1
    else 0
  have hδ_val : ∀ e, (φ e = 0 → δ e = 0) ∧ (φ e ≠ 0 → δ e = 1 ∨ δ e = -1) := by
    intro e
    constructor
    · intro hz; simp [δ, hz]
    · intro hnz
      dsimp only [δ]
      rw [dite_eq_left hnz]
      by_cases h : (oH.tail ⟨e.1, hmemH e hnz⟩).1 = (o₀.tail e).1
      · left; exact ite_eq_left h
      · right; exact ite_eq_right h
  have hout_eq : ∀ (v : V(Graph.ofSimpleGraph G)) (e : E(Graph.ofSimpleGraph G))
      (h : φ e ≠ 0),
      o₀.outwardVal δ
        ⟨v.1, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ v.1)⟩ e =
      oH.outwardVal (fun _ ↦ (1 : ℤ))
        ⟨v.1, (Graph.vertexSet_ofSimpleGraph H).symm.subset (Set.mem_univ v.1)⟩
        ⟨e.1, hmemH e h⟩ := by
    intro v e hnz
    let eH : E(Graph.ofSimpleGraph H) := ⟨e.1, hmemH e hnz⟩
    let vG : V(Graph.ofSimpleGraph G) :=
      ⟨v.1, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ v.1)⟩
    let vH : V(Graph.ofSimpleGraph H) :=
      ⟨v.1, (Graph.vertexSet_ofSimpleGraph H).symm.subset (Set.mem_univ v.1)⟩
    have hδe : δ e = if (oH.tail eH).1 = (o₀.tail e).1 then 1 else -1 := dite_eq_left hnz
    have hne₀ : (o₀.tail e).1 ≠ (o₀.head e).1 := fun h ↦
      (Graph.ofSimpleGraph G).not_isLoopAt e.1 (o₀.tail e).1
        ((o₀.tail_eq_head_iff_isLoopAt e).mp (Subtype.ext h))
    have hneH : (oH.tail eH).1 ≠ (oH.head eH).1 := fun h ↦
      (Graph.ofSimpleGraph H).not_isLoopAt eH.1 (oH.tail eH).1
        ((oH.tail_eq_head_iff_isLoopAt eH).mp (Subtype.ext h))
    have hlink₀ := o₀.isLink e
    have hlinkH := oH.isLink eH
    have he₀ : e.1 = s((o₀.tail e).1, (o₀.head e).1) :=
      ((Graph.ofSimpleGraph_isLink G e.1 (o₀.tail e).1 (o₀.head e).1).mp hlink₀).1
    have heH_eq : eH.1 = s((oH.tail eH).1, (oH.head eH).1) :=
      ((Graph.ofSimpleGraph_isLink H eH.1 (oH.tail eH).1 (oH.head eH).1).mp hlinkH).1
    have hsym : s((oH.tail eH).1, (oH.head eH).1) = s((o₀.tail e).1, (o₀.head e).1) :=
      heH_eq.symm.trans he₀
    rcases Sym2.eq_iff.mp hsym with ⟨ht, hh⟩ | ⟨hth, hht⟩
    · have hδ1 : δ e = 1 := by rw [hδe, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
      by_cases htv : o₀.tail e = vG
      · have htv' : oH.tail eH = vH := Subtype.ext (ht.trans (congrArg Subtype.val htv))
        have hhv : o₀.head e ≠ vG := fun h ↦ hne₀ (congrArg Subtype.val (htv.trans h.symm))
        have hhv' : oH.head eH ≠ vH := fun h ↦ hneH (congrArg Subtype.val (htv'.trans h.symm))
        rw [o₀.outwardVal_eq_of_tail δ htv hhv, oH.outwardVal_eq_of_tail _ htv' hhv', hδ1]
      · have htv' : oH.tail eH ≠ vH :=
          fun h ↦ htv (Subtype.ext (ht.symm.trans (congrArg Subtype.val h)))
        by_cases hhv : o₀.head e = vG
        · have hhv' : oH.head eH = vH := Subtype.ext (hh.trans (congrArg Subtype.val hhv))
          rw [o₀.outwardVal_eq_of_head δ htv hhv, oH.outwardVal_eq_of_head _ htv' hhv', hδ1]
        · have hhv' : oH.head eH ≠ vH :=
            fun h ↦ hhv (Subtype.ext (hh.symm.trans (congrArg Subtype.val h)))
          rw [o₀.outwardVal_def, oH.outwardVal_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h htv),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hhv),
            ite_eq_right_iff.mpr (fun h ↦ absurd h htv'),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hhv')]
    · have hnt : (oH.tail eH).1 ≠ (o₀.tail e).1 := fun h ↦ hne₀ (h.symm.trans hth)
      have hδm1 : δ e = -1 := by rw [hδe, ite_eq_right_iff.mpr (fun h ↦ absurd h hnt)]
      by_cases htv : o₀.tail e = vG
      · have hhv' : oH.head eH = vH := Subtype.ext (hht.trans (congrArg Subtype.val htv))
        have htv' : oH.tail eH ≠ vH := fun h ↦ hneH (congrArg Subtype.val (h.trans hhv'.symm))
        have hhv : o₀.head e ≠ vG := fun h ↦ hne₀ (congrArg Subtype.val (htv.trans h.symm))
        rw [o₀.outwardVal_eq_of_tail δ htv hhv, oH.outwardVal_eq_of_head _ htv' hhv', hδm1]
      · have hhv' : oH.head eH ≠ vH :=
          fun h ↦ htv (Subtype.ext (hht.symm.trans (congrArg Subtype.val h)))
        by_cases hhv : o₀.head e = vG
        · have htv' : oH.tail eH = vH := Subtype.ext (hth.trans (congrArg Subtype.val hhv))
          rw [o₀.outwardVal_eq_of_head δ htv hhv, oH.outwardVal_eq_of_tail _ htv' hhv', hδm1,
            neg_neg]
        · have htv' : oH.tail eH ≠ vH :=
            fun h ↦ hhv (Subtype.ext (hth.symm.trans (congrArg Subtype.val h)))
          rw [o₀.outwardVal_def, oH.outwardVal_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h htv),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hhv),
            ite_eq_right_iff.mpr (fun h ↦ absurd h htv'),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hhv')]
  have hflow_δ : o₀.IsFlow δ := by
    let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
    let _ : Fintype E(Graph.ofSimpleGraph H) := Fintype.ofFinite _
    rw [o₀.isFlow_def]
    intro v
    have heul := (oH.isFlow_def _).mp ((oH.isEulerian_def).mp hoH)
      ⟨v.1, (Graph.vertexSet_ofSimpleGraph H).symm.subset (Set.mem_univ v.1)⟩
    rw [← neg_eq_zero, ← o₀.sum_outwardVal_eq_neg_boundary]
    have hsumH : (∑ eH : E(Graph.ofSimpleGraph H),
        oH.outwardVal (fun _ ↦ (1 : ℤ))
          ⟨v.1, (Graph.vertexSet_ofSimpleGraph H).symm.subset (Set.mem_univ v.1)⟩ eH) = 0 := by
      rw [oH.sum_outwardVal_eq_neg_boundary, heul, neg_zero]
    rw [← hsumH]
    let ι : E(Graph.ofSimpleGraph H) → E(Graph.ofSimpleGraph G) := fun eH ↦
      ⟨eH.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset
        (SimpleGraph.edgeSet_mono (coordSupportSubgraph_le G act)
          ((Graph.edgeSet_ofSimpleGraph H).subset eH.2))⟩
    have hinj : Function.Injective ι := by
      intro a b h
      exact Subtype.ext (congrArg (fun x : E(Graph.ofSimpleGraph G) ↦ x.1) h)
    have hmem_image : ∀ e : E(Graph.ofSimpleGraph G),
        e ∉ Finset.univ.image ι →
          o₀.outwardVal δ
            ⟨v.1, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ v.1)⟩ e = 0 := by
      intro e hnot
      have hphi0 : φ e = 0 := by
        by_contra hnz
        exact hnot (Finset.mem_image.mpr
          ⟨⟨e.1, hmemH e hnz⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      have hδ0 : δ e = 0 := (hδ_val e).1 hphi0
      rw [o₀.outwardVal_def]
      simp [hδ0]
    have hv_eq : (⟨v.1, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ v.1)⟩ :
        V(Graph.ofSimpleGraph G)) = v := Subtype.ext rfl
    calc (∑ e : E(Graph.ofSimpleGraph G), o₀.outwardVal δ v e)
        = ∑ e : E(Graph.ofSimpleGraph G), o₀.outwardVal δ
            ⟨v.1, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ v.1)⟩ e := by
          simp only [hv_eq]
      _ = ∑ e ∈ Finset.univ.image ι, o₀.outwardVal δ
            ⟨v.1, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ v.1)⟩ e :=
          (Finset.sum_subset (Finset.subset_univ _) fun e _ hnot ↦ hmem_image e hnot).symm
      _ = ∑ eH : E(Graph.ofSimpleGraph H), o₀.outwardVal δ
            ⟨v.1, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ v.1)⟩ (ι eH) :=
          Finset.sum_image (fun a _ b _ h ↦ hinj h)
      _ = ∑ eH : E(Graph.ofSimpleGraph H),
            oH.outwardVal (fun _ ↦ (1 : ℤ))
              ⟨v.1, (Graph.vertexSet_ofSimpleGraph H).symm.subset (Set.mem_univ v.1)⟩ eH := by
          refine Finset.sum_congr rfl fun eH _ ↦ ?_
          have hphi_nz : φ (ι eH) ≠ 0 := by
            have heH' := (Graph.edgeSet_ofSimpleGraph H).subset eH.2
            rcases eH with ⟨d, hd⟩
            induction d using Sym2.ind with
            | _ a b => exact heH'.2
          exact hout_eq v (ι eH) hphi_nz
  exact ⟨δ, hflow_δ, hδ_val⟩

/-- **Theorem 2.2 (upper bound, under `3`-edge-connectivity)**: any finite `3`-edge-connected
simple graph admitting a nowhere-zero `4`-flow satisfies `frankNumber G ≤ 2`. -/
theorem frankNumber_le_two_of_isNowhereZeroKFlow_four [Finite V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 3)
    (h4 : ∃ (O : Orientation G) (v : G.edgeSet → ℤ), IsNowhereZeroKFlow G 4 O v) :
    frankNumber G ≤ 2 := by
  obtain ⟨O₀, φ, hφ⟩ :=
    (exists_isNowhereZeroGroupFlow_iff_exists_isNowhereZeroKFlow G (by decide : 2 ≤ 4)
      (H := ZMod 2 × ZMod 2) (by decide)).mpr h4
  let o₀ := toGraphOrientation G O₀
  have hφ' : o₀.IsNowhereZeroFlow (toEdgeFn G φ) := (isNowhereZeroGroupFlow_iff _ _ _ _).mp hφ
  obtain ⟨hφ_flow, hφ_nz⟩ := (o₀.isNowhereZeroFlow_def _).mp hφ'
  let φ₁ : E(Graph.ofSimpleGraph G) → ZMod 2 := fun e ↦ (toEdgeFn G φ e).1
  let φ₂ : E(Graph.ofSimpleGraph G) → ZMod 2 := fun e ↦ (toEdgeFn G φ e).2
  have hφ₁_flow : o₀.IsFlow φ₁ := hφ_flow.map (AddMonoidHom.fst (ZMod 2) (ZMod 2))
  have hφ₂_flow : o₀.IsFlow φ₂ := hφ_flow.map (AddMonoidHom.snd (ZMod 2) (ZMod 2))
  obtain ⟨δ₁, hδ₁_flow, hδ₁_val⟩ := exists_unit_flow_on_coordSupport G o₀ hφ₁_flow
  obtain ⟨δ₂, hδ₂_flow, hδ₂_val⟩ := exists_unit_flow_on_coordSupport G o₀ hφ₂_flow
  let u₁ : E(Graph.ofSimpleGraph G) → ℤ := δ₁ + (2 : ℤ) • δ₂
  let u₂ : E(Graph.ofSimpleGraph G) → ℤ := (2 : ℤ) • δ₁ - δ₂
  have hu₁_flow : o₀.IsFlow u₁ := hδ₁_flow.add (hδ₂_flow.zsmul 2)
  have hu₂_flow : o₀.IsFlow u₂ := (hδ₁_flow.zsmul 2).sub hδ₂_flow
  have hu_prop : ∀ e : E(Graph.ofSimpleGraph G),
      u₁ e ≠ 0 ∧ |u₁ e| < 4 ∧ u₂ e ≠ 0 ∧ |u₂ e| < 4 ∧ (|u₁ e| = 1 ∨ |u₂ e| = 1) := by
    intro e
    have hnz : φ₁ e ≠ 0 ∨ φ₂ e ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hφ_nz e (Prod.ext hboth.1 hboth.2)
    change δ₁ e + 2 * δ₂ e ≠ 0 ∧ |δ₁ e + 2 * δ₂ e| < 4 ∧
      2 * δ₁ e - δ₂ e ≠ 0 ∧ |2 * δ₁ e - δ₂ e| < 4 ∧
      (|δ₁ e + 2 * δ₂ e| = 1 ∨ |2 * δ₁ e - δ₂ e| = 1)
    rcases eq_or_ne (φ₁ e) 0 with h1z | h1nz <;> rcases eq_or_ne (φ₂ e) 0 with h2z | h2nz
    · exact False.elim (hnz.elim (fun h ↦ h h1z) (fun h ↦ h h2z))
    · have h1 := (hδ₁_val e).1 h1z
      rcases (hδ₂_val e).2 h2nz with h2 | h2 <;> simp [h1, h2]
    · have h2 := (hδ₂_val e).1 h2z
      rcases (hδ₁_val e).2 h1nz with h1 | h1 <;> simp [h1, h2]
    · rcases (hδ₁_val e).2 h1nz with h1 | h1 <;> rcases (hδ₂_val e).2 h2nz with h2 | h2 <;>
        simp [h1, h2]
  let v₁ : G.edgeSet → ℤ := ofEdgeFn G u₁
  let v₂ : G.edgeSet → ℤ := ofEdgeFn G u₂
  have hv₁_nz : IsNowhereZeroKFlow G 4 O₀ v₁ := by
    rw [isNowhereZeroKFlow_iff, Graph.Orientation.isIntKFlow_def,
      Graph.Orientation.isNowhereZeroFlow_def, toEdgeFn_ofEdgeFn]
    exact ⟨⟨hu₁_flow, fun e ↦ (hu_prop e).1⟩, fun e ↦ (hu_prop e).2.1⟩
  have hv₂_nz : IsNowhereZeroKFlow G 4 O₀ v₂ := by
    rw [isNowhereZeroKFlow_iff, Graph.Orientation.isIntKFlow_def,
      Graph.Orientation.isNowhereZeroFlow_def, toEdgeFn_ofEdgeFn]
    exact ⟨⟨hu₂_flow, fun e ↦ (hu_prop e).2.2.1⟩, fun e ↦ (hu_prop e).2.2.2.1⟩
  let O₁ := toAllPositiveOrientation G O₀ v₁
  let f₁ := toAllPositiveVal G v₁
  let O₂ := toAllPositiveOrientation G O₀ v₂
  let f₂ := toAllPositiveVal G v₂
  have hf₁ : IsAllPositiveKFlow G 4 O₁ f₁ := isAllPositiveKFlow_toAllPositive hv₁_nz
  have hf₂ : IsAllPositiveKFlow G 4 O₂ f₂ := isAllPositiveKFlow_toAllPositive hv₂_nz
  have hcov : ∀ e : G.edgeSet, ∃ j : Fin 2, (![f₁, f₂] j) e = 1 := by
    intro e
    let e' : E(Graph.ofSimpleGraph G) := ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩
    rcases (hu_prop e').2.2.2.2 with h1 | h2
    · exact ⟨0, by simpa [f₁, v₁, toAllPositiveVal_apply, ofEdgeFn_apply] using h1⟩
    · exact ⟨1, by simpa [f₂, v₂, toAllPositiveVal_apply, ofEdgeFn_apply] using h2⟩
  simpa using frankNumber_le_of_forall_exists_isAllPositiveKFlow_eq_one
    (by decide : 1 ≤ 2) hG ![O₁, O₂] ![4, 4] ![f₁, f₂]
    (fun j ↦ by fin_cases j <;> assumption) hcov

/-- **Theorem 2.2 (`\label{4ff2}`)**: any finite simple graph of edge-connectivity `3` admitting a
nowhere-zero `4`-flow has exact Frank number `2`. -/
theorem frankNumber_eq_two_of_isNowhereZeroKFlow_four [Finite V] {G : SimpleGraph V}
    (hG : G.edgeConnectivity = 3)
    (h4 : ∃ (O : Orientation G) (v : G.edgeSet → ℤ), IsNowhereZeroKFlow G 4 O v) :
    frankNumber G = 2 := by
  obtain ⟨h3, -, hge2⟩ := two_le_frankNumber_of_edgeConnectivity_eq_three hG
  exact le_antisymm (frankNumber_le_two_of_isNowhereZeroKFlow_four h3 h4) hge2

/-- Every finite `3`-regular simple graph of edge-connectivity `3` that is `3`-edge-colorable
has Frank number `2`. -/
theorem frankNumber_eq_two_of_isRegularOfDegree_three_coloring [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.edgeConnectivity = 3) (hreg : G.IsRegularOfDegree 3)
    (hcol : Nonempty (G.lineGraph.Coloring (Fin 3))) :
    frankNumber G = 2 :=
  frankNumber_eq_two_of_isNowhereZeroKFlow_four hG
    ((nonempty_lineGraph_coloring_fin3_iff_exists_isNowhereZeroKFlow_four G hreg).mp hcol)

/-- **Conditional bound from Tutte's 4-flow conjecture (`\label{Tutte}`)**: assuming Tutte's
`4`-flow conjecture, every finite `3`-edge-connected Petersen-minor-free simple graph satisfies
`frankNumber G ≤ 2`. -/
theorem frankNumber_le_two_of_tutteFourFlowConjecture [Finite V]
    (hT : SimpleGraph.TutteFourFlowConjecture) {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 3) (hmin : ¬ SimpleGraph.IsMinor SimpleGraph.petersenGraph G) :
    frankNumber G ≤ 2 := by
  have h2 : G.IsEdgeConnected 2 := fun u v ↦ (hG u v).anti (by norm_num)
  have hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := fun e _ ↦
    SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mp h2 e
  exact frankNumber_le_two_of_isNowhereZeroKFlow_four hG
    ((exists_isNowhereZeroKFlow_iff G 4).mpr (hT.exists_isIntKFlow_four G hbr hmin))

/-- **Conditional exact formula from Tutte's 4-flow conjecture (`\label{Tutte}`)**: assuming
Tutte's `4`-flow conjecture, every finite Petersen-minor-free simple graph of edge-connectivity `3`
has Frank number `2`. -/
theorem frankNumber_eq_two_of_tutteFourFlowConjecture [Finite V]
    (hT : SimpleGraph.TutteFourFlowConjecture) {G : SimpleGraph V}
    (hG : G.edgeConnectivity = 3) (hmin : ¬ SimpleGraph.IsMinor SimpleGraph.petersenGraph G) :
    frankNumber G = 2 := by
  obtain ⟨h3, -, hge2⟩ := two_le_frankNumber_of_edgeConnectivity_eq_three hG
  exact le_antisymm (frankNumber_le_two_of_tutteFourFlowConjecture hT h3 hmin) hge2

/-- Assuming Tutte's `4`-flow conjecture, every finite `3`-edge-connected simple graph with
`3 ≤ frankNumber G` must contain the Petersen graph as a minor. -/
theorem isMinor_petersenGraph_of_tutteFourFlowConjecture_of_three_le_frankNumber [Finite V]
    (hT : SimpleGraph.TutteFourFlowConjecture) {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 3) (h3 : 3 ≤ frankNumber G) :
    SimpleGraph.IsMinor SimpleGraph.petersenGraph G := by
  by_contra hmin
  have hle : frankNumber G ≤ 2 := frankNumber_le_two_of_tutteFourFlowConjecture hT hG hmin
  have : (3 : ℕ∞) ≤ 2 := h3.trans hle
  norm_num at this

/-- Exact Frank number witness on `K₄`: `frankNumber (⊤ : SimpleGraph (Fin 4)) = 2`. -/
theorem frankNumber_completeGraph_four : frankNumber (⊤ : SimpleGraph (Fin 4)) = 2 := by
  obtain ⟨_, -, -, h4⟩ := SimpleGraph.exists_isIntKFlow_four_completeGraph_fin4
  obtain ⟨heq, -⟩ := two_le_frankNumber_completeGraph_four
  exact frankNumber_eq_two_of_isNowhereZeroKFlow_four heq
    ((exists_isNowhereZeroKFlow_iff _ 4).mpr h4)

end FourFlowTheorem

end Papers.arxiv_2305_19050
