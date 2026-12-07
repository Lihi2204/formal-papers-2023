module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Lledó, Ignacio Sevillano,
   "Geometric and spectral analysis on weighted digraphs", arXiv:2305.16773 (v2),
   https://arxiv.org/abs/2305.16773, DOI: https://doi.org/10.1016/j.laa.2024.01.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16773.Compression
public import Papers.arxiv_2305_16773.ZeroSpectrum
public import Papers.arxiv_2305_16773.AcyclicSpectrum
public import Papers.arxiv_2305_16773.Flows

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Flow Example, Non-Degenerate Witnesses, and Source-Statement Counterexamples

Concrete transportation-network flow computations, non-degenerate intended-domain witnesses, and
source-statement discrepancy counterexamples for *Geometric and spectral analysis on weighted
digraphs* (`arXiv:2305.16773v2`):

1. Example `\label{fig:exa:flow}` (`flowExa`): 4-vertex transportation network with incidence
   matrix, 3-dimensional `(x, y)`-flow space, cut capacity `9 = ⟪1_X, L⁻ 1_X⟫`, and flow value
   `3 = -⟪d 1_x, η / c⟫ = -⟪d 1_X, η / c⟫`.
2. Source-statement discrepancy counterexamples: coincident source/sink multiplicity
   double-counting on the 3-cycle (`prop_spec_par_counterexample_of_coincident_source_sink`),
   flow-value formula discrepancy under a source self-loop (`flow_val_counterexample_of_selfLoop`)
   and an incoming source arc (`flow_val_counterexample_of_inArc`), and `0 ∈ σ(L⁺)` on acyclic
   combinatorial `P₂` (`zero_mem_spectrum_ofCombinatorial_acyclic`).
3. Non-degenerate witnesses: constant unit circulation on `cycleThree`
   (`cycleThree_unitEta3_isCirculation`) and bidirectional 2-vertex unoriented specialization
   (`symmetricTwoVert`, `symmetricTwoVert_lapIn_eq_lapOut`).

## Source correspondence

- `main.tex`:
  - `\label{fig:exa:flow}`, `\label{fig:exa:flow:mat}` (lines 1961–2035): `flowExa`,
    `flowExaCap`, `flowExaV1`–`flowExaV3`, `flowExaEta`, and associated results.
  - Formalization-note counterexamples (`prop:spec_par` line 1492, `sec:flows` (ii) line 1947,
    abstract line 763 / introduction line 831):
    `prop_spec_par_counterexample_of_coincident_source_sink`,
    `flow_val_counterexample_of_selfLoop`, `flow_val_counterexample_of_inArc`,
    `zero_mem_spectrum_ofCombinatorial_acyclic`.
  - Non-degenerate witnesses (`eq:kirchhoff`, `cor:lap_exp`):
    `cycleThree_unitEta3_isCirculation`, `symmetricTwoVert`,
    `symmetricTwoVert_lapIn_eq_lapOut`.
-/

public section

namespace Papers.arxiv_2305_16773

open Finset WeightedDigraph
open scoped Matrix

section PrivateHelpers

private theorem mem_of_closed_in_of_reaches {V A : Type*} {G : WeightedDigraph V A} {U : Set V}
    (hclosed : ∀ a : A, G.graph.tgt a ∈ U → G.graph.src a ∈ U) {u v : V} (hv : v ∈ U)
    (hreach : G.Reaches u v) : u ∈ U := by
  rw [WeightedDigraph.reaches_iff] at hreach
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | @head x y hxy _ ih =>
    obtain ⟨a, rfl, rfl⟩ := (G.adjDigraph_adj x y).mp hxy
    exact hclosed a ih

private theorem isSourceSCC_of_closed_in {V A : Type*} {G : WeightedDigraph V A} {U : Set V}
    {u₀ : V} (hu₀ : u₀ ∈ U) (hclosed : ∀ a : A, G.graph.tgt a ∈ U → G.graph.src a ∈ U)
    (hmut : ∀ u ∈ U, G.Reaches u₀ u ∧ G.Reaches u u₀) : G.IsSourceSCC U := by
  refine WeightedDigraph.isSourceSCC_iff.mpr ⟨⟨G.adjDigraph.toSCC u₀, ?_⟩, hclosed⟩
  ext v
  simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, ← WeightedDigraph.reaches_iff]
  exact ⟨fun hv ↦ mem_of_closed_in_of_reaches hclosed hu₀ hv.1,
    fun hv ↦ ⟨(hmut v hv).2, (hmut v hv).1⟩⟩

private theorem isSinkSCC_of_closed_out {V A : Type*} {G : WeightedDigraph V A} {U : Set V}
    {u₀ : V} (hu₀ : u₀ ∈ U) (hclosed : ∀ a : A, G.graph.src a ∈ U → G.graph.tgt a ∈ U)
    (hmut : ∀ u ∈ U, G.Reaches u₀ u ∧ G.Reaches u u₀) : G.IsSinkSCC U := by
  refine WeightedDigraph.isSourceSCC_reverse_iff.mp ?_
  refine isSourceSCC_of_closed_in hu₀ (fun a ha ↦ ?_) (fun u hu ↦ ?_)
  · rw [WeightedDigraph.reverse_src]
    exact hclosed a (by rwa [WeightedDigraph.reverse_tgt] at ha)
  · simp only [WeightedDigraph.reaches_reverse_iff]
    exact ⟨(hmut u hu).2, (hmut u hu).1⟩

private theorem card_roots_eq_fintype_card {X : Type*} [Fintype X]
    {m : X → ℝ} {hm : ∀ x : X, 0 < m x}
    (T : WeightedL2 m hm →ₗ[ℂ] WeightedL2 m hm) :
    T.charpoly.roots.card = Fintype.card X := by
  rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree,
    Module.finrank_eq_card_basis (WeightedL2.onb (m := m) (hm := hm)).toBasis]

end PrivateHelpers

/-! ### 1. Flow and Cut-Capacity Example -/

section FlowExa

/-- 4-vertex transportation network from Figure `fig:exa:flow`, with vertices `0=x, 1=v₂, 2=v₃, 3=y`
and arcs `0→1, 0→2, 2→1, 1→3, 2→3`. -/
def flowExa : DirectedMultigraph (Fin 4) (Fin 5) where
  src := ![0, 0, 2, 1, 2]
  tgt := ![1, 2, 1, 3, 3]

theorem flowExa_def : flowExa = ⟨![0, 0, 2, 1, 2], ![1, 2, 1, 3, 3]⟩ := by
  rw [flowExa]

/-- Arc capacities `c = ![1, 2, 3, 4, 5]` on `flowExa`. -/
def flowExaCap : Fin 5 → ℝ := ![1, 2, 3, 4, 5]

theorem flowExaCap_pos : ∀ a : Fin 5, 0 < flowExaCap a := by
  intro a; fin_cases a <;> norm_num [flowExaCap]

/-- Basis vectors spanning the 3-dimensional `({0}, {3})`-flow space `ker(d₀*)`. -/
def flowExaV1 : (ofCombinatorial flowExa).arcSpace := ⟨![0, 1, 1, 1, 0]⟩

/-- Second basis vector of `ker(d₀*)`. -/
def flowExaV2 : (ofCombinatorial flowExa).arcSpace := ⟨![1, 0, 0, 1, 0]⟩

/-- Third basis vector of `ker(d₀*)`. -/
def flowExaV3 : (ofCombinatorial flowExa).arcSpace := ⟨![0, 1, 0, 0, 1]⟩

/-- Feasible `({0}, {3})`-flow `η = ![1, 2, 1, 2, 1] = v₁ + v₂ + v₃`. -/
def flowExaEta : (ofCombinatorial flowExa).arcSpace := ⟨![1, 2, 1, 2, 1]⟩

/-- Incidence matrix `B` of `flowExa` and comparison with Figure `fig:exa:flow:mat`
(whose displayed `B*` uses the opposite sign convention `-Bᵀ`). -/
theorem flowExa_incidenceMatrix :
    (ofCombinatorial flowExa).incidenceMatrix =
      !![-1,  1,  0,  0;
         -1,  0,  1,  0;
          0,  1, -1,  0;
          0, -1,  0,  1;
          0,  0, -1,  1] ∧
    (ofCombinatorial flowExa).incidenceMatrixᵀ =
      -!![ 1,  1,  0,  0,  0;
          -1,  0, -1,  1,  0;
           0, -1,  1,  0,  1;
           0,  0,  0, -1, -1] := by
  have hB : (ofCombinatorial flowExa).incidenceMatrix =
      !![-1,  1,  0,  0;
         -1,  0,  1,  0;
          0,  1, -1,  0;
          0, -1,  0,  1;
          0,  0, -1,  1] := by
    ext a w
    rw [WeightedDigraph.incidenceMatrix_apply]
    fin_cases a <;> fin_cases w <;> simp [flowExa]
  refine ⟨hB, ?_⟩
  rw [hB]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `v₁, v₂, v₃` are linearly independent and span `(ofCombinatorial flowExa).flows {0} {3}`. -/
theorem flowExa_flows_basis :
    flowExaV1 ∈ (ofCombinatorial flowExa).flows {0} {3} ∧
    flowExaV2 ∈ (ofCombinatorial flowExa).flows {0} {3} ∧
    flowExaV3 ∈ (ofCombinatorial flowExa).flows {0} {3} ∧
    LinearIndependent ℂ ![flowExaV1, flowExaV2, flowExaV3] ∧
    (ofCombinatorial flowExa).flows {0} {3} =
      Submodule.span ℂ {flowExaV1, flowExaV2, flowExaV3} := by
  have hmem : ∀ η : (ofCombinatorial flowExa).arcSpace,
      η ∈ (ofCombinatorial flowExa).flows {0} {3} ↔
        η 0 + η 2 = η 3 ∧ η 1 = η 2 + η 4 := by
    intro η
    rw [WeightedDigraph.mem_flows_iff_isFlow, isFlow_ofCombinatorial_iff]
    constructor
    · intro h
      have h1 := h 1 (by simp)
      have h2 := h 2 (by simp)
      have hi1 : flowExa.inEdges 1 = {0, 2} := by decide
      have ho1 : flowExa.outEdges 1 = {3} := by decide
      have hi2 : flowExa.inEdges 2 = {1} := by decide
      have ho2 : flowExa.outEdges 2 = {2, 4} := by decide
      rw [hi1, ho1] at h1
      rw [hi2, ho2] at h2
      simp only [sum_pair (by decide : (0 : Fin 5) ≠ 2),
        sum_pair (by decide : (2 : Fin 5) ≠ 4), sum_singleton] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ v hv
      have hi1 : flowExa.inEdges 1 = {0, 2} := by decide
      have ho1 : flowExa.outEdges 1 = {3} := by decide
      have hi2 : flowExa.inEdges 2 = {1} := by decide
      have ho2 : flowExa.outEdges 2 = {2, 4} := by decide
      fin_cases v
      · simp at hv
      · change ∑ a ∈ flowExa.inEdges 1, η a = ∑ a ∈ flowExa.outEdges 1, η a
        rw [hi1, ho1]
        simpa [sum_pair (by decide : (0 : Fin 5) ≠ 2), sum_singleton] using h1
      · change ∑ a ∈ flowExa.inEdges 2, η a = ∑ a ∈ flowExa.outEdges 2, η a
        rw [hi2, ho2]
        simpa [sum_pair (by decide : (2 : Fin 5) ≠ 4), sum_singleton] using h2
      · simp at hv
  have hv1 : flowExaV1 ∈ (ofCombinatorial flowExa).flows {0} {3} :=
    (hmem _).mpr ⟨by simp [flowExaV1], by simp [flowExaV1]⟩
  have hv2 : flowExaV2 ∈ (ofCombinatorial flowExa).flows {0} {3} :=
    (hmem _).mpr ⟨by simp [flowExaV2], by simp [flowExaV2]⟩
  have hv3 : flowExaV3 ∈ (ofCombinatorial flowExa).flows {0} {3} :=
    (hmem _).mpr ⟨by simp [flowExaV3], by simp [flowExaV3]⟩
  have hli : LinearIndependent ℂ ![flowExaV1, flowExaV2, flowExaV3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg0 := congrArg (fun x : (ofCombinatorial flowExa).arcSpace ↦ x 0) hg
    have hg2 := congrArg (fun x : (ofCombinatorial flowExa).arcSpace ↦ x 2) hg
    have hg4 := congrArg (fun x : (ofCombinatorial flowExa).arcSpace ↦ x 4) hg
    simp only [Fin.sum_univ_three, WeightedL2.add_apply, WeightedL2.smul_apply,
      WeightedL2.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      flowExaV1, flowExaV2, flowExaV3, WeightedL2.coe_mk] at hg0 hg2 hg4
    norm_num at hg0 hg2 hg4
    fin_cases i <;> assumption
  have hspan : (ofCombinatorial flowExa).flows {0} {3} =
      Submodule.span ℂ {flowExaV1, flowExaV2, flowExaV3} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro η hη
      obtain ⟨h1, h2⟩ := (hmem η).mp hη
      have heq : η = η 2 • flowExaV1 + η 0 • flowExaV2 + η 4 • flowExaV3 := by
        ext a
        fin_cases a
        · simp [flowExaV1, flowExaV2, flowExaV3]
        · simpa [flowExaV1, flowExaV2, flowExaV3] using h2
        · simp [flowExaV1, flowExaV2, flowExaV3]
        · simpa [flowExaV1, flowExaV2, flowExaV3, add_comm] using h1.symm
        · simp [flowExaV1, flowExaV2, flowExaV3]
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · intro x hx
      rcases hx with rfl | rfl | rfl <;> assumption
  exact ⟨hv1, hv2, hv3, hli, hspan⟩

/-- Cut capacity and flow-value inner-product identities for `flowExa` (`X = {0, 1, 2}`,
`c = ![1, 2, 3, 4, 5]`, `η = ![1, 2, 1, 2, 1]`). -/
theorem flowExa_cut_and_value :
    let Gc := (ofCombinatorial flowExa).withArcWeight flowExaCap flowExaCap_pos
    let X : Set (Fin 4) := {0, 1, 2}
    Gc.lapOutMatrix =
      !![ 3, -1, -2,  0;
          0,  4,  0, -4;
          0, -3,  8, -5;
          0,  0,  0,  0] ∧
    Gc.cutCapOut X = 9 ∧
    (Gc.cutCapOut X : ℂ) =
      inner ℂ (WeightedL2.indicator X) (Gc.lapOut (WeightedL2.indicator X)) ∧
    IsFeasibleFlow flowExa flowExaCap {0} {3} flowExaEta ∧
    netFlowOut flowExa flowExaEta 0 = 3 ∧
    -inner ℂ (Gc.dGrad (WeightedL2.indicator {0})) (Gc.flowOverCap flowExaEta) = 3 ∧
    -inner ℂ (Gc.dGrad (WeightedL2.indicator X)) (Gc.flowOverCap flowExaEta) = 3 := by
  classical
  let Gc := (ofCombinatorial flowExa).withArcWeight flowExaCap flowExaCap_pos
  let X : Set (Fin 4) := {0, 1, 2}
  have hL : Gc.lapOutMatrix =
      !![ 3, -1, -2,  0;
          0,  4,  0, -4;
          0, -3,  8, -5;
          0,  0,  0,  0] := by
    have hsum : ∀ (s : Finset (Fin 5)) (f : Fin 5 → ℂ),
        ∑ a ∈ s, f a = (if (0 : Fin 5) ∈ s then f 0 else 0) +
          (if (1 : Fin 5) ∈ s then f 1 else 0) + (if (2 : Fin 5) ∈ s then f 2 else 0) +
          (if (3 : Fin 5) ∈ s then f 3 else 0) + (if (4 : Fin 5) ∈ s then f 4 else 0) :=
      fun s f ↦ by
        have h : ∑ a ∈ s, f a = ∑ a : Fin 5, if a ∈ s then f a else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [h, Fin.sum_univ_five]
    ext v w
    rw [WeightedDigraph.lapOutMatrix_apply]
    simp only [Gc, WeightedDigraph.arcMeasure_def, Complex.ofReal_sum]
    simp_rw [hsum]
    fin_cases v <;> fin_cases w <;>
      simp [flowExa, flowExaCap, DirectedMultigraph.mem_outEdges] <;>
      norm_num
  have hcap : Gc.cutCapOut X = 9 := by
    have hin : (ofCombinatorial flowExa).inArcs X Xᶜ = {3, 4} := by
      ext a
      fin_cases a <;> simp [flowExa, X, WeightedDigraph.mem_inArcs]
    rw [show Gc = (ofCombinatorial flowExa).withArcWeight flowExaCap flowExaCap_pos from rfl,
      WeightedDigraph.cutCapOut_withArcWeight, hin, sum_pair (by decide : (3 : Fin 5) ≠ 4)]
    norm_num [flowExaCap]
  have hcap_inner : (Gc.cutCapOut X : ℂ) =
      inner ℂ (WeightedL2.indicator X) (Gc.lapOut (WeightedL2.indicator X)) :=
    Gc.cutCapOut_eq_inner_lapOut X
  have hflow : (ofCombinatorial flowExa).IsFlow {0} {3} flowExaEta := by
    have heq : flowExaEta = flowExaV1 + flowExaV2 + flowExaV3 := by
      ext a
      fin_cases a <;> simp [flowExaEta, flowExaV1, flowExaV2, flowExaV3] <;> norm_num
    rw [← WeightedDigraph.mem_flows_iff_isFlow, heq]
    exact Submodule.add_mem _
      (Submodule.add_mem _ flowExa_flows_basis.1 flowExa_flows_basis.2.1)
      flowExa_flows_basis.2.2.1
  have hfeas : IsFeasibleFlow flowExa flowExaCap {0} {3} flowExaEta := by
    rw [isFeasibleFlow_def]
    refine ⟨hflow, fun a ↦ ?_⟩
    fin_cases a <;> norm_num [flowExaEta, flowExaCap]
  have hval : netFlowOut flowExa flowExaEta 0 = 3 := by
    have ho : flowExa.outEdges 0 = {0, 1} := by decide
    have hi : flowExa.inEdges 0 = ∅ := by decide
    rw [netFlowOut_def, ho, hi, sum_pair (by decide : (0 : Fin 5) ≠ 1), sum_empty, sub_zero]
    simp [flowExaEta]; norm_num
  have hinner0 :
      -inner ℂ (Gc.dGrad (WeightedL2.indicator {0})) (Gc.flowOverCap flowExaEta) = 3 := by
    rw [← netFlowOut_eq_neg_inner_dGrad flowExa Gc (by simp [Gc]) hflow (X := {0})
      (by simp) (by simp), hval]
  have hxX : (0 : Fin 4) ∈ X := by simp [X]
  have hyX : (3 : Fin 4) ∉ X := by simp [X]
  have hinnerX :
      -inner ℂ (Gc.dGrad (WeightedL2.indicator X)) (Gc.flowOverCap flowExaEta) = 3 := by
    rw [← netFlowOut_eq_neg_inner_dGrad flowExa Gc (by simp [Gc]) hflow hxX hyX, hval]
  exact ⟨hL, hcap, hcap_inner, hfeas, hval, hinner0, hinnerX⟩

end FlowExa

/-! ### 2. Source-Statement Discrepancy Counterexamples -/

section DiscrepancyCounterexamples

/-- Directed 3-cycle `0 → 1 → 2 → 0` witnessing a coincident source and sink `Set.univ`. -/
def cycleThree : DirectedMultigraph (Fin 3) (Fin 3) where
  src := ![0, 1, 2]
  tgt := ![1, 2, 0]

/-- 3-vertex transportation network with unique source `{0}`, unique sink `{2}`, and a source
self-loop `0 → 0`. -/
def selfLoopNet : DirectedMultigraph (Fin 3) (Fin 3) where
  src := ![0, 0, 1]
  tgt := ![0, 1, 2]

/-- 3-vertex loopless transportation network with arcs `0 → 1, 1 → 0, 0 → 2` (source `0` has an
incoming arc `1 → 0`). -/
def inArcNet : DirectedMultigraph (Fin 3) (Fin 3) where
  src := ![0, 1, 0]
  tgt := ![1, 0, 2]

/-- Directed 2-path `P₂` (`0 → 1`) witnessing acyclicity with `0 ∈ σ(L⁺)`. -/
def pathTwo : DirectedMultigraph (Fin 2) (Fin 1) where
  src := ![0]
  tgt := ![1]

/-- Unit capacity function `a ↦ 1` on 3-arc networks. -/
def unitCap3 : Fin 3 → ℝ := fun _ ↦ 1

theorem unitCap3_pos : ∀ a : Fin 3, 0 < unitCap3 a := fun _ ↦ zero_lt_one

/-- Unit arc flow `a ↦ 1` on 3-arc combinatorial networks. -/
def unitEta3 (G : DirectedMultigraph (Fin 3) (Fin 3)) : (ofCombinatorial G).arcSpace :=
  ⟨fun _ ↦ 1⟩

/-- Counterexample for Proposition `prop:spec_par` (coincident source and sink): on the directed
3-cycle, `Set.univ` is both the unique source and unique sink, `stream = ∅`,
`sinkUnion = Set.univ`, and adding the source-block spectrum and complement `(T ∪ S)`-compression
spectrum double-counts every eigenvalue (6 roots vs. 3 roots). -/
theorem prop_spec_par_counterexample_of_coincident_source_sink :
    let G := ofCombinatorial cycleThree
    let _ : Fintype ↑(G.stream ∪ G.sinkUnion) := Fintype.ofFinite _
    (∀ F : Set (Fin 3), G.IsSourceSCC F ↔ F = Set.univ) ∧
    (∀ S : Set (Fin 3), G.IsSinkSCC S ↔ S = Set.univ) ∧
    G.stream = ∅ ∧
    G.sinkUnion = Set.univ ∧
    ¬ Disjoint (Set.univ : Set (Fin 3)) (G.stream ∪ G.sinkUnion) ∧
    ((G.induce Set.univ).lapIn.charpoly.roots +
        (WeightedL2.compress G.mV G.mV_pos (G.stream ∪ G.sinkUnion) G.lapIn).charpoly.roots).card =
      6 ∧
    G.lapIn.charpoly.roots.card = 3 ∧
    (G.induce Set.univ).lapIn.charpoly.roots +
        (WeightedL2.compress G.mV G.mV_pos (G.stream ∪ G.sinkUnion) G.lapIn).charpoly.roots ≠
      G.lapIn.charpoly.roots := by
  let G := ofCombinatorial cycleThree
  let _ : Fintype ↑(G.stream ∪ G.sinkUnion) := Fintype.ofFinite _
  have h01 : G.Reaches 0 1 := G.reaches_of_arc 0 (by simp [G, cycleThree]) (by simp [G, cycleThree])
  have h12 : G.Reaches 1 2 := G.reaches_of_arc 1 (by simp [G, cycleThree]) (by simp [G, cycleThree])
  have h20 : G.Reaches 2 0 := G.reaches_of_arc 2 (by simp [G, cycleThree]) (by simp [G, cycleThree])
  have hsrc : G.IsSourceSCC Set.univ := by
    refine isSourceSCC_of_closed_in (u₀ := 0) trivial (fun _ _ ↦ trivial) fun u _ ↦ ?_
    fin_cases u
    · exact ⟨G.reaches_refl 0, G.reaches_refl 0⟩
    · exact ⟨h01, G.reaches_trans h12 h20⟩
    · exact ⟨G.reaches_trans h01 h12, h20⟩
  have hsnk : G.IsSinkSCC Set.univ := by
    refine isSinkSCC_of_closed_out (u₀ := 0) trivial (fun _ _ ↦ trivial) fun u _ ↦ ?_
    fin_cases u
    · exact ⟨G.reaches_refl 0, G.reaches_refl 0⟩
    · exact ⟨h01, G.reaches_trans h12 h20⟩
    · exact ⟨G.reaches_trans h01 h12, h20⟩
  have hF_iff : ∀ F : Set (Fin 3), G.IsSourceSCC F ↔ F = Set.univ := by
    intro F
    refine ⟨fun hF ↦ ?_, fun h ↦ h ▸ hsrc⟩
    obtain ⟨v, hv⟩ := hF.nonempty
    by_contra hne
    exact Set.disjoint_left.mp (hF.disjoint_of_ne hsrc hne) hv trivial
  have hS_iff : ∀ S : Set (Fin 3), G.IsSinkSCC S ↔ S = Set.univ := by
    intro S
    refine ⟨fun hS ↦ ?_, fun h ↦ h ▸ hsnk⟩
    obtain ⟨v, hv⟩ := hS.nonempty
    by_contra hne
    exact Set.disjoint_left.mp (hS.disjoint_of_ne hsnk hne) hv trivial
  have hstream : G.stream = ∅ := by
    ext v
    simp only [WeightedDigraph.mem_stream, Set.mem_empty_iff_false, iff_false, not_and]
    intro hF
    exact (hF Set.univ hsrc trivial).elim
  have hsinkU : G.sinkUnion = Set.univ := by
    ext v
    simp only [WeightedDigraph.mem_sinkUnion, Set.mem_univ, iff_true]
    exact ⟨Set.univ, hsnk, trivial⟩
  have hnot_disj : ¬ Disjoint (Set.univ : Set (Fin 3)) (G.stream ∪ G.sinkUnion) := by
    rw [hstream, hsinkU, Set.empty_union]
    intro h
    exact Set.disjoint_left.mp h (Set.mem_univ (0 : Fin 3)) (Set.mem_univ 0)
  have hcard_ind : (G.induce Set.univ).lapIn.charpoly.roots.card = 3 := by
    rw [card_roots_eq_fintype_card, Fintype.card_congr (Equiv.Set.univ (Fin 3)), Fintype.card_fin]
  have hcard_comp :
      (WeightedL2.compress G.mV G.mV_pos (G.stream ∪ G.sinkUnion) G.lapIn).charpoly.roots.card =
        3 := by
    rw [card_roots_eq_fintype_card]
    have hU : (G.stream ∪ G.sinkUnion : Set (Fin 3)) = Set.univ := by
      rw [hstream, hsinkU, Set.empty_union]
    rw [Fintype.card_of_subtype (s := Finset.univ) (fun v ↦ by simp [hU]), Finset.card_univ,
      Fintype.card_fin]
  have hcard_sum :
      ((G.induce Set.univ).lapIn.charpoly.roots +
        (WeightedL2.compress G.mV G.mV_pos (G.stream ∪ G.sinkUnion) G.lapIn).charpoly.roots).card =
        6 := by
    rw [Multiset.card_add, hcard_ind, hcard_comp]
  have hcard_G : G.lapIn.charpoly.roots.card = 3 := by
    rw [card_roots_eq_fintype_card, Fintype.card_fin]
  have hne :
      (G.induce Set.univ).lapIn.charpoly.roots +
          (WeightedL2.compress G.mV G.mV_pos (G.stream ∪ G.sinkUnion) G.lapIn).charpoly.roots ≠
        G.lapIn.charpoly.roots := by
    intro heq
    have hc := congrArg Multiset.card heq
    omega
  exact ⟨hF_iff, hS_iff, hstream, hsinkU, hnot_disj, hcard_sum, hcard_G, hne⟩

/-- Counterexample for Section `sec:flows` (ii): on `selfLoopNet` (`0 → 0, 0 → 1, 1 → 2`) with
unique source `{0}`, unique sink `{2}`, and feasible flow `η = ![1, 1, 1]`, the naive outgoing sum
`∑_{a ∈ A_0^-} η(a) = 2` disagrees with `-⟪d 1_{0,1}, η / c⟫ = 1 = netFlowOut η 0`. -/
theorem flow_val_counterexample_of_selfLoop :
    let G := ofCombinatorial selfLoopNet
    let Gc := G.withArcWeight unitCap3 unitCap3_pos
    let η := unitEta3 selfLoopNet
    (∀ F : Set (Fin 3), G.IsSourceSCC F ↔ F = {0}) ∧
    (∀ S : Set (Fin 3), G.IsSinkSCC S ↔ S = {2}) ∧
    IsFeasibleFlow selfLoopNet unitCap3 {0} {2} η ∧
    (∑ a ∈ selfLoopNet.outEdges 0, η a) = 2 ∧
    -inner ℂ (Gc.dGrad (WeightedL2.indicator {0, 1})) (Gc.flowOverCap η) = 1 ∧
    netFlowOut selfLoopNet η 0 = 1 ∧
    (∑ a ∈ selfLoopNet.outEdges 0, η a) ≠
      -inner ℂ (Gc.dGrad (WeightedL2.indicator {0, 1})) (Gc.flowOverCap η) := by
  let G := ofCombinatorial selfLoopNet
  let Gc := G.withArcWeight unitCap3 unitCap3_pos
  let η := unitEta3 selfLoopNet
  have h01 : G.Reaches 0 1 :=
    G.reaches_of_arc 1 (by simp [G, selfLoopNet]) (by simp [G, selfLoopNet])
  have h12 : G.Reaches 1 2 :=
    G.reaches_of_arc 2 (by simp [G, selfLoopNet]) (by simp [G, selfLoopNet])
  have h0_src : G.IsSourceSCC {0} := by
    refine isSourceSCC_of_closed_in (u₀ := 0) rfl (fun a ha ↦ ?_) (fun u hu ↦ ?_)
    · fin_cases a <;> simp [selfLoopNet, G] at ha ⊢
    · subst hu; exact ⟨G.reaches_refl 0, G.reaches_refl 0⟩
  have h2_snk : G.IsSinkSCC {2} := by
    refine isSinkSCC_of_closed_out (u₀ := 2) rfl (fun a ha ↦ ?_) (fun u hu ↦ ?_)
    · fin_cases a <;> simp [selfLoopNet, G] at ha ⊢
    · subst hu; exact ⟨G.reaches_refl 2, G.reaches_refl 2⟩
  have hF_iff : ∀ F : Set (Fin 3), G.IsSourceSCC F ↔ F = {0} := by
    intro F
    refine ⟨fun hF ↦ ?_, fun h ↦ h ▸ h0_src⟩
    obtain ⟨v, hv⟩ := hF.nonempty
    have h0F : (0 : Fin 3) ∈ F := by
      fin_cases v
      · exact hv
      · exact hF.mem_of_reaches hv h01
      · exact hF.mem_of_reaches hv (G.reaches_trans h01 h12)
    by_contra hne
    exact Set.disjoint_left.mp (hF.disjoint_of_ne h0_src hne) h0F rfl
  have hS_iff : ∀ S : Set (Fin 3), G.IsSinkSCC S ↔ S = {2} := by
    intro S
    refine ⟨fun hS ↦ ?_, fun h ↦ h ▸ h2_snk⟩
    obtain ⟨v, hv⟩ := hS.nonempty
    have h2S : (2 : Fin 3) ∈ S := by
      fin_cases v
      · exact hS.mem_of_reaches hv (G.reaches_trans h01 h12)
      · exact hS.mem_of_reaches hv h12
      · exact hv
    by_contra hne
    exact Set.disjoint_left.mp (hS.disjoint_of_ne h2_snk hne) h2S rfl
  have hflow : G.IsFlow {0} {2} η := by
    rw [WeightedDigraph.isFlow_ofCombinatorial_iff]
    intro v hv
    fin_cases v
    · simp at hv
    · change ∑ a ∈ selfLoopNet.inEdges 1, η a = ∑ a ∈ selfLoopNet.outEdges 1, η a
      have hi : selfLoopNet.inEdges 1 = {1} := by decide
      have ho : selfLoopNet.outEdges 1 = {2} := by decide
      rw [hi, ho]; simp [η, unitEta3]
    · simp at hv
  have hfeas : IsFeasibleFlow selfLoopNet unitCap3 {0} {2} η := by
    rw [isFeasibleFlow_def]
    exact ⟨hflow, fun _ ↦ ⟨by simp [η, unitEta3], by norm_num [η, unitEta3],
      by norm_num [η, unitEta3, unitCap3]⟩⟩
  have hout : (∑ a ∈ selfLoopNet.outEdges 0, η a) = 2 := by
    have ho : selfLoopNet.outEdges 0 = {0, 1} := by decide
    rw [ho, sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num [η, unitEta3]
  have hnet : netFlowOut selfLoopNet η 0 = 1 := by
    have ho : selfLoopNet.outEdges 0 = {0, 1} := by decide
    have hi : selfLoopNet.inEdges 0 = {0} := by decide
    rw [netFlowOut_def, ho, hi, sum_pair (by decide : (0 : Fin 3) ≠ 1), sum_singleton]
    norm_num [η, unitEta3]
  have hinner : -inner ℂ (Gc.dGrad (WeightedL2.indicator {0, 1})) (Gc.flowOverCap η) = 1 := by
    rw [← netFlowOut_eq_neg_inner_dGrad selfLoopNet Gc (by simp [Gc, G]) hflow (X := {0, 1})
      (by simp) (by simp), hnet]
  have hne : (∑ a ∈ selfLoopNet.outEdges 0, η a) ≠
      -inner ℂ (Gc.dGrad (WeightedL2.indicator {0, 1})) (Gc.flowOverCap η) := by
    rw [hout, hinner]; norm_num
  exact ⟨hF_iff, hS_iff, hfeas, hout, hinner, hnet, hne⟩

/-- Counterexample for Section `sec:flows` (ii): on the loopless network `inArcNet` (`0 → 1,
1 → 0, 0 → 2`) with feasible `({0}, {2})`-flow `η = ![1, 1, 1]`, the incoming arc `1 → 0` causes
`∑_{a ∈ A_0^-} η(a) = 2 ≠ 1 = -⟪d 1_{0,1}, η / c⟫ = netFlowOut η 0`. -/
theorem flow_val_counterexample_of_inArc :
    let G := ofCombinatorial inArcNet
    let Gc := G.withArcWeight unitCap3 unitCap3_pos
    let η := unitEta3 inArcNet
    inArcNet.IsLoopless ∧
    IsFeasibleFlow inArcNet unitCap3 {0} {2} η ∧
    (∑ a ∈ inArcNet.outEdges 0, η a) = 2 ∧
    -inner ℂ (Gc.dGrad (WeightedL2.indicator {0, 1})) (Gc.flowOverCap η) = 1 ∧
    netFlowOut inArcNet η 0 = 1 ∧
    (∑ a ∈ inArcNet.outEdges 0, η a) ≠
      -inner ℂ (Gc.dGrad (WeightedL2.indicator {0, 1})) (Gc.flowOverCap η) := by
  let G := ofCombinatorial inArcNet
  let Gc := G.withArcWeight unitCap3 unitCap3_pos
  let η := unitEta3 inArcNet
  have hloop : inArcNet.IsLoopless := by
    intro a; fin_cases a <;> decide
  have hflow : G.IsFlow {0} {2} η := by
    rw [WeightedDigraph.isFlow_ofCombinatorial_iff]
    intro v hv
    fin_cases v
    · simp at hv
    · change ∑ a ∈ inArcNet.inEdges 1, η a = ∑ a ∈ inArcNet.outEdges 1, η a
      have hi : inArcNet.inEdges 1 = {0} := by decide
      have ho : inArcNet.outEdges 1 = {1} := by decide
      rw [hi, ho]; simp [η, unitEta3]
    · simp at hv
  have hfeas : IsFeasibleFlow inArcNet unitCap3 {0} {2} η := by
    rw [isFeasibleFlow_def]
    exact ⟨hflow, fun _ ↦ ⟨by simp [η, unitEta3], by norm_num [η, unitEta3],
      by norm_num [η, unitEta3, unitCap3]⟩⟩
  have hout : (∑ a ∈ inArcNet.outEdges 0, η a) = 2 := by
    have ho : inArcNet.outEdges 0 = {0, 2} := by decide
    rw [ho, sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    norm_num [η, unitEta3]
  have hnet : netFlowOut inArcNet η 0 = 1 := by
    have ho : inArcNet.outEdges 0 = {0, 2} := by decide
    have hi : inArcNet.inEdges 0 = {1} := by decide
    rw [netFlowOut_def, ho, hi, sum_pair (by decide : (0 : Fin 3) ≠ 2), sum_singleton]
    norm_num [η, unitEta3]
  have hinner : -inner ℂ (Gc.dGrad (WeightedL2.indicator {0, 1})) (Gc.flowOverCap η) = 1 := by
    rw [← netFlowOut_eq_neg_inner_dGrad inArcNet Gc (by simp [Gc, G]) hflow (X := {0, 1})
      (by simp) (by simp), hnet]
  have hne : (∑ a ∈ inArcNet.outEdges 0, η a) ≠
      -inner ℂ (Gc.dGrad (WeightedL2.indicator {0, 1})) (Gc.flowOverCap η) := by
    rw [hout, hinner]; norm_num
  exact ⟨hloop, hfeas, hout, hinner, hnet, hne⟩

/-- Counterexample for the abstract and introduction claim ("non-zero integers"): `pathTwo`
(`0 → 1`) is an acyclic combinatorial digraph with `0 ∈ σ(L⁺)`, refuting
`σ(L⁺) ⊆ {n ∈ ℤ | n ≠ 0}`. -/
theorem zero_mem_spectrum_ofCombinatorial_acyclic :
    (ofCombinatorial pathTwo).adjDigraph.IsAcyclic ∧
    (0 : ℂ) ∈ spectrum ℂ (ofCombinatorial pathTwo).lapIn ∧
    ¬ (spectrum ℂ (ofCombinatorial pathTwo).lapIn ⊆
      {z : ℂ | ∃ n : ℤ, n ≠ 0 ∧ z = (n : ℂ)}) := by
  have hacyc : (ofCombinatorial pathTwo).adjDigraph.IsAcyclic := by
    rw [WeightedDigraph.isAcyclic_iff_exists_equiv_fin]
    refine ⟨Equiv.refl _, fun u v huv ↦ ?_⟩
    rw [WeightedDigraph.adjDigraph_adj] at huv
    obtain ⟨a, ha⟩ := huv
    fin_cases a
    obtain ⟨rfl, rfl⟩ := ha
    rw [ofCombinatorial_graph]
    decide
  exact ⟨hacyc, WeightedDigraph.zero_mem_spectrum_lapIn_of_nonempty (ofCombinatorial pathTwo),
    WeightedDigraph.not_spectrum_lapIn_ofCombinatorial_subset_nonzero_int pathTwo⟩

end DiscrepancyCounterexamples

/-! ### 3. Non-Degenerate Intended-Domain Witnesses -/

section NonDegenerateWitnesses

/-- Non-degenerate circulation witness on `cycleThree`: the constant unit arc function `η ≡ 1`
is nonzero, satisfies Kirchhoff conservation (`IsCirculation`), lies in `circulations = ker d*`,
and is orthogonal to every discrete gradient `d φ`. -/
theorem cycleThree_unitEta3_isCirculation :
    unitEta3 cycleThree ≠ 0 ∧
    (ofCombinatorial cycleThree).IsCirculation (unitEta3 cycleThree) ∧
    unitEta3 cycleThree ∈ (ofCombinatorial cycleThree).circulations ∧
    ∀ φ : (ofCombinatorial cycleThree).vertexSpace,
      inner ℂ (unitEta3 cycleThree) ((ofCombinatorial cycleThree).dGrad φ) = 0 := by
  have hne : unitEta3 cycleThree ≠ 0 := by
    intro h0
    have hval := congrArg (fun η : (ofCombinatorial cycleThree).arcSpace ↦ η 0) h0
    simp [unitEta3] at hval
  have hcirc : (ofCombinatorial cycleThree).IsCirculation (unitEta3 cycleThree) := by
    rw [WeightedDigraph.isCirculation_ofCombinatorial_iff]
    intro v
    fin_cases v
    · have hi : cycleThree.inEdges 0 = {2} := by decide
      have ho : cycleThree.outEdges 0 = {0} := by decide
      change ∑ a ∈ cycleThree.inEdges 0, (unitEta3 cycleThree) a =
        ∑ a ∈ cycleThree.outEdges 0, (unitEta3 cycleThree) a
      rw [hi, ho]; simp [unitEta3]
    · have hi : cycleThree.inEdges 1 = {0} := by decide
      have ho : cycleThree.outEdges 1 = {1} := by decide
      change ∑ a ∈ cycleThree.inEdges 1, (unitEta3 cycleThree) a =
        ∑ a ∈ cycleThree.outEdges 1, (unitEta3 cycleThree) a
      rw [hi, ho]; simp [unitEta3]
    · have hi : cycleThree.inEdges 2 = {1} := by decide
      have ho : cycleThree.outEdges 2 = {2} := by decide
      change ∑ a ∈ cycleThree.inEdges 2, (unitEta3 cycleThree) a =
        ∑ a ∈ cycleThree.outEdges 2, (unitEta3 cycleThree) a
      rw [hi, ho]; simp [unitEta3]
  have hmem : unitEta3 cycleThree ∈ (ofCombinatorial cycleThree).circulations :=
    (WeightedDigraph.mem_circulations_iff_isCirculation _ _).mpr hcirc
  have horth : ∀ φ : (ofCombinatorial cycleThree).vertexSpace,
      inner ℂ (unitEta3 cycleThree) ((ofCombinatorial cycleThree).dGrad φ) = 0 :=
    fun φ ↦ WeightedDigraph.inner_eq_zero_of_isCirculation _ hcirc φ
  exact ⟨hne, hcirc, hmem, horth⟩

/-- Bidirectional 2-vertex symmetric multidigraph `0 ↔ 1` with arcs `0 → 1` and `1 → 0`. -/
def symmetricTwoVert : DirectedMultigraph (Fin 2) (Fin 2) where
  src := ![0, 1]
  tgt := ![1, 0]

/-- Non-degenerate witness for Corollary `cor:lap_exp`'s unoriented specialization: on the
bidirectional 2-vertex graph `0 ↔ 1`, `L⁺ = L⁻ = (1/2) L ≠ 0`. -/
theorem symmetricTwoVert_lapIn_eq_lapOut :
    let G := ofCombinatorial symmetricTwoVert
    G.lapIn = G.lapOut ∧
    G.lapIn = (2⁻¹ : ℂ) • G.lapTotal ∧
    G.lapOut = (2⁻¹ : ℂ) • G.lapTotal ∧
    G.lapIn ≠ 0 := by
  let G := ofCombinatorial symmetricTwoVert
  obtain ⟨h1, h2, h3⟩ := WeightedDigraph.lapIn_eq_lapOut_of_symmetric_involution G
    (Equiv.swap (0 : Fin 2) 1)
    (fun a ↦ by fin_cases a <;> simp [G, symmetricTwoVert])
    (fun a ↦ by fin_cases a <;> simp [G, symmetricTwoVert])
    (fun _ ↦ by simp [G])
  have hne : G.lapIn ≠ 0 := by
    classical
    intro h0
    have hval : G.lapIn (WeightedL2.indicator ({0} : Set (Fin 2))) 0 = 0 := by
      rw [h0]
      rfl
    have hin : symmetricTwoVert.inEdges 0 = {1} := by decide
    rw [WeightedDigraph.prop_lapIn_exp] at hval
    have hG : G.graph = symmetricTwoVert := ofCombinatorial_graph symmetricTwoVert
    rw [hG, hin, Finset.sum_singleton] at hval
    have hind0 :
        WeightedL2.indicator (m := G.mV) (hm := G.mV_pos) ({0} : Set (Fin 2)) 0 = 1 := by
      rw [WeightedL2.indicator_apply]; simp
    have hind1 :
        WeightedL2.indicator (m := G.mV) (hm := G.mV_pos) ({0} : Set (Fin 2)) 1 = 0 := by
      rw [WeightedL2.indicator_apply]; simp
    have hsym1 : symmetricTwoVert.src 1 = 1 := rfl
    have hmV0 : G.mV 0 = 1 := WeightedDigraph.ofCombinatorial_mV symmetricTwoVert 0
    have hmA1 : G.mA 1 = 1 := WeightedDigraph.ofCombinatorial_mA symmetricTwoVert 1
    rw [hsym1, hind0, hind1, hmV0, hmA1] at hval
    norm_num at hval
  exact ⟨h1, h2, h3, hne⟩

end NonDegenerateWitnesses

end Papers.arxiv_2305_16773
