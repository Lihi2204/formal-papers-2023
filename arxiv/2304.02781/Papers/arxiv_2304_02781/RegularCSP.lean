module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02781.ThreeColoringCSP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.TowerTable.Family
public import CslibFrontier.Computability.PCP.Encoded.DegreeReduction
public import CslibFrontier.Computability.PCP.Encoded.ParallelEdges
public import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.PCP.Encoded.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Loopless 3-Coloring + Equality CSP

Applies `Graph.degreeReduce` (with `RotationMap.arithmeticExpander`) and a bipartite double cover
with equality edges to `threeColoringCSP`, producing a well-formed, loopless, `incDeg`-regular
`Graph Bool` CSP in polynomial time while preserving perfect completeness and a positive soundness
gap.

## Main definitions

* `ExpanderLabel`, `expanderLabels`, `regDeg`, `incDeg`: arithmetic expander parameters.
* `degreeReduceColor`, `doubleCoverWithEq`, `regularCSP`, `incEdges`: executable regular CSP.

## Main results

* `wellFormed_regularCSP`, `isLoopless_regularCSP`, `length_incEdges_regularCSP`,
  `satisfiable_regularCSP`, `unsatVal_regularCSP_ge`, `isPolyTime_regularCSP`.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Finset
open Turing.MultiTapeTM

/-! ### Part 2: Expander degree reduction + double cover with equality edges -/

/-- Edge-label type of the concrete arithmetic expander family (`|ExpanderLabel| = 2 * 257 ^ 12`).
-/
abbrev ExpanderLabel := RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

/-- Exact cardinality of `ExpanderLabel`: `2 * 257 ^ 12`. -/
theorem card_expanderLabel : Fintype.card ExpanderLabel = 2 * 257 ^ 12 :=
  RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm

/-- `Nat.card` of `ExpanderLabel`, independent of any `Fintype` instance. -/
theorem natCard_expanderLabel : Nat.card ExpanderLabel = 2 * 257 ^ 12 := by
  rw [← Fintype.card_eq_nat_card]
  exact card_expanderLabel

/-- Existence of a duplicate-free exhaustive list of all `ExpanderLabel`s. -/
private theorem exists_expanderLabels :
    ∃ l : List ExpanderLabel, l.Nodup ∧ ∀ d, d ∈ l := by
  let e := Fintype.equivFin ExpanderLabel
  exact ⟨(List.finRange _).map e.symm, (List.nodup_finRange _).map e.symm.injective,
    fun d => List.mem_map.2 ⟨e d, List.mem_finRange _, e.symm_apply_apply d⟩⟩

/-- Fixed exhaustive duplicate-free list of all expander labels (kernel-opaque via
`Classical.choose` to prevent evaluating the `2 * 257 ^ 12`-element list). -/
noncomputable def expanderLabels : List ExpanderLabel :=
  Classical.choose exists_expanderLabels

/-- `expanderLabels` has no duplicates. -/
theorem nodup_expanderLabels : expanderLabels.Nodup :=
  (Classical.choose_spec exists_expanderLabels).1

/-- Every `ExpanderLabel` belongs to `expanderLabels`. -/
theorem mem_expanderLabels (d : ExpanderLabel) : d ∈ expanderLabels :=
  (Classical.choose_spec exists_expanderLabels).2 d

/-- Length of `expanderLabels` equals `2 * 257 ^ 12`. -/
theorem length_expanderLabels : expanderLabels.length = 2 * 257 ^ 12 := by
  classical
  have h : expanderLabels.toFinset = Finset.univ := by
    ext d
    simp [mem_expanderLabels]
  rw [← List.toFinset_card_of_nodup nodup_expanderLabels, h, Finset.card_univ, card_expanderLabel]

/-- Degree of the degree-reduced graph `G₂`: `1 + 2 * 257 ^ 12`. -/
irreducible_def regDeg : ℕ := 1 + 2 * 257 ^ 12

/-- Total incidence degree of `G₄` (right-degree in `g₀`): `2 * (regDeg + 1) = 4 + 4 * 257 ^ 12`.
-/
irreducible_def incDeg : ℕ := 2 * (regDeg + 1)

theorem length_expanderLabels_eq : expanderLabels.length = regDeg - 1 := by
  rw [length_expanderLabels, regDeg_def]
  omega

theorem one_add_length_expanderLabels : 1 + expanderLabels.length = regDeg := by
  rw [length_expanderLabels, regDeg_def]

/-- Collapse `Option (Bool × Bool)` constraints from `Graph.degreeReduce` back to `Bool`
(`none` and `some (_, false)` become `false` (`=`); `some (_, true)` becomes `true` (`≠`)). -/
@[expose] def collapseConstraint : Option (Bool × Bool) → Bool
  | none => false
  | some (_, c) => c

/-- `colorEval (collapseConstraint o) a b = degreeReduceEval colorEval o a b`. -/
theorem colorEval_collapseConstraint (o : Option (Bool × Bool)) (a b : Fin 3) :
    colorEval (collapseConstraint o) a b = Graph.degreeReduceEval colorEval o a b := by
  cases o with
  | none => rfl
  | some p =>
    rcases p with ⟨rev, c⟩
    cases rev <;> simp [collapseConstraint, Graph.degreeReduceEval, colorEval_comm]

/-- Collapse the constraints of a degree-reduced `Graph (Option (Bool × Bool))` back to
`Graph Bool`. -/
@[expose] def collapseGraph (g : Graph (Option (Bool × Bool))) : Graph Bool :=
  ⟨g.vertices, g.edges.map fun e => ⟨e.src, e.dst, collapseConstraint e.constraint⟩⟩

/-- Degree-reduced 3-coloring CSP using the concrete arithmetic expander family. -/
@[expose] noncomputable def degreeReduceColor (g : Graph Bool) : Graph Bool :=
  collapseGraph (g.degreeReduce true RotationMap.arithmeticExpanderRotate expanderLabels)

/-- Double cover with equality edges: replaces each vertex `v` by `(2v, 2v+1)`, lifts each edge
`(u, v, c)` to `(2u, 2v+1, c)` and `(2u+1, 2v, c)`, and adds equality edges `(2v, 2v+1, =)` and
`(2v+1, 2v, =)` for every `v < g.vertices`. -/
@[expose] def doubleCoverWithEq (g : Graph Bool) : Graph Bool :=
  ⟨2 * g.vertices,
   (g.edges.flatMap fun e =>
      [⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩, ⟨2 * e.src + 1, 2 * e.dst, e.constraint⟩]) ++
   ((List.range g.vertices).flatMap fun v =>
      [⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩])⟩

/-- The full executable reduction from E3SAT (`CNF ℕ`) to a well-formed, loopless, `incDeg`-regular
`Graph Bool` CSP. -/
@[expose] noncomputable def regularCSP (φ : CNF ℕ) : Graph Bool :=
  doubleCoverWithEq (degreeReduceColor (threeColoringCSP φ))

/-- `collapseGraph` preserves `toGraph` semantics. -/
private theorem toGraph_collapseGraph (g : Graph (Option (Bool × Bool))) :
    (collapseGraph g).toGraph colorEval =
      (g.toGraph (Graph.degreeReduceEval colorEval)).comap
        (finCongr (List.length_map _)) := by
  ext i a b
  · change ((g.edges.map fun e => (⟨e.src, e.dst, collapseConstraint e.constraint⟩ : Edge Bool))[
        i.val]'(by simpa [collapseGraph] using i.isLt)).src =
      (g.edges[i.val]'(by simpa [collapseGraph] using i.isLt)).src
    simp
  · change ((g.edges.map fun e => (⟨e.src, e.dst, collapseConstraint e.constraint⟩ : Edge Bool))[
        i.val]'(by simpa [collapseGraph] using i.isLt)).dst =
      (g.edges[i.val]'(by simpa [collapseGraph] using i.isLt)).dst
    simp
  · simp only [collapseGraph, Graph.toGraph, ConstraintGraph.comap, List.get_eq_getElem,
      List.getElem_map, colorEval_collapseConstraint]
    rfl

/-- `collapseGraph` preserves `unsatVal`. -/
private theorem unsatVal_collapseGraph (g : Graph (Option (Bool × Bool))) :
    ((collapseGraph g).toGraph colorEval).unsatVal =
      (g.toGraph (Graph.degreeReduceEval colorEval)).unsatVal := by
  have hfrac : ∀ σ : ℕ → Fin 3,
      ((collapseGraph g).toGraph colorEval).unsatFrac σ =
        (g.toGraph (Graph.degreeReduceEval colorEval)).unsatFrac σ := fun σ => by
    rw [Graph.unsatFrac_toGraph, Graph.unsatFrac_toGraph]
    simp only [collapseGraph, List.countP_map, List.length_map, Function.comp_def,
      colorEval_collapseConstraint]
  simp only [ConstraintGraph.unsatVal, hfrac]

/-- `degreeReduceColor g` is well-formed. -/
theorem wellFormed_degreeReduceColor (g : Graph Bool) :
    (degreeReduceColor g).WellFormed := by
  have hwf := Graph.wellFormed_degreeReduce g true RotationMap.arithmeticExpander
    RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq expanderLabels
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  exact hwf e' he'

/-- `degreeReduceColor g` has `2 * g.edges.length` vertices. -/
theorem vertices_degreeReduceColor (g : Graph Bool) :
    (degreeReduceColor g).vertices = 2 * g.edges.length :=
  rfl

/-- `degreeReduceColor g` has `2 * g.edges.length * regDeg` edges. -/
theorem length_edges_degreeReduceColor (g : Graph Bool) :
    (degreeReduceColor g).edges.length = 2 * g.edges.length * regDeg := by
  change ((g.degreeReduce true RotationMap.arithmeticExpanderRotate expanderLabels).edges.map
    fun e => (⟨e.src, e.dst, collapseConstraint e.constraint⟩ : Edge Bool)).length = _
  rw [List.length_map, Graph.length_edges_degreeReduce, one_add_length_expanderLabels]

/-- Out-degree and in-degree regularity of `degreeReduceColor g`: every `u < 2 * g.edges.length`
has out-degree `regDeg` and in-degree `regDeg`. -/
theorem outDeg_inDeg_degreeReduceColor (g : Graph Bool) {u : ℕ}
    (hu : u < (degreeReduceColor g).vertices) :
    (degreeReduceColor g).edges.countP (fun e => decide (e.src = u)) = regDeg ∧
      (degreeReduceColor g).edges.countP (fun e => decide (e.dst = u)) = regDeg := by
  classical
  let gr := g.degreeReduce true RotationMap.arithmeticExpanderRotate expanderLabels
  let enum := g.degreeReduceEnumeration true RotationMap.arithmeticExpanderRotate expanderLabels
    nodup_expanderLabels mem_expanderLabels
  have hmap_src : (degreeReduceColor g).edges.countP (fun e => decide (e.src = u)) =
      gr.edges.countP (fun e => decide (e.src = u)) := by
    simp [degreeReduceColor, collapseGraph, gr, List.countP_map, Function.comp_def]
  have hmap_dst : (degreeReduceColor g).edges.countP (fun e => decide (e.dst = u)) =
      gr.edges.countP (fun e => decide (e.dst = u)) := by
    simp [degreeReduceColor, collapseGraph, gr, List.countP_map, Function.comp_def]
  have hcnt : ∀ (p : Edge (Option (Bool × Bool)) → Bool),
      gr.edges.countP p =
        #{q : (Fin g.edges.length × Bool) × (Unit ⊕ ExpanderLabel) |
          p (g.degreeReduceEdge true RotationMap.arithmeticExpanderRotate
            (Graph.numberDart q)) = true} := by
    intro p
    have hlen : gr.edges.countP p = #{i : Fin gr.edges.length | p (gr.edges.get i) = true} := by
      clear enum
      induction gr.edges with
      | nil => simp
      | cons a l ih =>
        change _ = #{i : Fin (l.length + 1) | p ((a :: l).get i) = true}
        rw [List.countP_cons, ih, Fin.card_filter_univ_succ', add_comm]
        simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ]
        congr
    rw [hlen]
    refine Finset.card_bij (fun i _ => enum.equiv i) (fun i hi => ?_)
      (fun i₁ _ i₂ _ h => enum.equiv.injective h) (fun q hq => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [← enum.get_eq]
    · refine ⟨enum.equiv.symm q, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have := enum.get_eq (enum.equiv.symm q)
      simp only [Equiv.apply_symm_apply] at this
      rwa [this]
  have hu' : u < 2 * g.edges.length := hu
  let q₀ : Fin g.edges.length × Bool := (⟨u / 2, by omega⟩, u % 2 = 1)
  have hq₀ : Graph.halfEdgeNumber (q₀.1.val, q₀.2) = u := by
    simp only [Graph.halfEdgeNumber, q₀, decide_eq_true_eq]
    split_ifs <;> omega
  have hq_iff : ∀ q : Fin g.edges.length × Bool,
      Graph.halfEdgeNumber (q.1.val, q.2) = u ↔ q = q₀ := fun q =>
    ⟨fun h => Graph.halfEdgeNumber_fin_injective g.edges.length (h.trans hq₀.symm),
     fun h => h ▸ hq₀⟩
  have hreg : Fintype.card (Unit ⊕ ExpanderLabel) = regDeg := by
    rw [Fintype.card_sum, Fintype.card_unit, card_expanderLabel, regDeg_def]
  constructor
  · rw [hmap_src, hcnt]
    have hfilt : (Finset.univ.filter fun q : (Fin g.edges.length × Bool) × (Unit ⊕ ExpanderLabel) =>
        decide ((g.degreeReduceEdge true RotationMap.arithmeticExpanderRotate
          (Graph.numberDart q)).src = u) = true) =
        Finset.univ.filter fun q => q.1 = q₀ := by
      ext q
      simp [Graph.src_degreeReduceEdge, Graph.numberDart, hq_iff]
    rw [hfilt]
    have hcard : #{q : (Fin g.edges.length × Bool) × (Unit ⊕ ExpanderLabel) | q.1 = q₀} =
        Fintype.card (Unit ⊕ ExpanderLabel) := by
      let e : {q : (Fin g.edges.length × Bool) × (Unit ⊕ ExpanderLabel) // q.1 = q₀} ≃
          Unit ⊕ ExpanderLabel :=
        { toFun := fun q => q.1.2
          invFun := fun t => ⟨(q₀, t), rfl⟩
          left_inv := fun ⟨⟨_, t⟩, h⟩ => Subtype.ext (Prod.ext h.symm rfl)
          right_inv := fun _ => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e]
    rw [hcard, hreg]
  · rw [hmap_dst, hcnt]
    have hto := Graph.toGraph_degreeReduce g colorEval true RotationMap.arithmeticExpander
      RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq
      expanderLabels nodup_expanderLabels mem_expanderLabels
    let RM := ((g.toGraph colorEval).degreeReduce
      (g.cloudFamily colorEval true RotationMap.arithmeticExpander)).graph
    have hdst_eq : ∀ q : (Fin g.edges.length × Bool) × (Unit ⊕ ExpanderLabel),
        (g.degreeReduceEdge true RotationMap.arithmeticExpanderRotate
          (Graph.numberDart q)).dst =
        Graph.halfEdgeNumber ((RM.neighbor q.1 q.2).1.val, (RM.neighbor q.1 q.2).2) := by
      intro q
      have hi := congrArg (fun G => G.dst (enum.equiv.symm q)) hto
      simp only [Graph.toGraph, ConstraintGraph.comap, ConstraintGraph.map,
        Function.comp_apply] at hi
      have hget := enum.get_eq (enum.equiv.symm q)
      simp only [Equiv.apply_symm_apply] at hget
      rw [← hget]
      simpa [enum, RM, Graph.toGraph, ConstraintGraph.degreeReduce,
        RegularConstraintGraph.toConstraintGraph, RotationMap.neighbor] using hi
    have hfilt : (Finset.univ.filter fun q : (Fin g.edges.length × Bool) × (Unit ⊕ ExpanderLabel) =>
        decide ((g.degreeReduceEdge true RotationMap.arithmeticExpanderRotate
          (Graph.numberDart q)).dst = u) = true) =
        Finset.univ.filter fun q => (RM.rot q).1 = q₀ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hdst_eq, hq_iff]
      rfl
    rw [hfilt]
    have hcard : #{q : (Fin g.edges.length × Bool) × (Unit ⊕ ExpanderLabel) | (RM.rot q).1 = q₀} =
        Fintype.card (Unit ⊕ ExpanderLabel) := by
      let e : {q : (Fin g.edges.length × Bool) × (Unit ⊕ ExpanderLabel) // (RM.rot q).1 = q₀} ≃
          Unit ⊕ ExpanderLabel :=
        { toFun := fun q => (RM.rot q.1).2
          invFun := fun t => ⟨RM.rot (q₀, t), by simp [RM.rot_rot]⟩
          left_inv := fun ⟨q, hq⟩ => by
            apply Subtype.ext
            have hrot : RM.rot (q₀, (RM.rot q).2) = q := by
              rw [← hq, Prod.mk.eta, RM.rot_rot]
            exact hrot
          right_inv := fun t => by simp [RM.rot_rot] }
      rw [← Fintype.card_subtype, Fintype.card_congr e]
    rw [hcard, hreg]

/-- `doubleCoverWithEq g` is well-formed whenever `g` is well-formed. -/
theorem wellFormed_doubleCoverWithEq {g : Graph Bool} (hg : g.WellFormed) :
    (doubleCoverWithEq g).WellFormed := by
  intro e he
  simp only [doubleCoverWithEq, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he ⊢
  rcases he with ⟨e', he', rfl | rfl⟩ | ⟨v, hv, rfl | rfl⟩
  · have := hg e' he'; exact ⟨by dsimp; omega, by dsimp; omega⟩
  · have := hg e' he'; exact ⟨by dsimp; omega, by dsimp; omega⟩
  · exact ⟨by dsimp; omega, by dsimp; omega⟩
  · exact ⟨by dsimp; omega, by dsimp; omega⟩

/-- `doubleCoverWithEq g` is always loopless (endpoints have opposite parities). -/
theorem isLoopless_doubleCoverWithEq (g : Graph Bool) : (doubleCoverWithEq g).IsLoopless := by
  intro e he
  simp only [doubleCoverWithEq, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨e', _, rfl | rfl⟩ | ⟨v, _, rfl | rfl⟩ <;> dsimp only <;> omega

/-- Edge count of `doubleCoverWithEq g`. -/
theorem length_edges_doubleCoverWithEq (g : Graph Bool) :
    (doubleCoverWithEq g).edges.length = 2 * g.edges.length + 2 * g.vertices := by
  simp only [doubleCoverWithEq, List.length_append, List.length_flatMap]
  have h1 : (g.edges.map fun e =>
      ([⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩,
        ⟨2 * e.src + 1, 2 * e.dst, e.constraint⟩] : List (Edge Bool)).length).sum =
      2 * g.edges.length := by
    simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  have h2 : ((List.range g.vertices).map fun v =>
      ([⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩] : List (Edge Bool)).length).sum =
      2 * g.vertices := by
    simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  rw [h1, h2]

/-- Helper for counting `src`/`dst` occurrences in `doubleCoverWithEq`. -/
private theorem countP_doubleCoverWithEq {g : Graph Bool} (_hg : g.WellFormed)
    {D : ℕ} (hout : ∀ u < g.vertices, g.edges.countP (fun e => decide (e.src = u)) = D)
    (hin : ∀ u < g.vertices, g.edges.countP (fun e => decide (e.dst = u)) = D)
    {w : ℕ} (hw : w < 2 * g.vertices) :
    (doubleCoverWithEq g).edges.countP (fun e => decide (e.src = w)) = D + 1 ∧
      (doubleCoverWithEq g).edges.countP (fun e => decide (e.dst = w)) = D + 1 := by
  have hsum_range : ∀ (n a : ℕ), a < n →
      ((List.range n).map fun v => if v = a then 1 else 0).sum = 1 := by
    intro n a ha
    induction n with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with hlt | rfl
      · rw [ih hlt, ite_eq_right_iff.2 fun h => by omega]
      · have h0 : ((List.range a).map fun v => if v = a then 1 else 0).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
          exact ite_eq_right_iff.2 fun h => by have := List.mem_range.1 hv; omega
        rw [h0, ite_eq_left_iff.2 fun h => absurd rfl h]
  have hsum_edges : ∀ (es : List (Edge Bool)) (p : Edge Bool → Prop) [DecidablePred p],
      (es.map fun e => if p e then 1 else 0).sum = es.countP (fun e => decide (p e)) := by
    intro es p _
    induction es with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
      by_cases hpa : p a <;> simp [hpa, Nat.add_comm]
  have hcp_pair : ∀ (a b : ℕ),
      (([(a, b)] : List (ℕ × ℕ)) = [(a, b)]) := fun _ _ => rfl
  constructor
  · simp only [doubleCoverWithEq, List.countP_append, List.countP_flatMap, Function.comp_def]
    have hA : (g.edges.map fun e =>
        ([⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩,
          ⟨2 * e.src + 1, 2 * e.dst, e.constraint⟩] : List (Edge Bool)).countP
          fun d => decide (d.src = w)).sum = D := by
      rcases Nat.even_or_odd w with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hfn : (fun e : Edge Bool =>
            ([⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩,
              ⟨2 * e.src + 1, 2 * e.dst, e.constraint⟩] : List (Edge Bool)).countP
              fun d => decide (d.src = k + k)) =
            (fun e : Edge Bool => if e.src = k then 1 else 0) := by
          funext e
          simp only [List.countP_cons, List.countP_nil]
          have h1 : ¬(2 * e.src + 1 = k + k) := by omega
          have h2 : (2 * e.src = k + k) ↔ (e.src = k) := by omega
          simp [h1, h2]
        rw [hfn, hsum_edges, hout k (by omega)]
      · have hfn : (fun e : Edge Bool =>
            ([⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩,
              ⟨2 * e.src + 1, 2 * e.dst, e.constraint⟩] : List (Edge Bool)).countP
              fun d => decide (d.src = 2 * k + 1)) =
            (fun e : Edge Bool => if e.src = k then 1 else 0) := by
          funext e
          simp only [List.countP_cons, List.countP_nil]
          have h1 : (2 * e.src + 1 = 2 * k + 1) ↔ (e.src = k) := by omega
          have h2 : ¬(2 * e.src = 2 * k + 1) := by omega
          simp [h2]
        rw [hfn, hsum_edges, hout k (by omega)]
    have hB : ((List.range g.vertices).map fun v =>
        ([⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩] : List (Edge Bool)).countP
          fun d => decide (d.src = w)).sum = 1 := by
      rcases Nat.even_or_odd w with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hfn : (fun v : ℕ =>
            ([⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩] : List (Edge Bool)).countP
              fun d => decide (d.src = k + k)) =
            (fun v : ℕ => if v = k then 1 else 0) := by
          funext v
          simp only [List.countP_cons, List.countP_nil]
          have h1 : ¬(2 * v + 1 = k + k) := by omega
          have h2 : (2 * v = k + k) ↔ (v = k) := by omega
          simp [h1, h2]
        rw [hfn]
        exact hsum_range g.vertices k (by omega)
      · have hfn : (fun v : ℕ =>
            ([⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩] : List (Edge Bool)).countP
              fun d => decide (d.src = 2 * k + 1)) =
            (fun v : ℕ => if v = k then 1 else 0) := by
          funext v
          simp only [List.countP_cons, List.countP_nil]
          have h1 : (2 * v + 1 = 2 * k + 1) ↔ (v = k) := by omega
          have h2 : ¬(2 * v = 2 * k + 1) := by omega
          simp [h2]
        rw [hfn]
        exact hsum_range g.vertices k (by omega)
    rw [hA, hB]
  · simp only [doubleCoverWithEq, List.countP_append, List.countP_flatMap, Function.comp_def]
    have hA : (g.edges.map fun e =>
        ([⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩,
          ⟨2 * e.src + 1, 2 * e.dst, e.constraint⟩] : List (Edge Bool)).countP
          fun d => decide (d.dst = w)).sum = D := by
      rcases Nat.even_or_odd w with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hfn : (fun e : Edge Bool =>
            ([⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩,
              ⟨2 * e.src + 1, 2 * e.dst, e.constraint⟩] : List (Edge Bool)).countP
              fun d => decide (d.dst = k + k)) =
            (fun e : Edge Bool => if e.dst = k then 1 else 0) := by
          funext e
          simp only [List.countP_cons, List.countP_nil]
          have h1 : ¬(2 * e.dst + 1 = k + k) := by omega
          have h2 : (2 * e.dst = k + k) ↔ (e.dst = k) := by omega
          simp [h1, h2]
        rw [hfn, hsum_edges, hin k (by omega)]
      · have hfn : (fun e : Edge Bool =>
            ([⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩,
              ⟨2 * e.src + 1, 2 * e.dst, e.constraint⟩] : List (Edge Bool)).countP
              fun d => decide (d.dst = 2 * k + 1)) =
            (fun e : Edge Bool => if e.dst = k then 1 else 0) := by
          funext e
          simp only [List.countP_cons, List.countP_nil]
          have h1 : (2 * e.dst + 1 = 2 * k + 1) ↔ (e.dst = k) := by omega
          have h2 : ¬(2 * e.dst = 2 * k + 1) := by omega
          simp [h2]
        rw [hfn, hsum_edges, hin k (by omega)]
    have hB : ((List.range g.vertices).map fun v =>
        ([⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩] : List (Edge Bool)).countP
          fun d => decide (d.dst = w)).sum = 1 := by
      rcases Nat.even_or_odd w with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hfn : (fun v : ℕ =>
            ([⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩] : List (Edge Bool)).countP
              fun d => decide (d.dst = k + k)) =
            (fun v : ℕ => if v = k then 1 else 0) := by
          funext v
          simp only [List.countP_cons, List.countP_nil]
          have h1 : ¬(2 * v + 1 = k + k) := by omega
          have h2 : (2 * v = k + k) ↔ (v = k) := by omega
          simp [h1, h2]
        rw [hfn]
        exact hsum_range g.vertices k (by omega)
      · have hfn : (fun v : ℕ =>
            ([⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩] : List (Edge Bool)).countP
              fun d => decide (d.dst = 2 * k + 1)) =
            (fun v : ℕ => if v = k then 1 else 0) := by
          funext v
          simp only [List.countP_cons, List.countP_nil]
          have h1 : (2 * v + 1 = 2 * k + 1) ↔ (v = k) := by omega
          have h2 : ¬(2 * v = 2 * k + 1) := by omega
          simp [h2]
        rw [hfn]
        exact hsum_range g.vertices k (by omega)
    rw [hA, hB]

/-- Completeness of `doubleCoverWithEq`. -/
theorem satisfiable_doubleCoverWithEq {g : Graph Bool} (hsat : (g.toGraph colorEval).Satisfiable) :
    ((doubleCoverWithEq g).toGraph colorEval).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hsat
  refine ⟨fun w => σ (w / 2), fun i => ?_⟩
  generalize he_def : (doubleCoverWithEq g).edges.get i = e
  have hmem : e ∈ (doubleCoverWithEq g).edges := he_def ▸ List.get_mem _ _
  simp only [Graph.toGraph, ConstraintGraph.Satisfies, he_def]
  simp only [doubleCoverWithEq, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨e', he', rfl | rfl⟩ | ⟨v, _, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem he'
    have hj := hσ j
    simp only [Graph.toGraph, ConstraintGraph.Satisfies] at hj
    have h1 : 2 * (g.edges.get j).src / 2 = (g.edges.get j).src := by omega
    have h2 : (2 * (g.edges.get j).dst + 1) / 2 = (g.edges.get j).dst := by omega
    rw [h1, h2]
    exact hj
  · obtain ⟨j, rfl⟩ := List.get_of_mem he'
    have hj := hσ j
    simp only [Graph.toGraph, ConstraintGraph.Satisfies] at hj
    have h1 : (2 * (g.edges.get j).src + 1) / 2 = (g.edges.get j).src := by omega
    have h2 : 2 * (g.edges.get j).dst / 2 = (g.edges.get j).dst := by omega
    rw [h1, h2]
    exact hj
  · have h1 : 2 * v / 2 = v := by omega
    have h2 : (2 * v + 1) / 2 = v := by omega
    simp [h1, h2]
  · have h1 : (2 * v + 1) / 2 = v := by omega
    have h2 : 2 * v / 2 = v := by omega
    simp [h1, h2]

/-- Soundness of `doubleCoverWithEq` on a well-formed `D`-regular graph (`D > 0`):
`D / (2 * (D + 1) ^ 2) * g.unsatVal ≤ (doubleCoverWithEq g).unsatVal`. -/
theorem unsatVal_doubleCoverWithEq_ge {g : Graph Bool} (hg : g.WellFormed) {D : ℕ} (hD : 0 < D)
    (hout : ∀ u < g.vertices, g.edges.countP (fun e => decide (e.src = u)) = D)
    (hlen : g.edges.length = D * g.vertices) :
    (D : ℝ) / (2 * ((D + 1 : ℕ) : ℝ) ^ 2) * (g.toGraph colorEval).unsatVal ≤
      ((doubleCoverWithEq g).toGraph colorEval).unsatVal := by
  rcases Nat.eq_zero_or_pos g.vertices with hV0 | hVpos
  · have he0 : g.edges = [] := List.eq_nil_of_length_eq_zero (by simp [hlen, hV0])
    have : IsEmpty (Fin g.edges.length) := ⟨fun i => by simpa [he0] using i.isLt⟩
    rw [(g.toGraph colorEval).unsatVal_of_isEmpty, mul_zero]
    exact ConstraintGraph.unsatVal_nonneg _
  · refine (ConstraintGraph.le_unsatVal_iff _).2 fun τ => ?_
    let σ : ℕ → Fin 3 := fun v => τ (2 * v)
    let badVerts := (List.range g.vertices).filter fun v => decide (τ (2 * v) ≠ τ (2 * v + 1))
    let liftedViol := (g.edges.flatMap fun e =>
        ([⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩,
          ⟨2 * e.src + 1, 2 * e.dst, e.constraint⟩] : List (Edge Bool))).countP
        (fun d => !colorEval d.constraint (τ d.src) (τ d.dst))
    let eqViol := ((List.range g.vertices).flatMap fun v =>
        ([⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩] : List (Edge Bool))).countP
        (fun d => !colorEval d.constraint (τ d.src) (τ d.dst))
    have heq_ge : badVerts.length ≤ eqViol := by
      rw [show badVerts.length = (List.range g.vertices).countP
          (fun v => decide (τ (2 * v) ≠ τ (2 * v + 1))) by
        simp [badVerts, List.countP_eq_length_filter]]
      simp only [eqViol, List.countP_flatMap, Function.comp_def]
      have h1 : ∀ (l : List ℕ),
          l.countP (fun v => decide (τ (2 * v) ≠ τ (2 * v + 1))) ≤
          (l.map fun v =>
            ([⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩] : List (Edge Bool)).countP
              (fun d => !colorEval d.constraint (τ d.src) (τ d.dst))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons v vs ih =>
          rw [List.countP_cons, List.map_cons, List.sum_cons]
          by_cases hv : τ (2 * v) = τ (2 * v + 1)
          · have hfalse : decide (τ (2 * v) ≠ τ (2 * v + 1)) = false :=
              decide_eq_false (not_not.2 hv)
            rw [hfalse]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            omega
          · have htrue : decide (τ (2 * v) ≠ τ (2 * v + 1)) = true := decide_eq_true hv
            have hhead :
                ([⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩] : List (Edge Bool)).countP
                  (fun d => !colorEval d.constraint (τ d.src) (τ d.dst)) ≥ 1 := by
              simp [hv]
            rw [htrue]
            simp only [↓reduceIte]
            omega
      exact h1 (List.range g.vertices)
    have hsum_mono : ∀ (l : List ℕ) (f₁ f₂ : ℕ → ℕ), (∀ x ∈ l, f₁ x ≤ f₂ x) →
        (l.map f₁).sum ≤ (l.map f₂).sum := by
      intro l f₁ f₂ hfg
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        have := hfg a (List.mem_cons_self ..)
        have := ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx))
        omega
    have hsrc_in_bad :
        (g.edges.filter fun e => decide (τ (2 * e.src) ≠ τ (2 * e.src + 1))).length ≤
          D * badVerts.length := by
      have hsub : ∀ v ∈ badVerts,
          (g.edges.filter fun e => decide (e.src = v)).length = D := by
        intro v hv
        rw [← List.countP_eq_length_filter]
        exact hout v (List.mem_range.1 (List.mem_filter.1 hv).1)
      have hcov : (g.edges.filter fun e => decide (τ (2 * e.src) ≠ τ (2 * e.src + 1))).length ≤
          (badVerts.map fun v => (g.edges.filter fun e => decide (e.src = v)).length).sum := by
        have haux : ∀ (es : List (Edge Bool)), (∀ e ∈ es, e.src < g.vertices) →
            (es.filter fun e => decide (τ (2 * e.src) ≠ τ (2 * e.src + 1))).length ≤
            (badVerts.map fun v => (es.filter fun e => decide (e.src = v)).length).sum := by
          intro es hes
          induction es with
          | nil => simp
          | cons e es ih =>
            have ih' := ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
            simp only [List.filter_cons]
            by_cases hbad : τ (2 * e.src) ≠ τ (2 * e.src + 1)
            · rw [decide_eq_true hbad]
              simp only [↓reduceIte, List.length_cons]
              have hmem : e.src ∈ badVerts :=
                List.mem_filter.2 ⟨List.mem_range.2 (hes e (List.mem_cons_self ..)),
                  decide_eq_true hbad⟩
              have hinc : ∀ (l : List ℕ), e.src ∈ l →
                  (l.map fun v => (es.filter fun e' => decide (e'.src = v)).length).sum + 1 ≤
                  (l.map fun v =>
                    ((if decide (e.src = v) then e :: es.filter (fun e' => decide (e'.src = v))
                      else es.filter (fun e' => decide (e'.src = v))).length)).sum := by
                intro l hl
                induction l with
                | nil => simp at hl
                | cons v vs ihv =>
                  simp only [List.map_cons, List.sum_cons]
                  rcases List.mem_cons.1 hl with rfl | hmv
                  · simp only [decide_true, ↓reduceIte, List.length_cons]
                    have hle := hsum_mono vs
                      (fun w => (es.filter fun e' => decide (e'.src = w)).length)
                      (fun w => (if decide (e.src = w) then
                        e :: es.filter (fun e' => decide (e'.src = w))
                        else es.filter (fun e' => decide (e'.src = w))).length)
                      (fun w _ => by split_ifs <;> simp)
                    omega
                  · have hstep := ihv hmv
                    split_ifs
                    · simp only [List.length_cons]
                      omega
                    · omega
              have hstep := hinc badVerts hmem
              omega
            · rw [decide_eq_false hbad]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ih'.trans (hsum_mono badVerts _ _ fun w _ => by split_ifs <;> simp)
        exact haux g.edges (fun e he => (hg e he).1)
      refine hcov.trans ?_
      have hmap_eq : (badVerts.map fun v => (g.edges.filter fun e => decide (e.src = v)).length) =
          badVerts.map (fun _ => D) := List.map_congr_left hsub
      rw [hmap_eq]
      simp [List.map_const', List.sum_replicate, Nat.mul_comm]
    have hviol_bound :
        g.edges.countP (fun e => !colorEval e.constraint (σ e.src) (σ e.dst)) ≤
          liftedViol + D * badVerts.length := by
      have hsplit : g.edges.countP (fun e => !colorEval e.constraint (σ e.src) (σ e.dst)) ≤
          liftedViol +
          (g.edges.filter fun e => decide (τ (2 * e.src) ≠ τ (2 * e.src + 1))).length := by
        rw [← List.countP_eq_length_filter]
        have haux : ∀ (es : List (Edge Bool)),
            es.countP (fun e => !colorEval e.constraint (σ e.src) (σ e.dst)) ≤
            (es.flatMap fun e =>
              ([⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩,
                ⟨2 * e.src + 1, 2 * e.dst, e.constraint⟩] : List (Edge Bool))).countP
              (fun d => !colorEval d.constraint (τ d.src) (τ d.dst)) +
            es.countP (fun e => decide (τ (2 * e.src) ≠ τ (2 * e.src + 1))) := by
          intro es
          induction es with
          | nil => simp
          | cons e es ih =>
            simp only [List.countP_cons, List.flatMap_cons, List.countP_append, List.countP_nil]
            by_cases hsat : colorEval e.constraint (σ e.src) (σ e.dst) = true
            · rw [hsat]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              omega
            · have hsat' : colorEval e.constraint (τ (2 * e.src)) (τ (2 * e.dst)) = false := by
                cases h : colorEval e.constraint (σ e.src) (σ e.dst) <;> simp_all [σ]
              by_cases hu : τ (2 * e.src) = τ (2 * e.src + 1)
              · have hbad2 :
                    colorEval e.constraint (τ (2 * e.src + 1)) (τ (2 * e.dst)) = false := by
                  rwa [← hu]
                have hdec : decide (τ (2 * e.src) ≠ τ (2 * e.src + 1)) = false :=
                  decide_eq_false (not_not.2 hu)
                have hnot1 : (!colorEval e.constraint (σ e.src) (σ e.dst)) = true := by
                  simp [σ, hsat']
                have hnot2 :
                    (!colorEval e.constraint (τ (2 * e.src + 1)) (τ (2 * e.dst))) = true := by
                  simp [hbad2]
                rw [hnot1, hnot2, hdec]
                simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
                omega
              · have hdec : decide (τ (2 * e.src) ≠ τ (2 * e.src + 1)) = true :=
                  decide_eq_true hu
                have hnot1 : (!colorEval e.constraint (σ e.src) (σ e.dst)) = true := by
                  simp [σ, hsat']
                rw [hnot1, hdec]
                simp only [↓reduceIte]
                omega
        exact haux g.edges
      omega
    have htotal : g.edges.countP (fun e => !colorEval e.constraint (σ e.src) (σ e.dst)) ≤
        (D + 1) * (doubleCoverWithEq g).edges.countP
          (fun d => !colorEval d.constraint (τ d.src) (τ d.dst)) := by
      have htot_eq : (doubleCoverWithEq g).edges.countP
          (fun d => !colorEval d.constraint (τ d.src) (τ d.dst)) = liftedViol + eqViol := by
        simp only [doubleCoverWithEq, List.countP_append, liftedViol, eqViol]
      rw [htot_eq]
      calc g.edges.countP (fun e => !colorEval e.constraint (σ e.src) (σ e.dst))
          ≤ liftedViol + D * badVerts.length := hviol_bound
        _ ≤ liftedViol + D * eqViol := by gcongr
        _ ≤ (D + 1) * (liftedViol + eqViol) := by nlinarith
    have hval := (g.toGraph colorEval).unsatVal_le σ
    rw [Graph.unsatFrac_toGraph] at hval
    have hlenR : (g.edges.length : ℝ) = ((D * g.vertices : ℕ) : ℝ) := by exact_mod_cast hlen
    rw [hlenR] at hval
    rw [Graph.unsatFrac_toGraph, length_edges_doubleCoverWithEq]
    have hdenR : ((2 * g.edges.length + 2 * g.vertices : ℕ) : ℝ) =
        ((2 * (D * g.vertices) + 2 * g.vertices : ℕ) : ℝ) := by rw [hlen]
    rw [hdenR]
    have htotalR : (g.edges.countP (fun e => !colorEval e.constraint (σ e.src) (σ e.dst)) : ℝ) ≤
        ((D + 1 : ℕ) : ℝ) * ((doubleCoverWithEq g).edges.countP
          (fun d => !colorEval d.constraint (τ d.src) (τ d.dst)) : ℝ) := by
      exact_mod_cast htotal
    have hDR : (0 : ℝ) < D := Nat.cast_pos.2 hD
    have hVR : (0 : ℝ) < g.vertices := Nat.cast_pos.2 hVpos
    have hD1R : (0 : ℝ) < (D + 1 : ℕ) := by positivity
    calc (D : ℝ) / (2 * ((D + 1 : ℕ) : ℝ) ^ 2) * (g.toGraph colorEval).unsatVal
        ≤ (D : ℝ) / (2 * ((D + 1 : ℕ) : ℝ) ^ 2) *
            ((g.edges.countP (fun e => !colorEval e.constraint (σ e.src) (σ e.dst)) : ℝ) /
              ((D * g.vertices : ℕ) : ℝ)) := by gcongr
      _ ≤ (D : ℝ) / (2 * ((D + 1 : ℕ) : ℝ) ^ 2) *
            ((((D + 1 : ℕ) : ℝ) * ((doubleCoverWithEq g).edges.countP
              (fun d => !colorEval d.constraint (τ d.src) (τ d.dst)) : ℝ)) /
              ((D * g.vertices : ℕ) : ℝ)) := by gcongr
      _ = ((doubleCoverWithEq g).edges.countP
            (fun d => !colorEval d.constraint (τ d.src) (τ d.dst)) : ℝ) /
            ((2 * (D * g.vertices) + 2 * g.vertices : ℕ) : ℝ) := by
          push_cast; field_simp

/-- `regularCSP φ` is well-formed for every E3SAT formula `φ`. -/
theorem wellFormed_regularCSP (φ : CNF ℕ) : (regularCSP φ).WellFormed :=
  wellFormed_doubleCoverWithEq (wellFormed_degreeReduceColor (threeColoringCSP φ))

/-- `regularCSP φ` is always loopless. -/
theorem isLoopless_regularCSP (φ : CNF ℕ) : (regularCSP φ).IsLoopless :=
  isLoopless_doubleCoverWithEq _

/-- `regularCSP φ` has positive vertex count. -/
theorem vertices_regularCSP_pos (φ : CNF ℕ) : 0 < (regularCSP φ).vertices := by
  have hne := edges_threeColoringCSP_ne_nil φ
  have hpos : 0 < (threeColoringCSP φ).edges.length := List.length_pos_iff.mpr hne
  simp only [regularCSP, doubleCoverWithEq, degreeReduceColor, collapseGraph,
    Graph.degreeReduce]
  omega

/-- `regularCSP φ` has positive edge count. -/
theorem edges_regularCSP_ne_nil (φ : CNF ℕ) : (regularCSP φ).edges ≠ [] := by
  have hpos := vertices_regularCSP_pos φ
  intro h
  have hlen := length_edges_doubleCoverWithEq (degreeReduceColor (threeColoringCSP φ))
  unfold regularCSP at h hpos
  rw [h, List.length_nil] at hlen
  simp only [doubleCoverWithEq] at hpos
  omega

/-- Out-degree and in-degree of every vertex of `regularCSP φ` equal `regDeg + 1`. -/
theorem outDeg_inDeg_regularCSP (φ : CNF ℕ) {w : ℕ} (hw : w < (regularCSP φ).vertices) :
    (regularCSP φ).edges.countP (fun e => decide (e.src = w)) = regDeg + 1 ∧
      (regularCSP φ).edges.countP (fun e => decide (e.dst = w)) = regDeg + 1 :=
  countP_doubleCoverWithEq (wellFormed_degreeReduceColor _)
    (fun _ hu => (outDeg_inDeg_degreeReduceColor _ hu).1)
    (fun _ hu => (outDeg_inDeg_degreeReduceColor _ hu).2) hw

/-- The ordered list of half-edges `(i, side)` of `G` whose endpoint is vertex `v`. -/
@[expose] def incEdges (G : Graph Bool) (v : ℕ) : List (ℕ × Bool) :=
  ((List.range G.edges.length).flatMap fun i => [(i, false), (i, true)]).filter fun p =>
    decide ((if p.2 then (G.edgeAt false p.1).dst else (G.edgeAt false p.1).src) = v)

/-- `incEdges G v` has no duplicates. -/
theorem nodup_incEdges (G : Graph Bool) (v : ℕ) : (incEdges G v).Nodup := by
  unfold incEdges
  refine List.Nodup.filter _ ?_
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => by simp, ?_⟩
  exact List.Pairwise.imp
    (fun {i j} hij => by simp [Function.onFun, Ne.symm hij]) List.nodup_range

/-- Membership characterization of `incEdges G v`. -/
theorem mem_incEdges_iff (G : Graph Bool) (v : ℕ) (p : ℕ × Bool) :
    p ∈ incEdges G v ↔
      p.1 < G.edges.length ∧
      (if p.2 then (G.edgeAt false p.1).dst else (G.edgeAt false p.1).src) = v := by
  simp only [incEdges, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl | rfl⟩, h⟩ <;> exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩
    rcases p with ⟨i, b⟩
    cases b <;> exact ⟨⟨i, hi, by simp⟩, h⟩

/-- Every vertex `v < (regularCSP φ).vertices` has exactly `incDeg` incident half-edges. -/
theorem length_incEdges_regularCSP (φ : CNF ℕ) {v : ℕ} (hv : v < (regularCSP φ).vertices) :
    (incEdges (regularCSP φ) v).length = incDeg := by
  have hsplit : ∀ G : Graph Bool, (incEdges G v).length =
      G.edges.countP (fun e => decide (e.src = v)) +
      G.edges.countP (fun e => decide (e.dst = v)) := by
    intro G
    rw [incEdges, ← List.countP_eq_length_filter, List.countP_flatMap]
    have haux : ∀ (k : ℕ) (hk : k ≤ G.edges.length),
        ((List.range k).map fun i =>
          ([(i, false), (i, true)] : List (ℕ × Bool)).countP fun p =>
            decide ((if p.2 then (G.edgeAt false p.1).dst else (G.edgeAt false p.1).src) = v)).sum =
        (G.edges.take k).countP (fun e => decide (e.src = v)) +
        (G.edges.take k).countP (fun e => decide (e.dst = v)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih (by omega),
          List.take_succ_eq_append_getElem (by omega), List.countP_append, List.countP_append]
        simp only [List.map_singleton, List.sum_singleton, List.countP_cons, List.countP_nil,
          Bool.false_eq_true, ↓reduceIte, Graph.edgeAt,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < G.edges.length),
          Option.getD_some]
        omega
    have hfull := haux G.edges.length le_rfl
    rw [List.take_length] at hfull
    exact hfull
  rw [hsplit (regularCSP φ), (outDeg_inDeg_regularCSP φ hv).1,
    (outDeg_inDeg_regularCSP φ hv).2, incDeg_def]
  omega

/-- Completeness of `regularCSP`: every satisfiable E3SAT formula maps to a satisfiable
`regularCSP`. -/
theorem satisfiable_regularCSP {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3)
    (hsat : φ.Satisfiable) : ((regularCSP φ).toGraph colorEval).Satisfiable := by
  apply satisfiable_doubleCoverWithEq
  have h1 := satisfiable_threeColoringCSP h3 hsat
  have h2 := (Graph.satisfiable_degreeReduce_iff (threeColoringCSP φ) colorEval true
    RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
    RotationMap.arithmeticExpanderRotate_eq expanderLabels nodup_expanderLabels
    mem_expanderLabels).2
    (ConstraintGraph.satisfiable_degreeReduce _ h1)
  rw [degreeReduceColor, toGraph_collapseGraph]
  exact h2.comap _

/-- Positive constant soundness factor retained by `regularCSP`. -/
@[expose] noncomputable def regularCSPGap : ℝ :=
  let μ : ℝ := 1 - 9 / (400 * (257 : ℝ) ^ 16)
  ((regDeg : ℝ) / (2 * ((regDeg + 1 : ℕ) : ℝ) ^ 2)) *
    (min 1 ((1 - μ) * ((2 * 257 ^ 12 : ℕ) : ℝ)) /
      (2 * (1 + ((2 * 257 ^ 12 : ℕ) : ℝ)))) / 24

/-- `regularCSPGap > 0`. -/
theorem regularCSPGap_pos : 0 < regularCSPGap := by
  unfold regularCSPGap
  rw [regDeg_def]
  have h1 : (0 : ℝ) < 1 - (1 - 9 / (400 * (257 : ℝ) ^ 16)) := by
    have : 1 - (1 - 9 / (400 * (257 : ℝ) ^ 16)) = 9 / (400 * (257 : ℝ) ^ 16) := by ring
    rw [this]; positivity
  have hmin : 0 < min (1 : ℝ) ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) *
      ((2 * 257 ^ 12 : ℕ) : ℝ)) :=
    lt_min zero_lt_one (by positivity)
  positivity

/-- Soundness of `regularCSP`: every coloring violates at least `regularCSPGap * φ.unsatVal`
of the edges. -/
theorem unsatVal_regularCSP_ge {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    regularCSPGap * φ.unsatVal ≤ ((regularCSP φ).toGraph colorEval).unsatVal := by
  let G₁ := threeColoringCSP φ
  let G₂ := degreeReduceColor G₁
  have h1 : φ.unsatVal / 24 ≤ (G₁.toGraph colorEval).unsatVal :=
    unsatVal_threeColoringCSP_ge h3
  have hdeg := Graph.le_unsatVal_degreeReduce G₁ colorEval true
    RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
    RotationMap.arithmeticExpanderRotate_eq expanderLabels nodup_expanderLabels
    mem_expanderLabels (1 - 9 / (400 * (257 : ℝ) ^ 16))
    (fun n => by convert RotationMap.spectralExpansion_arithmeticExpander_le n using 2)
  rw [card_expanderLabel] at hdeg
  have h2 : min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * ((2 * 257 ^ 12 : ℕ) : ℝ)) /
      (2 * (1 + ((2 * 257 ^ 12 : ℕ) : ℝ))) * (G₁.toGraph colorEval).unsatVal ≤
      (G₂.toGraph colorEval).unsatVal := by
    rw [show G₂ = degreeReduceColor G₁ from rfl, degreeReduceColor, unsatVal_collapseGraph]
    exact hdeg
  have h3' := unsatVal_doubleCoverWithEq_ge (wellFormed_degreeReduceColor G₁)
    (by rw [regDeg_def]; omega : 0 < regDeg)
    (fun _ hu => (outDeg_inDeg_degreeReduceColor G₁ hu).1)
    (by
      rw [length_edges_degreeReduceColor, vertices_degreeReduceColor, Nat.mul_comm])
  have hpos1 : (0 : ℝ) ≤ (regDeg : ℝ) / (2 * ((regDeg + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have hpos2 : (0 : ℝ) ≤ min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) *
      ((2 * 257 ^ 12 : ℕ) : ℝ)) / (2 * (1 + ((2 * 257 ^ 12 : ℕ) : ℝ))) := by
    refine div_nonneg (le_min zero_le_one ?_) (by positivity)
    have : 0 ≤ 1 - (1 - 9 / (400 * (257 : ℝ) ^ 16)) := by norm_num
    positivity
  calc regularCSPGap * φ.unsatVal
      = ((regDeg : ℝ) / (2 * ((regDeg + 1 : ℕ) : ℝ) ^ 2)) *
        ((min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * ((2 * 257 ^ 12 : ℕ) : ℝ)) /
          (2 * (1 + ((2 * 257 ^ 12 : ℕ) : ℝ)))) * (φ.unsatVal / 24)) := by
        unfold regularCSPGap; ring
    _ ≤ ((regDeg : ℝ) / (2 * ((regDeg + 1 : ℕ) : ℝ) ^ 2)) *
        ((min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * ((2 * 257 ^ 12 : ℕ) : ℝ)) /
          (2 * (1 + ((2 * 257 ^ 12 : ℕ) : ℝ)))) * (G₁.toGraph colorEval).unsatVal) := by
        gcongr
    _ ≤ ((regDeg : ℝ) / (2 * ((regDeg + 1 : ℕ) : ℝ) ^ 2)) *
        (G₂.toGraph colorEval).unsatVal := by gcongr
    _ ≤ ((regularCSP φ).toGraph colorEval).unsatVal := h3'

/-- `doubleCoverWithEq` is polynomial-time computable. -/
@[fun_prop]
theorem isPolyTime_doubleCoverWithEq :
    ComputableInPolyTime doubleCoverWithEq (Graph.encoding encBool) (Graph.encoding encBool) := by
  have hlift : ComputableInPolyTime
      (fun g : Graph Bool => g.edges.flatMap fun e =>
        [⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩, ⟨2 * e.src + 1, 2 * e.dst, e.constraint⟩])
      (Graph.encoding encBool) (encList (Edge.encoding encBool)) := by
    have hs2 : ComputableInPolyTime (fun e : Edge Bool => 2 * e.src)
        (Edge.encoding encBool) encUnary :=
      ComputableInPolyTime.unary_mul' (.const 2) (Edge.isPolyTime_src .id')
    have hd2 : ComputableInPolyTime (fun e : Edge Bool => 2 * e.dst)
        (Edge.encoding encBool) encUnary :=
      ComputableInPolyTime.unary_mul' (.const 2) (Edge.isPolyTime_dst .id')
    have hstep : ComputableInPolyTime
        (fun e : Edge Bool =>
          ([⟨2 * e.src, 2 * e.dst + 1, e.constraint⟩,
            ⟨2 * e.src + 1, 2 * e.dst, e.constraint⟩] : List (Edge Bool)))
        (Edge.encoding encBool) (encList (Edge.encoding encBool)) :=
      (Edge.isPolyTime_mk hs2 (ComputableInPolyTime.unary_add' hd2 (.const 1))
        (Edge.isPolyTime_constraint .id')).cons' <|
      (Edge.isPolyTime_mk (ComputableInPolyTime.unary_add' hs2 (.const 1)) hd2
        (Edge.isPolyTime_constraint .id')).cons' (.const [])
    have hstep' : ComputableInPolyTime
        (fun p : Graph Bool × Edge Bool =>
          ([⟨2 * p.2.src, 2 * p.2.dst + 1, p.2.constraint⟩,
            ⟨2 * p.2.src + 1, 2 * p.2.dst, p.2.constraint⟩] : List (Edge Bool)))
        (encPair (Graph.encoding encBool) (Edge.encoding encBool))
        (encList (Edge.encoding encBool)) := by
      simpa only [Function.comp_def] using hstep.comp (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.flatMapWith
      (encIn := Graph.encoding encBool) (encP := Graph.encoding encBool)
      (encA := Edge.encoding encBool) (encB := Edge.encoding encBool)
      hstep' .id' (Graph.isPolyTime_edges .id')
  have heq : ComputableInPolyTime
      (fun g : Graph Bool => (List.range g.vertices).flatMap fun v =>
        [⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩])
      (Graph.encoding encBool) (encList (Edge.encoding encBool)) := by
    have hv2 : ComputableInPolyTime (fun v : ℕ => 2 * v) encUnary encUnary :=
      ComputableInPolyTime.unary_mul' (.const 2) .id'
    have hv21 : ComputableInPolyTime (fun v : ℕ => 2 * v + 1) encUnary encUnary :=
      ComputableInPolyTime.unary_add' hv2 (.const 1)
    have hstep : ComputableInPolyTime
        (fun v : ℕ => ([⟨2 * v, 2 * v + 1, false⟩, ⟨2 * v + 1, 2 * v, false⟩] : List (Edge Bool)))
        encUnary (encList (Edge.encoding encBool)) :=
      (Edge.isPolyTime_mk hv2 hv21 (.const false)).cons' <|
      (Edge.isPolyTime_mk hv21 hv2 (.const false)).cons' (.const [])
    have hstep' : ComputableInPolyTime
        (fun p : Graph Bool × ℕ =>
          ([⟨2 * p.2, 2 * p.2 + 1, false⟩, ⟨2 * p.2 + 1, 2 * p.2, false⟩] : List (Edge Bool)))
        (encPair (Graph.encoding encBool) encUnary) (encList (Edge.encoding encBool)) := by
      simpa only [Function.comp_def] using hstep.comp (ComputableInPolyTime.snd _ _)
    have hrange : ComputableInPolyTime (fun g : Graph Bool => List.range g.vertices)
        (Graph.encoding encBool) (encList encUnary) := by
      simpa only [Function.comp_def] using
        ComputableInPolyTime.range.comp (Graph.isPolyTime_vertices .id')
    exact ComputableInPolyTime.flatMapWith
      (encIn := Graph.encoding encBool) (encP := Graph.encoding encBool)
      (encA := encUnary) (encB := Edge.encoding encBool)
      hstep' .id' hrange
  unfold doubleCoverWithEq
  exact Graph.isPolyTime_mk
    (ComputableInPolyTime.unary_mul' (.const 2) (Graph.isPolyTime_vertices .id'))
    (ComputableInPolyTime.listAppend' hlift heq)

/-- `regularCSP` is polynomial-time computable. -/
@[fun_prop]
theorem isPolyTime_regularCSP :
    ComputableInPolyTime regularCSP encCNF (Graph.encoding encBool) := by
  let _ : FinEnum (ZMod 257) := FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm
  have hrot := RotationMap.polytime_arithmeticExpanderRotate (encFinEnum ExpanderLabel)
  have hdeg : ComputableInPolyTime
      (Graph.degreeReduce true RotationMap.arithmeticExpanderRotate expanderLabels)
      (Graph.encoding encBool) (Graph.encoding (Graph.encDegreeReduceConstraint encBool)) :=
    Graph.isPolyTime_degreeReduce true expanderLabels RotationMap.arithmeticExpanderRotate hrot
  have hcol : ComputableInPolyTime collapseGraph
      (Graph.encoding (Graph.encDegreeReduceConstraint encBool)) (Graph.encoding encBool) := by
    have hcc : ComputableInPolyTime collapseConstraint
        (Graph.encDegreeReduceConstraint encBool) encBool := .of_finite _
    have hedge : ComputableInPolyTime
        (fun e : Edge (Option (Bool × Bool)) =>
          (⟨e.src, e.dst, collapseConstraint e.constraint⟩ : Edge Bool))
        (Edge.encoding (Graph.encDegreeReduceConstraint encBool)) (Edge.encoding encBool) :=
      Edge.isPolyTime_mk (Edge.isPolyTime_src .id') (Edge.isPolyTime_dst .id')
        (by simpa only [Function.comp_def] using hcc.comp (Edge.isPolyTime_constraint .id'))
    have hmap : ComputableInPolyTime
        (fun g : Graph (Option (Bool × Bool)) =>
          g.edges.map fun e => (⟨e.src, e.dst, collapseConstraint e.constraint⟩ : Edge Bool))
        (Graph.encoding (Graph.encDegreeReduceConstraint encBool))
        (encList (Edge.encoding encBool)) := by
      simpa only [Function.comp_def] using
        (ComputableInPolyTime.map hedge).comp (Graph.isPolyTime_edges .id')
    unfold collapseGraph
    exact Graph.isPolyTime_mk (Graph.isPolyTime_vertices .id') hmap
  unfold regularCSP degreeReduceColor
  simpa only [Function.comp_def] using
    isPolyTime_doubleCoverWithEq.comp (hcol.comp (hdeg.comp isPolyTime_threeColoringCSP))

/-- `incEdges` is polynomial-time computable in `(G, v)`. -/
@[fun_prop]
theorem isPolyTime_incEdges :
    ComputableInPolyTime (fun p : Graph Bool × ℕ => incEdges p.1 p.2)
      (encPair (Graph.encoding encBool) encUnary) (encList (encPair encUnary encBool)) := by
  let encP := encPair (Graph.encoding encBool) encUnary
  let encH := encPair encUnary encBool
  have hlen : ComputableInPolyTime (fun p : Graph Bool × ℕ => p.1.edges.length) encP encUnary := by
    simpa only [Function.comp_def] using
      (ComputableInPolyTime.length_list (Edge.encoding encBool)).comp
        ((Graph.isPolyTime_edges .id').comp (ComputableInPolyTime.fst _ _))
  have hrange : ComputableInPolyTime (fun p : Graph Bool × ℕ => List.range p.1.edges.length)
      encP (encList encUnary) := by
    simpa only [Function.comp_def] using ComputableInPolyTime.range.comp hlen
  have hpair : ComputableInPolyTime (fun i : ℕ => ([(i, false), (i, true)] : List (ℕ × Bool)))
      encUnary (encList encH) :=
    ((ComputableInPolyTime.id'.prod (.const false)).cons'
      ((ComputableInPolyTime.id'.prod (.const true)).cons' (.const [])))
  have hpair' : ComputableInPolyTime
      (fun q : (Graph Bool × ℕ) × ℕ => ([(q.2, false), (q.2, true)] : List (ℕ × Bool)))
      (encPair encP encUnary) (encList encH) := by
    simpa only [Function.comp_def] using hpair.comp (ComputableInPolyTime.snd _ _)
  have hall : ComputableInPolyTime
      (fun p : Graph Bool × ℕ =>
        (List.range p.1.edges.length).flatMap fun i => [(i, false), (i, true)])
      encP (encList encH) :=
    ComputableInPolyTime.flatMapWith (encIn := encP) (encP := encP) (encA := encUnary)
      (encB := encH) hpair' .id' hrange
  have htest : ComputableInPolyTime
      (fun q : (Graph Bool × ℕ) × (ℕ × Bool) =>
        decide ((if q.2.2 then (q.1.1.edgeAt false q.2.1).dst
          else (q.1.1.edgeAt false q.2.1).src) = q.1.2))
      (encPair encP encH) encBool := by
    have hG : ComputableInPolyTime (fun q : (Graph Bool × ℕ) × (ℕ × Bool) => q.1.1)
        (encPair encP encH) (Graph.encoding encBool) :=
      (ComputableInPolyTime.fst _ _).fst'
    have hi : ComputableInPolyTime (fun q : (Graph Bool × ℕ) × (ℕ × Bool) => q.2.1)
        (encPair encP encH) encUnary :=
      (ComputableInPolyTime.snd _ _).fst'
    have hb : ComputableInPolyTime (fun q : (Graph Bool × ℕ) × (ℕ × Bool) => q.2.2)
        (encPair encP encH) encBool :=
      (ComputableInPolyTime.snd _ _).snd'
    have hv : ComputableInPolyTime (fun q : (Graph Bool × ℕ) × (ℕ × Bool) => q.1.2)
        (encPair encP encH) encUnary :=
      (ComputableInPolyTime.fst _ _).snd'
    have hedge : ComputableInPolyTime (fun q : (Graph Bool × ℕ) × (ℕ × Bool) =>
        q.1.1.edgeAt false q.2.1) (encPair encP encH) (Edge.encoding encBool) :=
      Graph.isPolyTime_edgeAt hG hi false
    have hend : ComputableInPolyTime (fun q : (Graph Bool × ℕ) × (ℕ × Bool) =>
        if q.2.2 then (q.1.1.edgeAt false q.2.1).dst else (q.1.1.edgeAt false q.2.1).src)
        (encPair encP encH) encUnary :=
      hb.ite (Edge.isPolyTime_dst hedge) (Edge.isPolyTime_src hedge)
    exact ComputableInPolyTime.unary_beq hend hv
  unfold incEdges
  exact ComputableInPolyTime.filterWith (encIn := encP) (encP := encP) (encA := encH)
    htest .id' hall

end Papers.arxiv_2304_02781
