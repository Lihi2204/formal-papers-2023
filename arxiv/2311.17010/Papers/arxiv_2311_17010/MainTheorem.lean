module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.ApproximationSchemes
public import Papers.arxiv_2311_17010.PolyTimeFactorization
public import Papers.arxiv_2311_17010.PolyTimeApproxEq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Main `3/2`-Approximation Theorem for `(n - 4)`-Node-Connectivity Augmentation

Combines the complement obstruction equivalence (`thm:from_connectivity_to_obstructions`),
chain decomposition (`Theorem~\ref{thm:ChainDecomposition}`), polynomial-time `4`-regular
factorization (`Corollary~\ref{cor:4regularFactorization}`), polynomial-time Minimum `N`-Edge
Cover (`Lemma~\ref{lem:SEdgeCover}`), polynomial-time degree reduction
(`Lemma~\ref{lem:reducedegrees}`), and polynomial-time degree-`≤ 2` exact solver
(`Lemma~\ref{lem:degree12edgecover}`) to prove **Theorem (`thm:3/2-apx`)** (`main.tex:173-176`)
in both complexity-theoretic (`Cslib.Complexity.NPOptimizationProblem.IsApproximate 2`) and
graph-theoretic forms, together with concrete non-degenerate witnesses.

## Main definitions

* `Papers.arxiv_2311_17010.NodeConnAug4Table`, `encNodeConnAug4Table`, `nodeConnAug4Problem`:
  formal `Cslib.Complexity.NPOptimizationProblem` for weighted `(n - 4)`-Node-Connectivity
  Augmentation.
* `Papers.arxiv_2311_17010.solve4ObstructionApprox`, `solveNodeConnAug4Approx`: end-to-end
  graph-theoretic `3/2`-approximation algorithms.

## Main results

* `Papers.arxiv_2311_17010.theorem_3_2_approx`: polynomial-time `3/2`-approximation algorithm
  for `(n - 4)`-Node-Connectivity Augmentation (`Theorem~\ref{thm:3/2-apx}`, `main.tex:173-176`),
  certified via `Turing.MultiTapeTM.ComputableInPolyTime` and
  `Cslib.Complexity.NPOptimizationProblem.IsApproximate 2`.
* `Papers.arxiv_2311_17010.theorem_3_2_approx_graph`: graph-theoretic `3/2`-approximation
  guarantee for arbitrary `NodeConnAugInstance 4` (feasible and infeasible instances).
* `Papers.arxiv_2311_17010.witness_reducedInstance_degree_zero_component`,
  `witness_caseB_component`, `witness_nodeConnAug4_nontrivial`, `witness_4regular_K5`,
  `witness_negCost_NEdgeCover`: unconditional non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2311_17010

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Graph-Theoretic `3/2`-Approximation Algorithm (`Theorem~\ref{thm:3/2-apx}`) -/

/-- End-to-end graph-theoretic `3/2`-approximation algorithm for `4`-Obstruction Covering
(`main.tex:178-182, 253-255`). -/
@[expose] def solve4ObstructionApprox (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] : Option (Finset (Sym2 (Fin inst.n))) :=
  (computePartialCover inst).bind fun F₁ =>
    (solveLowDegree4Obstruction (reducedInstance inst F₁)).map fun F₂ =>
      liftReducedCover inst F₁ F₂

/-- Decidability of adjacency in the complement of a graph with decidable adjacency. -/
@[expose, instance_reducible] def decComplAdj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : DecidableRel Gᶜ.Adj :=
  fun u v => decidable_of_iff (u ≠ v ∧ ¬ G.Adj u v) (@SimpleGraph.compl_adj _ G u v).symm

/-- Decidability of adjacency in the complement graph of `toObstructionCover`. -/
@[expose, instance_reducible] def decToObstructionCoverAdj {d : ℕ} (hd2 : 2 ≤ d)
    (inst : NodeConnAugInstance d) [DecidableRel inst.base.Adj] :
    DecidableRel (toObstructionCover hd2 inst).graph.Adj :=
  decComplAdj inst.base

private local instance instDecToObstructionCoverAdj {d : ℕ} (hd2 : 2 ≤ d)
    (inst : NodeConnAugInstance d) [DecidableRel inst.base.Adj] :
    DecidableRel (toObstructionCover hd2 inst).graph.Adj :=
  decToObstructionCoverAdj hd2 inst

/-- End-to-end graph-theoretic `3/2`-approximation algorithm for `(n - 4)`-Node-Connectivity
Augmentation (`main.tex:253-255`). -/
@[expose] def solveNodeConnAug4Approx (inst : NodeConnAugInstance 4)
    [DecidableRel inst.base.Adj] : Option (Finset (Sym2 (Fin inst.n))) :=
  @solve4ObstructionApprox (toObstructionCover (by omega) inst)
    (decToObstructionCoverAdj (by omega) inst)

/-- Graph-theoretic `3/2`-approximation guarantee for `4`-Obstruction Covering: returns `none` iff
infeasible, and otherwise returns a feasible cover of cost at most `3/2` of optimal. -/
theorem theorem_3_2_approx_obstruction (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] :
    (solve4ObstructionApprox inst = none ↔ ¬ ∃ opt, IsFeasibleObstructionCover inst opt) ∧
    ∀ F, solve4ObstructionApprox inst = some F →
      IsFeasibleObstructionCover inst F ∧
      ∀ opt, IsFeasibleObstructionCover inst opt →
        2 * coverCost inst F ≤ 3 * coverCost inst opt := by
  have hred := lemma_reducedegrees inst
  unfold solve4ObstructionApprox
  cases hpc : computePartialCover inst with
  | none =>
    simp only [Option.bind_none, true_iff, reduceCtorEq, false_imp_iff, implies_true, and_true]
    exact hred.1 hpc
  | some F₁ =>
    simp only [Option.bind_some]
    obtain ⟨_, hhalf, hdeg2, hopt_red, hlift⟩ := hred.2 F₁ hpc
    have hlow := lemma_degree12edgecover (reducedInstance inst F₁) hdeg2
    cases hsol : solveLowDegree4Obstruction (reducedInstance inst F₁) with
    | none =>
      change (Option.map (liftReducedCover inst F₁) none = none ↔ _) ∧
        ∀ F, Option.map (liftReducedCover inst F₁) none = some F → _
      simp only [Option.map_none, true_iff, reduceCtorEq, false_imp_iff, implies_true, and_true]
      rintro ⟨opt, hopt⟩
      obtain ⟨opt'', hopt'', _⟩ := hopt_red opt hopt
      exact hlow.1.mp hsol ⟨opt'', hopt''⟩
    | some F₂ =>
      change (some (liftReducedCover inst F₁ F₂) = none ↔ _) ∧
        ∀ F, some (liftReducedCover inst F₁ F₂) = some F → _
      simp only [reduceCtorEq, false_iff, not_not, Option.some.injEq]
      obtain ⟨hF2_feas, hF2_opt⟩ := hlow.2 F₂ hsol
      obtain ⟨hlift_feas, hlift_cost⟩ := hlift F₂ hF2_feas
      refine ⟨⟨_, hlift_feas⟩, fun F hF => ?_⟩
      subst hF
      refine ⟨hlift_feas, fun opt hopt => ?_⟩
      obtain ⟨opt'', hopt''_feas, hopt''_cost⟩ := hopt_red opt hopt
      have hF2_le := (hF2_opt opt'' hopt''_feas).trans hopt''_cost
      have hF1_le := hhalf opt hopt
      omega

/-- **Theorem (`thm:3/2-apx`, `main.tex:173-176`) — Graph-Theoretic Form**:
`solveNodeConnAug4Approx`
decides feasibility for every `(n - 4)`-Node-Connectivity Augmentation instance `inst` and,
whenever feasible, computes a feasible augmentation of cost at most `3/2` of optimal. -/
theorem theorem_3_2_approx_graph (inst : NodeConnAugInstance 4) [DecidableRel inst.base.Adj] :
    (solveNodeConnAug4Approx inst = none ↔ ¬ ∃ opt, IsFeasibleAug inst opt) ∧
    ∀ F, solveNodeConnAug4Approx inst = some F →
      IsFeasibleAug inst F ∧
      ∀ opt, IsFeasibleAug inst opt → 2 * augCost inst F ≤ 3 * augCost inst opt := by
  have hobs := @theorem_3_2_approx_obstruction (toObstructionCover (by omega) inst)
    (decToObstructionCoverAdj (by omega) inst)
  unfold solveNodeConnAug4Approx
  refine ⟨?_, fun F hF => ?_⟩
  · exact hobs.1.trans (not_congr (exists_congr fun opt =>
      (isFeasibleAug_iff_isFeasibleObstructionCover (by omega) inst opt).symm))
  · obtain ⟨hfeas, hapx⟩ := hobs.2 F hF
    refine ⟨(isFeasibleAug_iff_isFeasibleObstructionCover (by omega) inst F).mpr hfeas,
      fun opt hopt => ?_⟩
    have h := hapx opt ((isFeasibleAug_iff_isFeasibleObstructionCover (by omega) inst opt).mp hopt)
    simpa [augCost_eq_coverCost (by omega) inst] using h

/-! ### Formal `NPOptimizationProblem` and Polynomial-Time `3/2`-Approximation Theorem -/

/-- Feasible table-encoded instance of weighted `(n - 4)`-Node-Connectivity Augmentation:
an `n`-vertex `(n - 4)`-vertex-connected base graph (`n ≥ 4`), candidate non-edge links, and
binary natural link costs admitting at least one feasible augmentation. -/
@[ext]
structure NodeConnAug4Table where
  /-- Adjacency table of the `(n - 4)`-vertex-connected base graph. -/
  base : List (List Bool)
  /-- Adjacency table of available candidate links. -/
  links : List (List Bool)
  /-- Binary natural-number link cost matrix. -/
  cost : List (List ℕ)
  /-- Standing size assumption `4 ≤ n`. -/
  hd : 4 ≤ base.length
  /-- Base graph is `(n - 4)`-vertex-connected. -/
  hconn : (tableSimpleGraph base).IsVertexConnected (base.length - 4)
  /-- At least one feasible augmentation exists (required by `NPOptimizationProblem`). -/
  hfeas : ∃ E, checkFeasibleNodeConnAug4 base links E = true

/-- Canonical binary encoding of `NodeConnAug4Table` reusing `encObs4Table`. -/
def encNodeConnAug4Table : NodeConnAug4Table ↪ List Bool where
  toFun a := encObs4Table (a.base, a.links, a.cost)
  inj' a b h := by
    have hp := encObs4Table.injective h
    exact NodeConnAug4Table.ext (congrArg Prod.fst hp)
      (congrArg (fun p => p.2.1) hp) (congrArg (fun p => p.2.2) hp)

private lemma computableInPolyTime_toObs4Table :
    ComputableInPolyTime (fun a : NodeConnAug4Table => (a.base, a.links, a.cost))
      encNodeConnAug4Table encObs4Table :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem nodeConnAug4Problem_feasible_mem_P :
    {ab : NodeConnAug4Table × List (ℕ × ℕ) |
      checkFeasibleNodeConnAug4 ab.1.base ab.1.links ab.2 = true} ∈
      P (encPair encNodeConnAug4Table encEdgeList) := by
  rw [mem_P]
  refine ⟨fun p => checkFeasibleNodeConnAug4 p.1.base p.1.links p.2, ?_, fun _ => Iff.rfl⟩
  have hobs := computableInPolyTime_toObs4Table.comp (fst encNodeConnAug4Table encEdgeList)
  have hbase := (fst encAdjTable (encPair encAdjTable encNatTable)).comp hobs
  have hlinks := (fst encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
  have hE := snd encNodeConnAug4Table encEdgeList
  exact computableInPolyTime_checkFeasibleNodeConnAug4.comp ((hbase.prod hlinks).prod hE)

private theorem nodeConnAug4Problem_solution_length_bound :
    ∃ p : Polynomial ℕ, ∀ (a : NodeConnAug4Table) (E : List (ℕ × ℕ)),
      checkFeasibleNodeConnAug4 a.base a.links E = true →
        (encEdgeList E).length ≤ p.eval (encNodeConnAug4Table a).length := by
  refine ⟨Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2, fun a E hE => ?_⟩
  obtain ⟨hlen, hdom, _⟩ :=
    checkFeasibleNodeConnAug4_props a.base a.links a.cost a.hd a.hconn E hE
  have hEL := length_encEdgeList_le E (a.base.length * a.base.length) a.base.length hlen
    (fun e he => ⟨le_of_lt (hdom e he).1, le_of_lt (hdom e he).2⟩)
  have hn_le : a.base.length ≤ (encNodeConnAug4Table a).length := by
    have h1 := SizedListEncoding.length_le (encA := encList encBool) (encL := encAdjTable) a.base
    have h2 : (encAdjTable a.base).length ≤ (encNodeConnAug4Table a).length := by
      change (encAdjTable a.base).length ≤
        (encPair encAdjTable (encPair encAdjTable encNatTable) (a.base, a.links, a.cost)).length
      rw [length_encPair]
      dsimp only
      omega
    omega
  set n := a.base.length
  set L := (encNodeConnAug4Table a).length
  have hmul : n * n * (2 * (3 * n + 1) + 1) ≤ 6 * L ^ 3 + 3 * L ^ 2 := by
    have h3 : n ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hn_le 3
    have h2 : n ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hn_le 2
    have hring : n * n * (2 * (3 * n + 1) + 1) = 6 * n ^ 3 + 3 * n ^ 2 := by ring
    omega
  have heval : (Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2).eval L =
      6 * L ^ 3 + 3 * L ^ 2 := by
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [heval]
  exact hEL.trans hmul

private theorem nodeConnAug4Problem_computableInPolyTime_value :
    ComputableInPolyTime (fun p : NodeConnAug4Table × List (ℕ × ℕ) =>
        coverListCostTable p.1.cost p.2)
      (encPair encNodeConnAug4Table encEdgeList) encNat := by
  have hobs := computableInPolyTime_toObs4Table.comp (fst encNodeConnAug4Table encEdgeList)
  have hcost := (snd encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
  have hE := snd encNodeConnAug4Table encEdgeList
  exact computableInPolyTime_coverListCostTable.comp (hcost.prod hE)

/-- The weighted `(n - 4)`-Node-Connectivity Augmentation problem formalized as a
`Cslib.Complexity.NPOptimizationProblem`. -/
def nodeConnAug4Problem : NPOptimizationProblem encNodeConnAug4Table encEdgeList where
  Feasible a E := checkFeasibleNodeConnAug4 a.base a.links E = true
  exists_feasible a := a.hfeas
  feasible_mem_P := nodeConnAug4Problem_feasible_mem_P
  solution_length_bound := nodeConnAug4Problem_solution_length_bound
  value p := coverListCostTable p.1.cost p.2
  computableInPolyTime_value := nodeConnAug4Problem_computableInPolyTime_value
  goal := .minimize

private lemma nodeConnAug4Problem_feasible (a : NodeConnAug4Table) (E : List (ℕ × ℕ)) :
    nodeConnAug4Problem.Feasible a E ↔ checkFeasibleNodeConnAug4 a.base a.links E = true :=
  Iff.rfl

private lemma nodeConnAug4Problem_value (a : NodeConnAug4Table) (E : List (ℕ × ℕ)) :
    nodeConnAug4Problem.value (a, E) = coverListCostTable a.cost E :=
  rfl

private lemma nodeConnAug4Problem_goal : nodeConnAug4Problem.goal = .minimize :=
  rfl

/-- **Theorem (`thm:3/2-apx`, `main.tex:173-176`)**: There is a polynomial-time
`3/2`-approximation algorithm for the weighted `(n - 4)`-Node-Connectivity Augmentation problem,
certified in `Turing.MultiTapeTM.ComputableInPolyTime` and
`Cslib.Complexity.NPOptimizationProblem.IsApproximate 2`. -/
theorem theorem_3_2_approx :
    ∃ solve : NodeConnAug4Table → List (ℕ × ℕ),
      ComputableInPolyTime solve encNodeConnAug4Table encEdgeList ∧
      ∀ a : NodeConnAug4Table, nodeConnAug4Problem.IsApproximate 2 a (solve a) := by
  refine ⟨fun a => (solveNodeConnAug4ApproxTable a.base a.links a.cost).getD [], ?_, fun a => ?_⟩
  · have hopt := computableInPolyTime_solveNodeConnAug4ApproxTable.comp
      computableInPolyTime_toObs4Table
    have helim := optionElimWithInput
      (body := fun (_ : NodeConnAug4Table) (E : List (ℕ × ℕ)) => E)
      hopt (const (encOut := encEdgeList) []) (snd encNodeConnAug4Table encEdgeList)
    have hEq : (fun a : NodeConnAug4Table =>
        (solveNodeConnAug4ApproxTable a.base a.links a.cost).elim [] fun E => E) =
        fun a => (solveNodeConnAug4ApproxTable a.base a.links a.cost).getD [] := by
      funext a; cases solveNodeConnAug4ApproxTable a.base a.links a.cost <;> rfl
    exact hEq ▸ helim
  · have hspec := solveNodeConnAug4ApproxTable_spec a.base a.links a.cost a.hd a.hconn
    obtain ⟨E₀, hE₀⟩ := a.hfeas
    have hE₀_aug := ((checkFeasibleNodeConnAug4_iff a.base a.links a.cost a.hd a.hconn E₀).mp
      hE₀).2.2
    dsimp only
    cases hsol : solveNodeConnAug4ApproxTable a.base a.links a.cost with
    | none => exact absurd ⟨_, hE₀_aug⟩ (hspec.1.mp hsol)
    | some E =>
      obtain ⟨hdom, hnd, hcostE, hfeasE, hapx⟩ := hspec.2 E hsol
      rw [Option.getD_some]
      dsimp only [NPOptimizationProblem.IsApproximate]
      rw [nodeConnAug4Problem_goal]
      have hchkE : checkFeasibleNodeConnAug4 a.base a.links E = true :=
        (checkFeasibleNodeConnAug4_iff a.base a.links a.cost a.hd a.hconn E).mpr
          ⟨fun e he => let h := hdom e he; ⟨h.1, h.2.1, by omega⟩, hnd, hfeasE⟩
      refine ⟨(nodeConnAug4Problem_feasible a E).mpr hchkE, fun other hother => ?_⟩
      have hother' := (nodeConnAug4Problem_feasible a other).mp hother
      have hoth_aug := ((checkFeasibleNodeConnAug4_iff a.base a.links a.cost a.hd a.hconn
        other).mp hother').2.2
      have hoth_cost := (checkFeasibleNodeConnAug4_props a.base a.links a.cost a.hd a.hconn
        other hother').2.2
      rw [nodeConnAug4Problem_value, nodeConnAug4Problem_value, hcostE, hoth_cost]
      exact hapx _ hoth_aug

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- `6`-vertex graph consisting of an isolated `4`-cycle `0 - 1 - 2 - 3 - 0` plus two isolated
vertices `4, 5` (complement of the `2`-vertex-connected graph `K_6 \ C_4`). -/
private def c4Graph6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
    (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
    (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2) ∨
    (u.1 = 3 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = 3)
  symm := ⟨fun u v => by revert u v; decide⟩
  loopless := ⟨fun u => by revert u; decide⟩

private local instance instDecC4Graph6 : DecidableRel c4Graph6.Adj :=
  fun u v => by unfold c4Graph6; infer_instance

private lemma degree_eq_of_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) (v : Fin n) :
    G₁.degree v = G₂.degree v := by
  subst h
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  rfl

private theorem c4Graph6_no5 : ∀ A B : Finset (Fin 6), ¬ IsObstruction c4Graph6 5 A B :=
  (no_obstruction_five_iff c4Graph6).mpr ⟨by decide, by decide⟩

private theorem c4Graph6_compl_conn : c4Graph6ᶜ.IsVertexConnected (6 - 4) :=
  (isVertexConnected_sub_iff_no_obstruction (by omega) (by omega) c4Graph6ᶜ).mpr
    (by simpa [compl_compl] using c4Graph6_no5)

private lemma reducedInstance_empty_has_deg_zero_comp (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (hdeg_le2 : ∀ v : Fin inst.n, inst.graph.degree v ≤ 2)
    {a b c d : Fin inst.n} (hsq : IsSquare inst.graph a b c d) :
    (∃ comp ∈ (findChainDecompositionData (reducedInstance inst ∅).graph).1,
      componentDegree (reducedInstance inst ∅).graph comp.verts = 0) ∧
    ¬ (∀ comp ∈ (findChainDecompositionData (reducedInstance inst ∅).graph).1,
      componentDegree (reducedInstance inst ∅).graph comp.verts = 1 ∨
      componentDegree (reducedInstance inst ∅).graph comp.verts = 2) := by
  have hnocut : ∀ u v : Fin inst.n, isCutEdgeBool inst s(u, v) = false := by
    intro u v
    rw [Bool.eq_false_iff]; intro hcut
    obtain ⟨comp, hc, hce⟩ := (isCutEdgeBool_eq_true_iff inst s(u, v)).mp hcut
    have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
    obtain ⟨_, ⟨w, hw, hwe⟩, ⟨z, hz, hze⟩⟩ := mem_cutEdges_iff.mp hce
    have hwc : w ∈ corners inst.graph comp.verts := by
      refine mem_corners_iff.mpr ⟨hw, z, hz, ?_⟩
      have hadj := (mem_cutEdges_iff.mp hce).1
      have hpair : s(u, v) = s(w, z) := by
        rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> rcases Sym2.mem_iff.mp hze with rfl | rfl
        · exact absurd hw hz
        · rfl
        · exact Sym2.eq_swap
        · exact absurd hw hz
      rw [hpair] at hadj; exact hadj
    have hdeg3 := (existsUnique_out_neighbor_of_mem_corners inst.degree_le_three
      (hspec.1 comp hc) hwc).1
    have := hdeg_le2 w; omega
  have hred_deg : ∀ x : Fin (reducedInstance inst ∅).n,
      (reducedInstance inst ∅).graph.degree x ≤ 2 := by
    intro x
    have hsub1 : (reducedInstance inst ∅).graph.neighborFinset x ⊆
        (inst.graph.neighborFinset (projVert x)).image
          (fun w => ⟨w.1, by change w.1 < 2 * inst.n; omega⟩) := by
      intro y hy
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
      have hcond := hadj.2
      rw [hnocut (projVert x) (projVert y)] at hcond
      have hyl : y.1 < inst.n := hcond.2
      refine Finset.mem_image.mpr ⟨projVert y,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.1, ?_⟩
      let y' : Fin (2 * inst.n) := ⟨y.1, y.2⟩
      have hy' : (projVert y').1 = y.1 := by rw [projVert_eq]; simp [y', hyl]
      ext; exact hy'
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub1).trans (Finset.card_image_le.trans
      (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_le2 (projVert x)))
  have hadj_r : ∀ u v : Fin inst.n, inst.graph.Adj u v →
      (reducedInstance inst ∅).graph.Adj
        ⟨u.1, by change u.1 < 2 * inst.n; omega⟩
        ⟨v.1, by change v.1 < 2 * inst.n; omega⟩ := fun u v huv => by
    refine ⟨?_, ?_⟩
    · let u' : Fin (2 * inst.n) := ⟨u.1, by omega⟩
      let v' : Fin (2 * inst.n) := ⟨v.1, by omega⟩
      have hu' : projVert u' = u := by rw [projVert_eq]; simp [u', u.2]
      have hv' : projVert v' = v := by rw [projVert_eq]; simp [v', v.2]
      change inst.graph.Adj (projVert u') (projVert v')
      rw [hu', hv']; exact huv
    · rw [hnocut]; exact ⟨u.2, v.2⟩
  have hsq_red : IsSquare (reducedInstance inst ∅).graph
      ⟨a.1, by change a.1 < 2 * inst.n; omega⟩
      ⟨b.1, by change b.1 < 2 * inst.n; omega⟩
      ⟨c.1, by change c.1 < 2 * inst.n; omega⟩
      ⟨d.1, by change d.1 < 2 * inst.n; omega⟩ := by
    rcases hsq with ⟨hnd, hab, hbc, hcd, hda⟩
    refine ⟨?_, hadj_r a b hab, hadj_r b c hbc, hadj_r c d hcd, hadj_r d a hda⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, Fin.ext_iff] at hnd ⊢
    exact hnd
  have hspec_r := findChainDecompositionData_spec (reducedInstance inst ∅).graph
    (reducedInstance inst ∅).no_larger_obstruction
  obtain ⟨comp, hcomp, _, _, _, _⟩ := hspec_r.2.2.2.2.2 _ _ _ _ hsq_red
  have hdeg0 : componentDegree (reducedInstance inst ∅).graph comp.verts = 0 := by
    rw [componentDegree_eq_card_corners (reducedInstance inst ∅).degree_le_three
      (hspec_r.1 comp hcomp)]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
    have h3 := (existsUnique_out_neighbor_of_mem_corners (reducedInstance inst ∅).degree_le_three
      (hspec_r.1 comp hcomp) hw).1
    have h2 := hred_deg w
    omega
  exact ⟨⟨comp, hcomp, hdeg0⟩, fun hall => by
    rcases hall comp hcomp with h1 | h2 <;> omega⟩

/-- **Formalization Note Witness (`main.tex:237` vs. `main.tex:231, 254`)**: On the `6`-vertex
`(n - 4)`-vertex-connected graph `H = K_6 \ C_4`, `computePartialCover` returns `some ∅` and the
reduced instance `reducedInstance inst ∅` contains a chain component of cut degree **`0`**
(disproving the strict "degree `1` or `2`" phrasing of `main.tex:237` while satisfying the
"degree at most `2`" phrasing of `main.tex:231, 254`). -/
theorem witness_reducedInstance_degree_zero_component :
    ∃ (aug : NodeConnAugInstance 4) (_ : DecidableRel aug.base.Adj),
      aug.n = 6 ∧
      let inst := toObstructionCover (by omega) aug
      let _ : DecidableRel inst.graph.Adj := decToObstructionCoverAdj (by omega) aug
      computePartialCover inst = some ∅ ∧
      (∃ comp ∈ (findChainDecompositionData (reducedInstance inst ∅).graph).1,
        componentDegree (reducedInstance inst ∅).graph comp.verts = 0) ∧
      ¬ (∀ comp ∈ (findChainDecompositionData (reducedInstance inst ∅).graph).1,
        componentDegree (reducedInstance inst ∅).graph comp.verts = 1 ∨
        componentDegree (reducedInstance inst ∅).graph comp.verts = 2) := by
  let aug : NodeConnAugInstance 4 :=
    { n := 6, hd := by omega, base := c4Graph6ᶜ, base_connected := c4Graph6_compl_conn,
      links := c4Graph6.edgeFinset,
      links_subset_compl :=
        fun e he => by simpa [compl_compl] using SimpleGraph.mem_edgeFinset.mp he,
      cost := fun _ => 1 }
  have hdec : DecidableRel aug.base.Adj := decComplAdj c4Graph6
  refine ⟨aug, hdec, rfl, ?_⟩
  have h24 : 2 ≤ 4 := by decide
  have hG_eq : (toObstructionCover h24 aug).graph = c4Graph6 := compl_compl c4Graph6
  have hdeg_le2 : ∀ v : Fin (toObstructionCover h24 aug).n,
      (toObstructionCover h24 aug).graph.degree v ≤ 2 := by
    intro v
    have hle : ∀ x : Fin 6, c4Graph6.degree x ≤ 2 := by decide
    have hEq := @degree_eq_of_eq 6 (toObstructionCover h24 aug).graph c4Graph6
      (instDecToObstructionCoverAdj h24 aug) instDecC4Graph6 hG_eq v
    exact hEq.trans_le (hle v)
  -- `{s(0, 1)}` is a feasible `4`-obstruction cover of `inst` of cost `1`:
  have hfeas1 : IsFeasibleObstructionCover (toObstructionCover h24 aug)
      {s((0 : Fin 6), (1 : Fin 6))} := by
    rw [isFeasibleObstructionCover_four_iff (toObstructionCover h24 aug)]
    refine ⟨?_, fun v hv => absurd hv (by have := hdeg_le2 v; omega), fun a b c d hsq => ?_⟩
    · intro e he; rw [Finset.mem_singleton.mp he]
      exact SimpleGraph.mem_edgeFinset.mpr (by decide)
    · have hsq' : IsSquare c4Graph6 (a : Fin 6) b c d := by
        rw [← hG_eq]; exact hsq
      have h01 : ∀ x y z w : Fin 6, IsSquare c4Graph6 x y z w →
          s(x, y) = s(0, 1) ∨ s(y, z) = s(0, 1) ∨ s(z, w) = s(0, 1) ∨ s(w, x) = s(0, 1) := by
        simp only [isSquare_iff]; decide
      rcases h01 a b c d hsq' with h | h | h | h
      · exact Or.inl (Finset.mem_singleton.mpr h)
      · exact Or.inr (Or.inl (Finset.mem_singleton.mpr h))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mpr h)))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mpr h)))
  have hred := lemma_reducedegrees (toObstructionCover h24 aug)
  cases hpc : computePartialCover (toObstructionCover h24 aug) with
  | none => exact absurd ⟨_, hfeas1⟩ (hred.1 hpc)
  | some F₁ =>
    obtain ⟨_, hhalf, _, _, _⟩ := hred.2 F₁ hpc
    have hcost1 : coverCost (toObstructionCover h24 aug)
        {s((0 : Fin 6), (1 : Fin 6))} = 1 := by
      change ∑ _e ∈ ({s((0 : Fin 6), (1 : Fin 6))} : Finset (Sym2 (Fin 6))), (1 : ℕ) = 1
      simp
    have hF1_zero : coverCost (toObstructionCover h24 aug) F₁ = 0 := by
      have := hhalf _ hfeas1; rw [hcost1] at this; omega
    have hF1_emp : F₁ = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
      have h0 := Finset.sum_eq_zero_iff.mp hF1_zero e he
      change (1 : ℕ) = 0 at h0; exact Nat.one_ne_zero h0
    rw [hF1_emp] at hpc
    have hsq0 : IsSquare (toObstructionCover h24 aug).graph
        (0 : Fin 6) (1 : Fin 6) (2 : Fin 6) (3 : Fin 6) := by
      rw [hG_eq]; change IsSquare c4Graph6 (0 : Fin 6) 1 2 3; simp only [isSquare_iff]; decide
    exact ⟨hpc, reducedInstance_empty_has_deg_zero_comp (toObstructionCover h24 aug) hdeg_le2 hsq0⟩

/-- `6`-vertex graph with a `4`-cycle `0 - 1 - 2 - 3 - 0` plus two pendant edges `0 - 4` and
`2 - 5` (having both `K_{1,3}` obstructions at `0, 2` and a `C_4` obstruction, and realizing a
strictly supermodular Case-B component of cut degree `2`). -/
private def caseBGraph6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
    (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
    (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2) ∨
    (u.1 = 3 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = 3) ∨
    (u.1 = 0 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 0) ∨
    (u.1 = 2 ∧ v.1 = 5) ∨ (u.1 = 5 ∧ v.1 = 2)
  symm := ⟨fun u v => by revert u v; decide⟩
  loopless := ⟨fun u => by revert u; decide⟩

private local instance instDecCaseBGraph6 : DecidableRel caseBGraph6.Adj :=
  fun u v => by unfold caseBGraph6; infer_instance

private theorem caseBGraph6_no5 : ∀ A B : Finset (Fin 6), ¬ IsObstruction caseBGraph6 5 A B :=
  (no_obstruction_five_iff caseBGraph6).mpr ⟨by decide, by decide⟩

/-- **Case-B Component Witness**: There exists a `6`-vertex `4`-Obstruction Covering instance in
which every chain component has cut degree `≤ 2` and a chain component satisfies
`isCaseBComp inst comp = true` (strict supermodularity `v₁ + v₂ < v₀ + v₁₂`). -/
theorem witness_caseB_component :
    ∃ (inst : ObstructionCoverInstance 4) (_ : DecidableRel inst.graph.Adj),
      inst.n = 6 ∧
      (∀ comp ∈ (findChainDecompositionData inst.graph).1,
        componentDegree inst.graph comp.verts ≤ 2) ∧
      ∃ comp ∈ (findChainDecompositionData inst.graph).1, isCaseBComp inst comp = true := by
  let inst : ObstructionCoverInstance 4 :=
    { n := 6, hd := by omega, graph := caseBGraph6, no_larger_obstruction := caseBGraph6_no5,
      links := caseBGraph6.edgeFinset,
      links_subset_edges := fun e he => SimpleGraph.mem_edgeFinset.mp he,
      cost := fun _ => 1 }
  refine ⟨inst, instDecCaseBGraph6, rfl, ?_⟩
  have hspec := findChainDecompositionData_spec caseBGraph6 caseBGraph6_no5
  rcases hfd : findChainDecompositionData caseBGraph6 with ⟨comps, lon⟩
  rw [hfd] at hspec
  have hcomps_eq : (findChainDecompositionData caseBGraph6).1 = comps := by rw [hfd]
  have hsq : IsSquare caseBGraph6 0 1 2 3 := by rw [isSquare_iff]; decide
  obtain ⟨comp, hcomp, h0, h1, h2, h3⟩ := hspec.2.2.2.2.2 0 1 2 3 hsq
  have hval := hspec.1 comp hcomp
  have hmin_deg2 : ∀ c : ChainComponent (Fin 6), c.IsValid caseBGraph6 →
      ∀ x ∈ c.verts, 2 ≤ caseBGraph6.degree x := by
    intro c hc x hx
    have hcard2 : ∀ u v : Fin 6, u ≠ v → caseBGraph6.Adj x u → caseBGraph6.Adj x v →
        2 ≤ caseBGraph6.degree x := fun u v huv hu hv => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : ({u, v} : Finset (Fin 6)) ⊆ caseBGraph6.neighborFinset x := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ‹_›
      simpa [Finset.card_pair huv] using Finset.card_le_card hsub
    cases c with
    | hexagon S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ =>
      obtain ⟨hnd, hmem, hz1, hz2, hz3, h112, h212, h223, h323, h331, h131⟩ := hc
      have hx' := (hmem x).mp hx
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnd hx'
      rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcard2 a₁ a₂ hnd.2.1.1 hz1 hz2
      · exact hcard2 z b₁₂ hnd.1.2.2.2.1 hz1.symm h112
      · exact hcard2 z b₁₂ hnd.1.2.2.2.1 hz2.symm h212
      · exact hcard2 z b₂₃ hnd.1.2.2.2.2.1 hz3.symm h323
      · exact hcard2 a₁ a₂ hnd.2.1.1 h112.symm h212.symm
      · exact hcard2 a₂ a₃ hnd.2.2.1.1 h223.symm h323.symm
      · exact hcard2 a₃ a₁ (Ne.symm hnd.2.1.2.1) h331.symm h131.symm
    | ladder S u v =>
      obtain ⟨hr, hvlen, hnd, hmem, hsqL⟩ := hc
      rcases List.mem_append.mp ((hmem x).mp hx) with hxu | hxv
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxu
        by_cases hlt : i + 1 < u.length
        · have hs := hsqL i hlt (by omega)
          have hnd4 := hs.1
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
          exact hcard2 _ _ hnd4.2.1.2 hs.2.1 hs.2.2.2.2.symm
        · have hi0 : i - 1 + 1 < u.length := by omega
          have hs := hsqL (i - 1) hi0 (by omega)
          have hEq : u[i - 1 + 1]'hi0 = u[i]'hi := by congr 1; omega
          rw [hEq] at hs
          have hnd4 := hs.1
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
          exact hcard2 _ _ hnd4.1.2.1 hs.2.2.2.2 hs.2.2.2.1.symm
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxv
        by_cases hlt : i + 1 < u.length
        · have hs := hsqL i hlt (by omega)
          have hnd4 := hs.1
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
          exact hcard2 _ _ hnd4.1.2.1 hs.2.1.symm hs.2.2.1
        · have hi0 : i - 1 + 1 < u.length := by omega
          have hs := hsqL (i - 1) hi0 (by omega)
          have hEq : v[i - 1 + 1]'(by omega) = v[i]'hi := by congr 1; omega
          rw [hEq] at hs
          have hnd4 := hs.1
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
          exact hcard2 _ _ hnd4.2.1.2 hs.2.2.1.symm hs.2.2.2.1
  have hcomp_verts : comp.verts = {0, 1, 2, 3} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx; fin_cases x
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exfalso
        have h2 := hmin_deg2 comp hval 4 hx
        have h1 : caseBGraph6.degree 4 = 1 := by decide
        omega
      · exfalso
        have h2 := hmin_deg2 comp hval 5 hx
        have h1 : caseBGraph6.degree 5 = 1 := by decide
        omega
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hall_eq : ∀ c ∈ comps, c = comp := by
    intro c hc; by_contra hne
    have hdisj : Disjoint c.verts comp.verts := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcomp
      have hij : i ≠ j := fun h => hne (by subst h; rfl)
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hspec.2.1) i j hi hj hlt
      · exact ((List.pairwise_iff_getElem.mp hspec.2.1) j i hj hi hgt).symm
    have hcard_ge4 : 4 ≤ c.verts.card := by
      have hcval := hspec.1 c hc
      cases c with
      | hexagon S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ =>
        have hEq : S = [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁].toFinset := by
          ext x; simpa using hcval.2.1 x
        rw [ChainComponent.verts_hexagon, hEq, List.toFinset_card_of_nodup hcval.1]; simp
      | ladder S u v =>
        have hEq : S = (u ++ v).toFinset := by ext x; simpa using hcval.2.2.2.1 x
        rw [ChainComponent.verts_ladder, hEq, List.toFinset_card_of_nodup hcval.2.2.1,
          List.length_append]
        have := hcval.1; have := hcval.2.1; omega
    have hle : (c.verts ∪ comp.verts).card ≤ 6 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (c.verts ∪ comp.verts)
    rw [Finset.card_union_of_disjoint hdisj, hcomp_verts] at hle
    have h4 : ({0, 1, 2, 3} : Finset (Fin 6)).card = 4 := by decide
    omega
  have hcorners : corners caseBGraph6 comp.verts = {0, 2} := by
    ext x; rw [mem_corners_iff, hcomp_verts]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases x <;> decide
  have hdeg2_all : ∀ c ∈ comps, componentDegree caseBGraph6 c.verts ≤ 2 := by
    intro c hc
    rw [hall_eq c hc, componentDegree_eq_card_corners inst.degree_le_three hval, hcorners]
    decide
  refine ⟨hdeg2_all, comp, hcomp, ?_⟩
  have hac_set : activeCorners inst comp = {0, 2} := by
    ext x
    simp only [activeCorners_eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rw [show corners inst.graph comp.verts = {0, 2} from hcorners]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, s(0, 4), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
          (by decide), fun c hc hall => ?_⟩, by simp⟩
        rw [show (findChainDecompositionData inst.graph).1 = comps from hcomps_eq] at hc
        rw [hall_eq c hc, hcomp_verts] at hall
        have h4m : (4 : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := hall 4 (by simp)
        exact absurd h4m (by decide)
      · refine ⟨Or.inr rfl, s(2, 5), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
          (by decide), fun c hc hall => ?_⟩, by simp⟩
        rw [show (findChainDecompositionData inst.graph).1 = comps from hcomps_eq] at hc
        rw [hall_eq c hc, hcomp_verts] at hall
        have h5m : (5 : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := hall 5 (by simp)
        exact absurd h5m (by decide)
  have hac_list : activeCornersList inst comp = [0, 2] := by
    simp only [activeCornersList_eq]; simp only [hac_set]; decide
  have hsq_only : ∀ a b c' d : Fin 6, IsSquare caseBGraph6 a b c' d →
      a ∈ ({0, 1, 2, 3} : Finset (Fin 6)) → b ∈ ({0, 1, 2, 3} : Finset (Fin 6)) →
      c' ∈ ({0, 1, 2, 3} : Finset (Fin 6)) → d ∈ ({0, 1, 2, 3} : Finset (Fin 6)) →
      (s(a, b) = s(0, 1) ∨ s(b, c') = s(0, 1) ∨ s(c', d) = s(0, 1) ∨ s(d, a) = s(0, 1)) ∧
      (s(a, b) = s(2, 3) ∨ s(b, c') = s(2, 3) ∨ s(c', d) = s(2, 3) ∨ s(d, a) = s(2, 3)) := by
    simp only [isSquare_iff]; decide
  have h01_int : s((0 : Fin 6), (1 : Fin 6)) ∈ internalLinks inst comp := by
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (by decide), fun w hw => ?_⟩
    rw [hcomp_verts]; rcases Sym2.mem_iff.mp hw with rfl | rfl <;> decide
  have h23_int : s((2 : Fin 6), (3 : Fin 6)) ∈ internalLinks inst comp := by
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (by decide), fun w hw => ?_⟩
    rw [hcomp_verts]; rcases Sym2.mem_iff.mp hw with rfl | rfl <;> decide
  have hcost_card : ∀ F : Finset (Sym2 (Fin 6)), coverCost inst F = F.card := fun F => by
    simp [coverCost_eq_sum, inst]
  have hloc_01 : IsLocalCompCover inst comp {2} {s(0, 1)} := by
    refine ⟨Finset.singleton_subset_iff.mpr h01_int, fun v hv hdv hnv => ?_,
      fun a b c' d hs ha hb hc' hd' => ?_⟩
    · rw [hcomp_verts] at hv; change caseBGraph6.degree v = 3 at hdv
      have hv0 : v = 0 := by revert v hv hdv hnv; decide
      subst hv0; exact ⟨s(0, 1), by simp, by simp⟩
    · rw [hcomp_verts] at ha hb hc' hd'
      simpa using (hsq_only a b c' d hs ha hb hc' hd').1
  have hloc_23 : IsLocalCompCover inst comp {0} {s(2, 3)} := by
    refine ⟨Finset.singleton_subset_iff.mpr h23_int, fun v hv hdv hnv => ?_,
      fun a b c' d hs ha hb hc' hd' => ?_⟩
    · rw [hcomp_verts] at hv; change caseBGraph6.degree v = 3 at hdv
      have hv2 : v = 2 := by revert v hv hdv hnv; decide
      subst hv2; exact ⟨s(2, 3), by simp, by simp⟩
    · rw [hcomp_verts] at ha hb hc' hd'
      simpa using (hsq_only a b c' d hs ha hb hc' hd').2
  have hloc_12 : IsLocalCompCover inst comp {0, 2} {s(0, 1)} :=
    isLocalCompCover_mono inst comp (by decide) hloc_01
  have hloc_0 : IsLocalCompCover inst comp ∅ {s(0, 1), s(2, 3)} := by
    have hsub0 : ({s((0 : Fin 6), (1 : Fin 6)), s(2, 3)} : Finset _) ⊆ internalLinks inst comp := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact h01_int
      · exact Finset.mem_singleton.mp he ▸ h23_int
    refine ⟨hsub0, fun v hv hdv _ => ?_, fun a b c' d hs ha hb hc' hd' => ?_⟩
    · rw [hcomp_verts] at hv; change caseBGraph6.degree v = 3 at hdv
      have hv02 : v = 0 ∨ v = 2 := by revert v hv hdv; decide
      rcases hv02 with rfl | rfl
      · exact ⟨s(0, 1), by simp, by simp⟩
      · exact ⟨s(2, 3), by simp, by simp⟩
    · rw [hcomp_verts] at ha hb hc' hd'
      rcases (hsq_only a b c' d hs ha hb hc' hd').1 with h | h | h | h
      · exact Or.inl (h ▸ Finset.mem_insert_self _ _)
      · exact Or.inr (Or.inl (h ▸ Finset.mem_insert_self _ _))
      · exact Or.inr (Or.inr (Or.inl (h ▸ Finset.mem_insert_self _ _)))
      · exact Or.inr (Or.inr (Or.inr (h ▸ Finset.mem_insert_self _ _)))
  have hge1 : ∀ S F, IsLocalCompCover inst comp S F → 1 ≤ coverCost inst F := by
    intro S F hF; rw [hcost_card]; by_contra h0'; have hFe : F = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    subst hFe; have := hF.2.2 0 1 2 3 hsq h0 h1 h2 h3; simp at this
  have hge2 : ∀ F, IsLocalCompCover inst comp ∅ F → 2 ≤ coverCost inst F := by
    intro F hF; rw [hcost_card]
    obtain ⟨e₁, he₁, h0e⟩ := hF.2.1 0 h0 (by decide) (by simp)
    obtain ⟨e₂, he₂, h2e⟩ := hF.2.1 2 h2 (by decide) (by simp)
    have hne : e₁ ≠ e₂ := by
      intro hEq; subst hEq
      have hadj := inst.links_subset_edges e₁ (Finset.mem_filter.mp (hF.1 he₁)).1
      induction e₁ using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp h0e with rfl | rfl <;>
          rcases Sym2.mem_iff.mp h2e with h | h
        · exact absurd (congrArg Fin.val h) (by decide)
        · subst h; change caseBGraph6.Adj 0 2 at hadj; exact absurd hadj (by decide)
        · subst h; change caseBGraph6.Adj 2 0 at hadj; exact absurd hadj (by decide)
        · exact absurd (congrArg Fin.val h) (by decide)
    have hsub : ({e₁, e₂} : Finset _) ⊆ F := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact he₁
      · exact Finset.mem_singleton.mp hx ▸ he₂
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  have hcost_val : ∀ S F₀ k, IsLocalCompCover inst comp S F₀ → coverCost inst F₀ = k →
      (∀ F, IsLocalCompCover inst comp S F → k ≤ coverCost inst F) →
      optLocalCost inst comp S = some (k : ℤ) := by
    intro S F₀ k hF₀ hk hlb
    simp only [optLocalCost_eq]
    cases hopt : optLocalCover inst comp S with
    | none => exact absurd ⟨F₀, hF₀⟩ ((optLocalCover_none_iff inst hval S).mp hopt)
    | some F =>
      obtain ⟨hFs, hFmin⟩ := optLocalCover_some_spec inst hval S hopt
      have hle1 : coverCost inst F ≤ k := hk ▸ hFmin F₀ hF₀
      have hle2 : k ≤ coverCost inst F := hlb F hFs
      simp [show coverCost inst F = k by omega]
  have hv12 := hcost_val {0, 2} {s(0, 1)} 1 hloc_12 (by simp [hcost_card]) (hge1 _)
  have hv1 := hcost_val {0} {s(2, 3)} 1 hloc_23 (by simp [hcost_card]) (hge1 _)
  have hv2 := hcost_val {2} {s(0, 1)} 1 hloc_01 (by simp [hcost_card]) (hge1 _)
  have hv0 := hcost_val ∅ {s(0, 1), s(2, 3)} 2 hloc_0 (by rw [hcost_card]; decide) hge2
  simp only [isCaseBComp_eq]
  rw [hac_list]; dsimp only; rw [hv12, hv1, hv2, hv0]
  decide

/-- **Non-Degenerate `(n - 4)`-Node-Connectivity Augmentation Witness (`n = 6`)**:
Constructs a concrete `6`-vertex `NodeConnAug4Table` instance whose complement `baseᶜ` has BOTH
two `K_{1,3}` obstructions (`deg 0 = 3`, `deg 2 = 3`) AND a `4`-cycle obstruction `0 - 1 - 2 - 3`,
certifying joint non-vacuity of `nodeConnAug4Problem` and `theorem_3_2_approx`. -/
theorem witness_nodeConnAug4_nontrivial :
    ∃ a : NodeConnAug4Table,
      a.base.length = 6 ∧
      (tableSimpleGraph a.base)ᶜ.degree ⟨0, by have := a.hd; omega⟩ = 3 ∧
      IsSquare (tableSimpleGraph a.base)ᶜ
        ⟨0, by have := a.hd; omega⟩ ⟨1, by have := a.hd; omega⟩
        ⟨2, by have := a.hd; omega⟩ ⟨3, by have := a.hd; omega⟩ ∧
      ∀ E, nodeConnAug4Problem.IsApproximate 2 a E →
        nodeConnAug4Problem.Feasible a E ∧
        2 ≤ nodeConnAug4Problem.value (a, E) ∧
        nodeConnAug4Problem.value (a, E) ≤ 3 := by
  let baseT : List (List Bool) :=
    [[false, false, true, false, false, true],
     [false, false, false, true, true, true],
     [true, false, false, false, true, false],
     [false, true, false, false, true, true],
     [false, true, true, true, false, true],
     [true, true, false, true, true, false]]
  let linksT : List (List Bool) :=
    [[false, true, false, true, true, false],
     [true, false, true, false, false, false],
     [false, true, false, true, false, true],
     [true, false, true, false, false, false],
     [true, false, false, false, false, false],
     [false, false, true, false, false, false]]
  let costT : List (List ℕ) := List.replicate 6 (List.replicate 6 1)
  have hG_eq : (tableSimpleGraph baseT)ᶜ = caseBGraph6 := by
    ext u v; change (u ≠ v ∧ ¬ (tableSimpleGraph baseT).Adj u v) ↔ caseBGraph6.Adj u v
    revert u v; decide
  have hno5 : ∀ A B : Finset (Fin 6), ¬ IsObstruction (tableSimpleGraph baseT)ᶜ 5 A B := by
    rw [hG_eq]; exact (no_obstruction_five_iff caseBGraph6).mpr ⟨by decide, by decide⟩
  have hconn : (tableSimpleGraph baseT).IsVertexConnected (baseT.length - 4) :=
    (isVertexConnected_sub_iff_no_obstruction (by omega) (by decide) (tableSimpleGraph baseT)).mpr
      hno5
  have hfeas2 : checkFeasibleNodeConnAug4 baseT linksT [(0, 1), (2, 3)] = true := by decide
  let a : NodeConnAug4Table :=
    { base := baseT, links := linksT, cost := costT, hd := by decide, hconn := hconn,
      hfeas := ⟨[(0, 1), (2, 3)], hfeas2⟩ }
  refine ⟨a, rfl, ?_, ?_, fun E hE => ?_⟩
  · change (tableSimpleGraph baseT)ᶜ.degree 0 = 3
    rw [degree_eq_of_eq hG_eq 0]; decide
  · change IsSquare (tableSimpleGraph baseT)ᶜ 0 1 2 3
    rw [hG_eq]; simp only [isSquare_iff]; decide
  · refine ⟨hE.1, ?_, ?_⟩
    · -- Any feasible augmentation must cover both non-adjacent degree-3 vertices `0` and `2`
      -- (cost ≥ 2).
      have hchkE := (nodeConnAug4Problem_feasible a E).mp hE.1
      obtain ⟨hdom, hnd, haug⟩ :=
        (checkFeasibleNodeConnAug4_iff baseT linksT costT a.hd a.hconn E).mp hchkE
      have hcost_eq :=
        (checkFeasibleNodeConnAug4_props baseT linksT costT a.hd a.hconn E hchkE).2.2
      have h24 : 2 ≤ 4 := by decide
      have hobs := (isFeasibleAug_iff_isFeasibleObstructionCover h24
        (tableNodeConnAugInst baseT linksT costT a.hd a.hconn) _).mp haug
      obtain ⟨hsub, hdeg3, _⟩ := (isFeasibleObstructionCover_four_iff
        (toObstructionCover h24
          (tableNodeConnAugInst baseT linksT costT a.hd a.hconn)) _).mp hobs
      obtain ⟨e₁, he₁, h0e⟩ := hdeg3 (0 : Fin 6) (by
        have hEq := @degree_eq_of_eq 6 (toObstructionCover h24
          (tableNodeConnAugInst baseT linksT costT a.hd a.hconn)).graph caseBGraph6
          (instDecToObstructionCoverAdj h24 _) instDecCaseBGraph6 hG_eq 0
        exact hEq.trans (by decide))
      obtain ⟨e₂, he₂, h2e⟩ := hdeg3 (2 : Fin 6) (by
        have hEq := @degree_eq_of_eq 6 (toObstructionCover h24
          (tableNodeConnAugInst baseT linksT costT a.hd a.hconn)).graph caseBGraph6
          (instDecToObstructionCoverAdj h24 _) instDecCaseBGraph6 hG_eq 2
        exact hEq.trans (by decide))
      have hne : e₁ ≠ e₂ := by
        intro hEq; subst hEq
        have hadj := (toObstructionCover h24
          (tableNodeConnAugInst baseT linksT costT a.hd a.hconn)).links_subset_edges e₁ (hsub he₁)
        change e₁ ∈ (tableSimpleGraph baseT)ᶜ.edgeSet at hadj
        rw [hG_eq] at hadj
        induction e₁ using Sym2.ind with
        | _ x y =>
          rcases Sym2.mem_iff.mp h0e with rfl | rfl <;>
            rcases Sym2.mem_iff.mp h2e with h | h
          · exact absurd (congrArg Fin.val h) (by decide)
          · subst h; change caseBGraph6.Adj 0 2 at hadj; exact absurd hadj (by decide)
          · subst h; change caseBGraph6.Adj 2 0 at hadj; exact absurd hadj (by decide)
          · exact absurd (congrArg Fin.val h) (by decide)
      have hcard2 : 2 ≤ (edgeListToSym2Finset baseT.length E).card := by
        let e₁' : Sym2 (Fin baseT.length) := e₁
        let e₂' : Sym2 (Fin baseT.length) := e₂
        have hne' : e₁' ≠ e₂' := hne
        have hpair : ({e₁', e₂'} : Finset (Sym2 (Fin baseT.length))) ⊆
            edgeListToSym2Finset baseT.length E := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact he₁
          · exact Finset.mem_singleton.mp hx ▸ he₂
        have hc := Finset.card_le_card hpair
        rwa [Finset.card_pair hne'] at hc
      have hcost_ge : 2 ≤ augCost (tableNodeConnAugInst baseT linksT costT a.hd a.hconn)
          (edgeListToSym2Finset baseT.length E) := by
        have hone : ∀ e ∈ edgeListToSym2Finset baseT.length E,
            1 ≤ (tableNodeConnAugInst baseT linksT costT a.hd a.hconn).cost e := by
          intro e _; refine Sym2.ind (fun u v => ?_) e
          change 1 ≤ symNatCostAt costT u.1 v.1
          revert u v; decide
        have hsum := Finset.sum_le_sum hone
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
        exact hcard2.trans hsum
      rw [nodeConnAug4Problem_value]
      change 2 ≤ coverListCostTable costT E
      omega
    · have hapx := hE.2 [(0, 1), (2, 3)] ((nodeConnAug4Problem_feasible a _).mpr hfeas2)
      rw [nodeConnAug4Problem_goal] at hapx
      have hv2 : nodeConnAug4Problem.value (a, [(0, 1), (2, 3)]) = 2 := by
        rw [nodeConnAug4Problem_value]
        change coverListCostTable costT [(0, 1), (2, 3)] = 2
        decide
      rw [hv2] at hapx; omega

/-- **Non-Degenerate `4`-Regular Factorization Witness (`K_5`, `n = 5`)**: `K_5` is `4`-regular and
admits a decomposition into two edge-disjoint `2`-regular spanning subgraphs via
`corollary_4regularFactorization`. -/
theorem witness_4regular_K5 :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj),
      (∀ v : Fin 5, G.degree v = 4) ∧
      ∃ H₁ H₂ : SimpleGraph (Fin 5),
        H₁ ⊔ H₂ = G ∧ Disjoint H₁ H₂ ∧
        (∀ (_ : DecidableRel H₁.Adj) (v : Fin 5), H₁.degree v = 2) ∧
        (∀ (_ : DecidableRel H₂.Adj) (v : Fin 5), H₂.degree v = 2) := by
  have hreg : (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 := fun v => by revert v; decide
  exact ⟨⊤, inferInstance, hreg, corollary_4regularFactorization ⊤ hreg⟩

/-- **Non-Degenerate Minimum `N`-Edge Cover Witness (`n = 6`, Mixed `ℤ` Costs)**: On the `6`-cycle
with one negative-cost edge (`-3`) and five positive-cost edges (`+2`) and `N = {0, 3}`,
`lemma_SEdgeCover_polyTime` produces an optimal `N`-edge cover of cost `-1`. -/
theorem witness_negCost_NEdgeCover :
    ∃ (adj : List (List Bool)) (req : List Bool) (cost : List (List ℤ)) (E : List (ℕ × ℕ)),
      adj.length = 6 ∧
      solveNEdgeCoverTable adj req cost = some E ∧
      let inst := tableNEdgeCoverInst adj req cost
      let F := edgeListToSym2Finset adj.length E
      IsNEdgeCover inst F ∧
      nEdgeCoverCost inst F = -1 ∧
      ∀ F', IsNEdgeCover inst F' → nEdgeCoverCost inst F ≤ nEdgeCoverCost inst F' := by
  let adj : List (List Bool) :=
    [[false, true, false, false, false, true],
     [true, false, true, false, false, false],
     [false, true, false, true, false, false],
     [false, false, true, false, true, false],
     [false, false, false, true, false, true],
     [true, false, false, false, true, false]]
  let req : List Bool := [true, false, false, true, false, false]
  let cost : List (List ℤ) :=
    [[0, -3, 0, 0, 0, 2],
     [-3, 0, 2, 0, 0, 0],
     [0, 2, 0, 2, 0, 0],
     [0, 0, 2, 0, 2, 0],
     [0, 0, 0, 2, 0, 2],
     [2, 0, 0, 0, 2, 0]]
  set inst := tableNEdgeCoverInst adj req cost
  have hspec := lemma_SEdgeCover_polyTime.2 adj req cost
  have hfeas2 : IsNEdgeCover inst {s((0 : Fin 6), (1 : Fin 6)), s((2 : Fin 6), (3 : Fin 6))} := by
    rw [isNEdgeCover_iff]
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | he
      · exact (by decide : inst.graph.Adj 0 1)
      · rw [Finset.mem_singleton.mp he]; exact (by decide : inst.graph.Adj 2 3)
    · have hv03 : v = (0 : Fin 6) ∨ v = (3 : Fin 6) := by
        fin_cases v <;> simp [inst, req, adj] at hv ⊢
      rcases hv03 with rfl | rfl
      · exact ⟨s(0, 1), by simp, by simp⟩
      · exact ⟨s(2, 3), by simp, by simp⟩
  cases hsol : solveNEdgeCoverTable adj req cost with
  | none => exact absurd ⟨_, hfeas2⟩ (hspec.1.mp hsol)
  | some E =>
    obtain ⟨hF, hopt⟩ := hspec.2 E hsol
    have hcost_le : nEdgeCoverCost inst (edgeListToSym2Finset adj.length E) ≤ -1 := by
      have h2 : nEdgeCoverCost inst (edgeListToSym2Finset adj.length E) ≤
          nEdgeCoverCost inst {s((0 : Fin 6), (1 : Fin 6)), s((2 : Fin 6), (3 : Fin 6))} :=
        hopt _ hfeas2
      have hc2 : nEdgeCoverCost inst {s((0 : Fin 6), (1 : Fin 6)), s((2 : Fin 6), (3 : Fin 6))} =
          -1 := by decide
      omega
    have hcost_ge : -1 ≤ nEdgeCoverCost inst (edgeListToSym2Finset adj.length E) := by
      set F : Finset (Sym2 (Fin inst.n)) := edgeListToSym2Finset adj.length E
      obtain ⟨hF_edges, hF_cov⟩ := (isNEdgeCover_iff inst F).mp hF
      obtain ⟨e₃, he₃, h3e⟩ := hF_cov 3 (by decide)
      have he₃_cost : inst.cost e₃ = 2 := by
        have hadj := hF_edges e₃ he₃
        revert hadj h3e; refine Sym2.ind (fun x y hadj h3' => ?_) e₃
        revert x y hadj h3'; decide
      have hneg_uniq : ∀ e ∈ F.erase e₃, inst.cost e < 0 → e = s((0 : Fin inst.n), 1) := by
        intro e he hlt; have hadj := hF_edges e (Finset.mem_of_mem_erase he)
        revert hadj hlt; refine Sym2.ind (fun x y hadj hlt => ?_) e
        revert x y hadj hlt; decide
      have hsum_erase : -3 ≤ ∑ e ∈ F.erase e₃, inst.cost e := by
        by_cases h01 : s((0 : Fin inst.n), (1 : Fin inst.n)) ∈ F.erase e₃
        · rw [← Finset.add_sum_erase _ _ h01]
          have h01c : inst.cost s((0 : Fin inst.n), (1 : Fin inst.n)) = -3 := by decide
          have hnonneg : 0 ≤ ∑ e ∈ (F.erase e₃).erase s((0 : Fin inst.n), 1), inst.cost e :=
            Finset.sum_nonneg fun e he => by
              by_contra hlt; push Not at hlt
              have hEq := hneg_uniq e (Finset.mem_of_mem_erase he) hlt
              exact (Finset.mem_erase.mp he).1 hEq
          omega
        · have hnonneg : 0 ≤ ∑ e ∈ F.erase e₃, inst.cost e :=
            Finset.sum_nonneg fun e he => by
              by_contra hlt; push Not at hlt
              exact h01 (hneg_uniq e he hlt ▸ he)
          omega
      change -1 ≤ ∑ e ∈ F, inst.cost e
      rw [← Finset.add_sum_erase _ _ he₃, he₃_cost]
      omega
    have hcost_eq : nEdgeCoverCost (tableNEdgeCoverInst adj req cost)
        (edgeListToSym2Finset adj.length E) = -1 := by
      change nEdgeCoverCost inst (edgeListToSym2Finset adj.length E) = -1
      omega
    exact ⟨adj, req, cost, E, rfl, hsol, hF, hcost_eq, hopt⟩

end Papers.arxiv_2311_17010
