module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Coward, Emiliano Morini, Bryan Tan,
   Theo Drane, George Constantinides, "Datapath Verification via Word-Level E-Graph Rewriting",
   arXiv:2308.00431, https://arxiv.org/abs/2308.00431. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Order.FiniteFixedPoint
public import CslibFrontier.Foundations.Relation.FiniteClosure
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2308_00431.Defs
public import Papers.arxiv_2308_00431.Waterfall
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E-Graph Reachability, Shared-Class Partition, and ILP Extraction (`arXiv:2308.00431`)

This module formalizes Section 3.3 (`main.tex:374-451`, Equations (1)–(6)) of
*Datapath Verification via Word-Level E-Graph Rewriting* (`arXiv:2308.00431`).

## Main definitions

- `Papers.arxiv_2308_00431.EGraph.reachStep`,
  `Papers.arxiv_2308_00431.EGraph.reachableClasses`: finite fixed-point reachability
  construction `C_r ⊆ C` (`main.tex:377`), reusing
  `CslibFrontier.Foundations.Order.FiniteFixedPoint` and
  `CslibFrontier.Foundations.Relation.FiniteClosure`.
- `Papers.arxiv_2308_00431.EGraph.sharedClasses`,
  `Papers.arxiv_2308_00431.EGraph.specOnlyClasses`,
  `Papers.arxiv_2308_00431.EGraph.implOnlyClasses`: the three-way coloring partition
  `C_shared`, `C'_spec`, `C'_impl` (`main.tex:379, 489`).
- `Papers.arxiv_2308_00431.EGraph.nodeObj`, `Papers.arxiv_2308_00431.EGraph.ilpObjective`:
  the node objective `obj(n)` and ILP objective `∑ obj(n) · x_n` (Equations (1)–(2),
  `main.tex:427-436`).
- `Papers.arxiv_2308_00431.EGraph.IsValidExtraction`,
  `Papers.arxiv_2308_00431.EGraph.IsMinimalExtraction`,
  `Papers.arxiv_2308_00431.EGraph.extractTerm`: ILP feasibility constraints (Equations (3)–(6)),
  topological acyclicity, and recursive term extraction (`main.tex:437-443`).

## Main results

- `Papers.arxiv_2308_00431.EGraph.reachStep_terminates`,
  `Papers.arxiv_2308_00431.EGraph.mem_lfp_reachStep_iff`: guaranteed termination in at most
  `|C|` iterations and exact characterization of `C_r` as reflexive-transitive reachability
  (`main.tex:377`).
- `Papers.arxiv_2308_00431.EGraph.sharedClasses_eq_univ_of_same_root`: when `root(S) = root(I)`
  and all e-classes are reachable from the merged root, `C_shared = C` (`main.tex:489`).
- `Papers.arxiv_2308_00431.EGraph.ilpObjective_le_iff_lex`,
  `Papers.arxiv_2308_00431.EGraph.ilpObjective_maximizer_lex_optimal`: exact lexicographic
  optimality of `obj(n)` with `K = |C|` — maximizing Equation (2) strictly prioritizes maximum
  shared-node count, breaking ties by minimum unshared-node / total-node count (`main.tex:434`).
- `Papers.arxiv_2308_00431.EGraph.extractTerm_represents`,
  `Papers.arxiv_2308_00431.EGraph.extractTerm_eval_eq`,
  `Papers.arxiv_2308_00431.EGraph.extractTerm_spec_eq_impl_of_same_root`,
  `Papers.arxiv_2308_00431.EGraph.selected_reaches_root_of_parents`: sound acyclic extraction
  of `S* ≅ S`, `I* ≅ I`, syntactic identity `S* = I*` on merged roots, and zero unused signals
  (`main.tex:375, 443, 491`).
- `Papers.arxiv_2308_00431.literal_empty_init_omits_root`,
  `Papers.arxiv_2308_00431.literal_parent_constraint_infeasible_on_root_self_loop`: formalization
  note witnesses clarifying boundary conditions in `main.tex:377` and Equation (6)
  (`main.tex:440`).
-/

public section

namespace Papers.arxiv_2308_00431

namespace EGraph

section ReachabilityAndPartition

variable {Op C N : Type*}

/-- One step of the monotone fixed-point operator computing the set `C_r ⊆ C` of e-classes
reachable from root e-class `r` (`main.tex:377`, initialized to include `r` itself so that
`C_shared = C` holds when roots merge, `main.tex:489`). -/
def reachStep (G : EGraph Op C N) (r : C) : Set C →o Set C where
  toFun S := {r} ∪ S ∪ {c' | ∃ c ∈ S, G.childRel c c'}
  monotone' _ _ hST c hc := by
    rcases hc with (rfl | hS) | ⟨c₀, hc₀, hrel⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (hST hS))
    · exact Or.inr ⟨c₀, hST hc₀, hrel⟩

/-- **Guaranteed Termination of Reachable E-Class Construction** (`main.tex:377`):
on any finite e-graph, iterating `reachStep G r` from `∅` stabilizes to its least fixed point
in at most `Fintype.card C` steps, using `CslibFrontier.Foundations.Order.FiniteFixedPoint`. -/
theorem reachStep_terminates [Fintype C] (G : EGraph Op C N) (r : C)
    {n : ℕ} (hn : Fintype.card C ≤ n) :
    ((G.reachStep r)^[n]) ⊥ = (G.reachStep r).lfp :=
  OrderHom.iterate_bot_eq_lfp_of_card_le (G.reachStep r) hn

/-- Exact characterization of the least fixed point `(G.reachStep r).lfp` as the
reflexive-transitive reachability set `{c | Relation.ReflTransGen G.childRel r c}`. -/
theorem mem_lfp_reachStep_iff (G : EGraph Op C N) (r c : C) :
    c ∈ (G.reachStep r).lfp ↔ Relation.ReflTransGen G.childRel r c := by
  constructor
  · intro hc
    have hle : (G.reachStep r).lfp ≤ {x | Relation.ReflTransGen G.childRel r x} := by
      refine OrderHom.lfp_le (G.reachStep r) ?_
      intro x hx
      rcases hx with (rfl | hS) | ⟨y, hy, hrel⟩
      · exact Relation.ReflTransGen.refl
      · exact hS
      · exact Relation.ReflTransGen.tail hy hrel
    exact hle hc
  · intro hrt
    have hfix : G.reachStep r (G.reachStep r).lfp = (G.reachStep r).lfp :=
      OrderHom.map_lfp (G.reachStep r)
    induction hrt with
    | refl =>
        rw [← hfix]
        exact Or.inl (Or.inl rfl)
    | tail _ hstep ih =>
        rw [← hfix]
        exact Or.inr ⟨_, ih, hstep⟩

/-- Computable decidability of `G.childRel` on finite e-graphs. -/
local instance instDecidableChildRel [Fintype N] [DecidableEq C] (G : EGraph Op C N) :
    DecidableRel G.childRel := fun c₁ c₂ ↦
  decidable_of_iff' (∃ n : N, G.eclass n = c₁ ∧ c₂ ∈ G.children n) (G.childRel_iff c₁ c₂)

/-- Finite set `C_r ⊆ C` of all e-classes reachable from root e-class `r`, constructed directly
from `CslibFrontier.Foundations.Relation.FiniteClosure.reflTransGenFinset` (`main.tex:377`). -/
def reachableClasses [Fintype C] [Fintype N] [DecidableEq C] (G : EGraph Op C N) (r : C) :
    Finset C :=
  Finset.univ.filter fun c ↦ (r, c) ∈ Relation.reflTransGenFinset G.childRel

/-- Membership characterization of `G.reachableClasses r`. -/
theorem mem_reachableClasses_iff [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (r c : C) :
    c ∈ G.reachableClasses r ↔ Relation.ReflTransGen G.childRel r c := by
  simp only [reachableClasses, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Relation.mem_reflTransGenFinset G.childRel

/-- The root e-class `r` belongs to `G.reachableClasses r`. -/
theorem self_mem_reachableClasses [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (r : C) :
    r ∈ G.reachableClasses r :=
  (G.mem_reachableClasses_iff r r).mpr Relation.ReflTransGen.refl

/-- Shared e-class set `C_shared = C_spec ∩ C_impl` (`main.tex:379`). -/
def sharedClasses [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (rootS rootI : C) : Finset C :=
  G.reachableClasses rootS ∩ G.reachableClasses rootI

/-- Membership characterization of `C_shared = C_spec ∩ C_impl`. -/
theorem mem_sharedClasses_iff [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (rootS rootI c : C) :
    c ∈ G.sharedClasses rootS rootI ↔
      Relation.ReflTransGen G.childRel rootS c ∧ Relation.ReflTransGen G.childRel rootI c := by
  simp only [sharedClasses, Finset.mem_inter, G.mem_reachableClasses_iff]

/-- Specification-only e-class set `C'_spec = C_spec \ C_shared` (colored blue in Figs. 4 & 7,
`main.tex:379`). -/
def specOnlyClasses [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (rootS rootI : C) : Finset C :=
  G.reachableClasses rootS \ G.sharedClasses rootS rootI

/-- Implementation-only e-class set `C'_impl = C_impl \ C_shared` (colored red in Figs. 4 & 7,
`main.tex:379`). -/
def implOnlyClasses [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (rootS rootI : C) : Finset C :=
  G.reachableClasses rootI \ G.sharedClasses rootS rootI

/-- The three coloring sets `C'_spec`, `C'_impl`, and `C_shared` are pairwise disjoint and cover
`C_spec ∪ C_impl` (`main.tex:379`). -/
theorem coloring_partition [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (rootS rootI : C) :
    Disjoint (G.specOnlyClasses rootS rootI) (G.implOnlyClasses rootS rootI) ∧
    Disjoint (G.specOnlyClasses rootS rootI) (G.sharedClasses rootS rootI) ∧
    Disjoint (G.implOnlyClasses rootS rootI) (G.sharedClasses rootS rootI) ∧
    G.specOnlyClasses rootS rootI ∪ G.implOnlyClasses rootS rootI ∪
      G.sharedClasses rootS rootI =
      G.reachableClasses rootS ∪ G.reachableClasses rootI := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro c hcS hcI
    simp only [specOnlyClasses, implOnlyClasses, sharedClasses, Finset.mem_sdiff,
      Finset.mem_inter] at hcS hcI
    exact hcS.2 ⟨hcS.1, hcI.1⟩
  · exact Finset.sdiff_disjoint
  · exact Finset.sdiff_disjoint
  · ext c
    simp only [specOnlyClasses, implOnlyClasses, sharedClasses, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_inter]
    tauto

/-- **Merged-Root Complete Sharing (`main.tex:489`)**: when `root(S) = root(I)` and every
e-class in `C` is reachable from the merged root, all e-classes are shared (`C_shared = C`)
and both `C'_spec` and `C'_impl` are empty. -/
theorem sharedClasses_eq_univ_of_same_root [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) {r : C} (hall : ∀ c : C, Relation.ReflTransGen G.childRel r c) :
    G.sharedClasses r r = Finset.univ ∧
    G.specOnlyClasses r r = ∅ ∧
    G.implOnlyClasses r r = ∅ := by
  have hreach : G.reachableClasses r = Finset.univ := by
    ext c
    simp only [G.mem_reachableClasses_iff, Finset.mem_univ, iff_true]
    exact hall c
  simp [sharedClasses, specOnlyClasses, implOnlyClasses, hreach]

/-- Strict-descendant variant of `reachStep` starting from `∅` without adding `r` itself,
matching the literal wording of `main.tex:377`. -/
def strictDescStep (G : EGraph Op C N) (r : C) : Set C →o Set C where
  toFun S := {c' | G.childRel r c'} ∪ S ∪ {c' | ∃ c ∈ S, G.childRel c c'}
  monotone' _ _ hST c hc := by
    rcases hc with (h1 | hS) | ⟨c₀, hc₀, hrel⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (hST hS))
    · exact Or.inr ⟨c₀, hST hc₀, hrel⟩

end ReachabilityAndPartition

section ILPObjectiveAndOptimality

variable {Op C N : Type*}

/-- Equation (1) (`main.tex:427-433`): node score `obj(n) = K` if `class(n) ∈ C_shared` and `-1`
otherwise, where `K = |C|` is the total number of e-classes in the e-graph. -/
@[expose] def nodeObj [Fintype C] [DecidableEq C]
    (G : EGraph Op C N) (cShared : Finset C) (n : N) : ℤ :=
  if G.eclass n ∈ cShared then (Fintype.card C : ℤ) else -1

/-- Equation (2) (`main.tex:436`, `eqn: max_obj`): ILP objective function
`∑_{n ∈ N} obj(n) · x_n` for a binary node selection `x : N → Bool`. -/
@[expose] def ilpObjective [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (cShared : Finset C) (x : N → Bool) : ℤ :=
  ∑ n : N, G.nodeObj cShared n * (if x n then 1 else 0)

/-- Number of selected nodes whose e-class lies in `C_shared`. -/
def sharedSelectedCount [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (cShared : Finset C) (x : N → Bool) : ℕ :=
  (Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∈ cShared).card

/-- Number of selected nodes whose e-class lies outside `C_shared`. -/
def unsharedSelectedCount [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (cShared : Finset C) (x : N → Bool) : ℕ :=
  (Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∉ cShared).card

/-- Total number of selected nodes `∑_{n ∈ N} x_n`. -/
def totalSelectedCount [Fintype N] (x : N → Bool) : ℕ :=
  (Finset.univ.filter fun n : N ↦ x n = true).card

/-- Total selected node count splits into shared plus unshared selected nodes. -/
theorem totalSelectedCount_eq_add [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (cShared : Finset C) (x : N → Bool) :
    totalSelectedCount x =
      G.sharedSelectedCount cShared x + G.unsharedSelectedCount cShared x := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∈ cShared)
      (Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∉ cShared) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.2 h1.2
  have hunion :
      (Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∈ cShared) ∪
      (Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∉ cShared) =
      Finset.univ.filter fun n : N ↦ x n = true := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [sharedSelectedCount, unsharedSelectedCount, totalSelectedCount,
    ← Finset.card_union_of_disjoint hdisj, hunion]

/-- Closed-form decomposition of the ILP objective (`main.tex:434-436`):
`∑_{n ∈ N} obj(n) · x_n = |C| · sharedSelectedCount - unsharedSelectedCount`. -/
theorem ilpObjective_eq_card_mul_shared_sub_unshared [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (cShared : Finset C) (x : N → Bool) :
    G.ilpObjective cShared x =
      (Fintype.card C : ℤ) * (G.sharedSelectedCount cShared x : ℤ) -
        (G.unsharedSelectedCount cShared x : ℤ) := by
  classical
  let sSet := Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∈ cShared
  let uSet := Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∉ cShared
  have hsum : G.ilpObjective cShared x =
      (∑ n : N, if n ∈ sSet then (Fintype.card C : ℤ) else 0) -
      (∑ n : N, if n ∈ uSet then (1 : ℤ) else 0) := by
    rw [ilpObjective, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hx : x n = true <;> by_cases hc : G.eclass n ∈ cShared <;>
      simp [sSet, uSet, nodeObj, hx, hc]
  rw [hsum]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
    sharedSelectedCount, unsharedSelectedCount, sSet, uSet]
  ring

/-- Equation (5) (`main.tex:439`, `eqn: one_node_at_most`): at most one node is selected in each
e-class `c ∈ C`. -/
def SatisfiesAtMostOne [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (x : N → Bool) : Prop :=
  ∀ c : C, ((G.classNodes c).filter fun n ↦ x n = true).card ≤ 1

/-- Characterization of `SatisfiesAtMostOne`. -/
theorem satisfiesAtMostOne_iff [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (x : N → Bool) :
    G.SatisfiesAtMostOne x ↔
      ∀ c : C, ((G.classNodes c).filter fun n ↦ x n = true).card ≤ 1 :=
  Iff.rfl

private theorem card_selected_in_subset_le [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) {x : N → Bool} (hAtMost : G.SatisfiesAtMostOne x)
    (S : Finset C) :
    (Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∈ S).card ≤ S.card := by
  classical
  have hsub : (Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∈ S) ⊆
      S.biUnion (fun c ↦ (G.classNodes c).filter fun n ↦ x n = true) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    simp only [Finset.mem_biUnion, Finset.mem_filter, mem_classNodes]
    exact ⟨G.eclass n, hn.2, rfl, hn.1⟩
  calc
    (Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∈ S).card
        ≤ (S.biUnion fun c ↦ (G.classNodes c).filter fun n ↦ x n = true).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ c ∈ S, ((G.classNodes c).filter fun n ↦ x n = true).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ S, 1 := Finset.sum_le_sum fun c _ ↦ hAtMost c
    _ = S.card := by simp

/-- Under Equation (5), at most `|C_shared|` shared nodes can be selected. -/
theorem sharedSelectedCount_le_card_shared [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (cShared : Finset C) {x : N → Bool}
    (hAtMost : G.SatisfiesAtMostOne x) :
    G.sharedSelectedCount cShared x ≤ cShared.card :=
  G.card_selected_in_subset_le hAtMost cShared

/-- Under Equation (5), at most `|C \ C_shared|` unshared nodes can be selected. -/
theorem unsharedSelectedCount_le_card_compl [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (cShared : Finset C) {x : N → Bool}
    (hAtMost : G.SatisfiesAtMostOne x) :
    G.unsharedSelectedCount cShared x ≤ (Finset.univ \ cShared).card := by
  have heq : (Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∉ cShared) =
      (Finset.univ.filter fun n : N ↦ x n = true ∧ G.eclass n ∈ Finset.univ \ cShared) := by
    ext n
    simp
  rw [unsharedSelectedCount, heq]
  exact G.card_selected_in_subset_le hAtMost (Finset.univ \ cShared)

/-- **Exact Lexicographic Equivalence of the ILP Objective (`main.tex:427-436`)**:
for any two binary selections `x₁, x₂` satisfying Equation (5) (at most one node per e-class),
`ilpObjective x₁ ≤ ilpObjective x₂` holds **if and only if** either `x₂` selects strictly more
shared nodes than `x₁`, or they select the same number of shared nodes and `x₂` selects at most
as many unshared nodes as `x₁`. -/
theorem ilpObjective_le_iff_lex [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (cShared : Finset C) {x₁ x₂ : N → Bool}
    (h₁ : G.SatisfiesAtMostOne x₁) (h₂ : G.SatisfiesAtMostOne x₂) :
    G.ilpObjective cShared x₁ ≤ G.ilpObjective cShared x₂ ↔
      G.sharedSelectedCount cShared x₁ < G.sharedSelectedCount cShared x₂ ∨
        (G.sharedSelectedCount cShared x₁ = G.sharedSelectedCount cShared x₂ ∧
          G.unsharedSelectedCount cShared x₂ ≤ G.unsharedSelectedCount cShared x₁) := by
  rw [G.ilpObjective_eq_card_mul_shared_sub_unshared cShared x₁,
    G.ilpObjective_eq_card_mul_shared_sub_unshared cShared x₂]
  set K := Fintype.card C
  set s₁ := G.sharedSelectedCount cShared x₁
  set s₂ := G.sharedSelectedCount cShared x₂
  set u₁ := G.unsharedSelectedCount cShared x₁
  set u₂ := G.unsharedSelectedCount cShared x₂
  have hs₁ : s₁ ≤ cShared.card := G.sharedSelectedCount_le_card_shared cShared h₁
  have hs₂ : s₂ ≤ cShared.card := G.sharedSelectedCount_le_card_shared cShared h₂
  have hu₁ : u₁ ≤ (Finset.univ \ cShared).card :=
    G.unsharedSelectedCount_le_card_compl cShared h₁
  have hu₂ : u₂ ≤ (Finset.univ \ cShared).card :=
    G.unsharedSelectedCount_le_card_compl cShared h₂
  have hcompl : (Finset.univ \ cShared).card + cShared.card = K := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ cShared), Finset.card_univ]
  constructor
  · intro hle
    rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      rw [heq] at hle
      omega
    · exfalso
      have : 1 ≤ cShared.card := by omega
      have : u₁ < K := by omega
      have : (1 : ℤ) ≤ (s₁ : ℤ) - (s₂ : ℤ) := by omega
      have : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg K
      have : (K : ℤ) ≤ (K : ℤ) * (s₁ : ℤ) - (K : ℤ) * (s₂ : ℤ) := by nlinarith
      linarith
  · rintro (hlt | ⟨heq, hule⟩)
    · have : 1 ≤ cShared.card := by omega
      have : u₂ < K := by omega
      have : (1 : ℤ) ≤ (s₂ : ℤ) - (s₁ : ℤ) := by omega
      have : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg K
      have : (K : ℤ) ≤ (K : ℤ) * (s₂ : ℤ) - (K : ℤ) * (s₁ : ℤ) := by nlinarith
      linarith
    · rw [heq]
      omega

/-- **Lexicographic Optimality of ILP Maximizers (`main.tex:434`)**:
any maximizer `xStar` of the ILP objective (Equation (2)) over a feasible set `F` satisfying
Equation (5) simultaneously (1) maximizes the number of shared nodes across `F`, and (2) among
all solutions in `F` achieving that maximum sharing count, minimizes both unshared node count and
total extracted node count. -/
theorem ilpObjective_maximizer_lex_optimal [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (cShared : Finset C) {F : Set (N → Bool)}
    (hF : ∀ x ∈ F, G.SatisfiesAtMostOne x)
    {xStar : N → Bool} (hxStar : xStar ∈ F)
    (hmax : ∀ x ∈ F, G.ilpObjective cShared x ≤ G.ilpObjective cShared xStar) :
    (∀ x ∈ F, G.sharedSelectedCount cShared x ≤ G.sharedSelectedCount cShared xStar) ∧
    (∀ x ∈ F, G.sharedSelectedCount cShared x = G.sharedSelectedCount cShared xStar →
      G.unsharedSelectedCount cShared xStar ≤ G.unsharedSelectedCount cShared x ∧
      totalSelectedCount xStar ≤ totalSelectedCount x) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hlex := (G.ilpObjective_le_iff_lex cShared (hF x hx) (hF xStar hxStar)).mp (hmax x hx)
    rcases hlex with hlt | ⟨heq, _⟩
    · exact Nat.le_of_lt hlt
    · exact le_of_eq heq
  · intro x hx hseq
    have hlex := (G.ilpObjective_le_iff_lex cShared (hF x hx) (hF xStar hxStar)).mp (hmax x hx)
    rcases hlex with hlt | ⟨_, hule⟩
    · omega
    · refine ⟨hule, ?_⟩
      rw [G.totalSelectedCount_eq_add cShared xStar, G.totalSelectedCount_eq_add cShared x, hseq]
      omega

end ILPObjectiveAndOptimality

section ILPConstraintsAndExtraction

variable {Op C N : Type*}

/-- Equation (3) (`main.tex:437`, `eqn: choose_child`): for every edge `(n, c) ∈ E`, if node `n`
is selected (`x n = true`), at least one node in child e-class `c` must be selected. -/
def SatisfiesChooseChild [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (x : N → Bool) : Prop :=
  ∀ (n : N) (c : C), c ∈ G.children n → x n = true →
    1 ≤ ((G.classNodes c).filter fun m ↦ x m = true).card

/-- Characterization of `SatisfiesChooseChild`. -/
theorem satisfiesChooseChild_iff [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (x : N → Bool) :
    G.SatisfiesChooseChild x ↔
      ∀ (n : N) (c : C), c ∈ G.children n → x n = true →
        1 ≤ ((G.classNodes c).filter fun m ↦ x m = true).card :=
  Iff.rfl

/-- Equation (4) (`main.tex:438`, `eqn: all_outputs`): for every root e-class `c ∈ R`, exactly
one node in `N_c` is selected. -/
def SatisfiesAllOutputs [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (R : Finset C) (x : N → Bool) : Prop :=
  ∀ c ∈ R, ((G.classNodes c).filter fun n ↦ x n = true).card = 1

/-- Characterization of `SatisfiesAllOutputs`. -/
theorem satisfiesAllOutputs_iff [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (R : Finset C) (x : N → Bool) :
    G.SatisfiesAllOutputs R x ↔
      ∀ c ∈ R, ((G.classNodes c).filter fun n ↦ x n = true).card = 1 :=
  Iff.rfl

/-- Repaired Equation (6) (`main.tex:440`, `eqn: parents`) for non-root e-classes `c ∉ R`: if
`P_c ≠ ∅`, selecting a node in `c` requires selecting at least one parent node in `P_c`. -/
def SatisfiesParentsNonRoot [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (R : Finset C) (x : N → Bool) : Prop :=
  ∀ c : C, c ∉ R → (G.parentNodes c).Nonempty →
    ((G.classNodes c).filter fun n ↦ x n = true).card ≤
      ((G.parentNodes c).filter fun n ↦ x n = true).card

/-- Characterization of `SatisfiesParentsNonRoot`. -/
theorem satisfiesParentsNonRoot_iff [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (R : Finset C) (x : N → Bool) :
    G.SatisfiesParentsNonRoot R x ↔
      ∀ c : C, c ∉ R → (G.parentNodes c).Nonempty →
        ((G.classNodes c).filter fun n ↦ x n = true).card ≤
          ((G.parentNodes c).filter fun n ↦ x n = true).card :=
  Iff.rfl

/-- Literal Equation (6) (`main.tex:440`, `eqn: parents`) applied to every `c ∈ C` with
`P_c ≠ ∅` (including root e-classes `c ∈ R`). -/
def SatisfiesParentsLiteral [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (x : N → Bool) : Prop :=
  ∀ c : C, (G.parentNodes c).Nonempty →
    ((G.classNodes c).filter fun n ↦ x n = true).card ≤
      ((G.parentNodes c).filter fun n ↦ x n = true).card

/-- Topological sorting constraint (`main.tex:443`) breaking cycles in the extracted sub-graph:
every selected node `n` strictly dominates all of its child e-classes under `topo : C → ℕ`. -/
def HasTopoOrder (G : EGraph Op C N) (x : N → Bool) (topo : C → ℕ) : Prop :=
  ∀ (n : N) (c : C), x n = true → c ∈ G.children n → topo c < topo (G.eclass n)

/-- Characterization of `HasTopoOrder`. -/
theorem hasTopoOrder_iff (G : EGraph Op C N) (x : N → Bool) (topo : C → ℕ) :
    G.HasTopoOrder x topo ↔
      ∀ (n : N) (c : C), x n = true → c ∈ G.children n → topo c < topo (G.eclass n) :=
  Iff.rfl

/-- Core ILP extraction validity (Equations (3)–(5) plus topological acyclicity,
`main.tex:437-443`). -/
structure IsValidExtraction [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (R : Finset C) (x : N → Bool) (topo : C → ℕ) : Prop where
  /-- Equation (3): child closure (`eqn: choose_child`). -/
  chooseChild : G.SatisfiesChooseChild x
  /-- Equation (4): all root outputs implemented (`eqn: all_outputs`). -/
  allOutputs : G.SatisfiesAllOutputs R x
  /-- Equation (5): at most one node per e-class (`eqn: one_node_at_most`). -/
  atMostOne : G.SatisfiesAtMostOne x
  /-- Topological ordering ensuring acyclicity (`main.tex:443`). -/
  topoOrder : G.HasTopoOrder x topo

/-- Full ILP extraction validity including the non-root parent constraint preventing unused
signals (`main.tex:437-443`). -/
structure IsMinimalExtraction [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (R : Finset C) (x : N → Bool) (topo : C → ℕ) : Prop
    extends G.IsValidExtraction R x topo where
  /-- Equation (6) on non-root e-classes (`eqn: parents`). -/
  parentsNonRoot : G.SatisfiesParentsNonRoot R x

/-- Predicate stating that e-class `c` has a selected e-node under `x`. -/
def SelectedClass (G : EGraph Op C N) (x : N → Bool) (c : C) : Prop :=
  ∃ n : N, G.eclass n = c ∧ x n = true

/-- Every root e-class `c ∈ R` is selected under any valid extraction. -/
theorem selectedClass_of_mem_roots [Fintype N] [DecidableEq C]
    {G : EGraph Op C N} {R : Finset C} {x : N → Bool} {topo : C → ℕ}
    (hvalid : G.IsValidExtraction R x topo) {c : C} (hc : c ∈ R) :
    G.SelectedClass x c := by
  have hcard := hvalid.allOutputs c hc
  have hne : ((G.classNodes c).filter fun n ↦ x n = true).Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases hne with ⟨n, hn⟩
  simp only [Finset.mem_filter, mem_classNodes] at hn
  exact ⟨n, hn.1, hn.2⟩

/-- In a valid extraction, every selected e-class has a **unique** selected e-node. -/
theorem existsUnique_selectedNode [Fintype N] [DecidableEq C]
    {G : EGraph Op C N} {R : Finset C} {x : N → Bool} {topo : C → ℕ}
    (hvalid : G.IsValidExtraction R x topo) {c : C} (hc : G.SelectedClass x c) :
    ∃! n : N, G.eclass n = c ∧ x n = true := by
  rcases hc with ⟨n, hnc, hnx⟩
  refine ⟨n, ⟨hnc, hnx⟩, ?_⟩
  intro m ⟨hmc, hmx⟩
  have hle := hvalid.atMostOne c
  have hmemN : n ∈ (G.classNodes c).filter fun k ↦ x k = true := by
    simp [hnc, hnx]
  have hmemM : m ∈ (G.classNodes c).filter fun k ↦ x k = true := by
    simp [hmc, hmx]
  exact Finset.card_le_one.mp hle m hmemM n hmemN

private theorem selectedClass_child_of_valid [Fintype N] [DecidableEq C]
    {G : EGraph Op C N} {R : Finset C} {x : N → Bool} {topo : C → ℕ}
    (hvalid : G.IsValidExtraction R x topo) {n : N} {c' : C}
    (hnx : x n = true) (hch : c' ∈ G.children n) :
    G.SelectedClass x c' := by
  have hcard := hvalid.chooseChild n c' hch hnx
  have hne : ((G.classNodes c').filter fun m ↦ x m = true).Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases hne with ⟨m, hm⟩
  simp only [Finset.mem_filter, mem_classNodes] at hm
  exact ⟨m, hm.1, hm.2⟩

/-- Recursively extract the unique acyclic `Term Op` implemented by selected e-class `c` under
a valid ILP extraction `(x, topo)` (`main.tex:443, 447`), terminating by well-founded recursion
on the topological rank `topo c`. -/
noncomputable def extractTerm [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) {R : Finset C} {x : N → Bool} {topo : C → ℕ}
    (hvalid : G.IsValidExtraction R x topo) (c : C) (hc : G.SelectedClass x c) : Term Op :=
  let n := Classical.choose hc
  have hn : G.eclass n = c ∧ x n = true := Classical.choose_spec hc
  .node (G.op n) ((G.children n).attach.map fun ⟨c', hc'⟩ ↦
    have _hlt : topo c' < topo c := by
      rw [← hn.1]
      exact hvalid.topoOrder n c' hn.2 hc'
    G.extractTerm hvalid c' (selectedClass_child_of_valid hvalid hn.2 hc'))
termination_by topo c

/-- **Validity of ILP Extraction (`main.tex:443, 447`)**: for every selected e-class `c`, the
extracted term `G.extractTerm hvalid c hc` is genuinely represented by `c` in `G`. -/
theorem extractTerm_represents [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) {R : Finset C} {x : N → Bool} {topo : C → ℕ}
    (hvalid : G.IsValidExtraction R x topo) (c : C) (hc : G.SelectedClass x c) :
    G.Represents c (G.extractTerm hvalid c hc) := by
  rw [extractTerm]
  set n := Classical.choose hc
  have hn : G.eclass n = c ∧ x n = true := Classical.choose_spec hc
  set t : Term Op := .node (G.op n) ((G.children n).attach.map fun ⟨c', hc'⟩ ↦
    G.extractTerm hvalid c' (selectedClass_child_of_valid hvalid hn.2 hc'))
  have hrep : G.Represents (G.eclass n) t := by
    refine EGraph.Represents.node n _ ?_
    rw [List.forall₂_map_right_iff]
    have haux : ∀ (l : List C) (hl : ∀ c' ∈ l, c' ∈ G.children n),
        List.Forall₂ (fun a (b : {y // y ∈ G.children n}) ↦
          G.Represents a (G.extractTerm hvalid b.1
            (selectedClass_child_of_valid hvalid hn.2 b.2)))
          l (l.attachWith (· ∈ G.children n) hl) := by
      intro l hl
      induction l with
      | nil => exact List.Forall₂.nil
      | cons hd tl ih =>
          refine List.Forall₂.cons ?_ (ih fun y hy ↦ hl y (List.mem_cons_of_mem hd hy))
          have _hlt : topo hd < topo c := by
            rw [← hn.1]
            exact hvalid.topoOrder n hd hn.2 (hl hd List.mem_cons_self)
          exact G.extractTerm_represents hvalid hd
            (selectedClass_child_of_valid hvalid hn.2 (hl hd List.mem_cons_self))
    exact haux (G.children n) (fun _ h ↦ h)
  have hrep' : G.Represents c t := hn.1 ▸ hrep
  exact hrep'
termination_by topo c

/-- **Semantic Soundness of Extracted Designs `S* ≅ S` and `I* ≅ I` (`main.tex:375, 447`)**:
in any semantically sound e-graph, every extracted term evaluates to the exact semantic value of
its e-class. -/
theorem extractTerm_eval_eq [Fintype N] [DecidableEq C] {Val : Type*}
    (G : EGraph Op C N) {R : Finset C} {x : N → Bool} {topo : C → ℕ}
    (hvalid : G.IsValidExtraction R x topo)
    {interp : Op → List Val → Val} {sem : C → Val}
    (hsound : G.SemanticallySound interp sem)
    {c : C} (hc : G.SelectedClass x c) :
    (G.extractTerm hvalid c hc).eval interp = sem c :=
  G.represents_eval_eq hsound (G.extractTerm_represents hvalid c hc)

/-- **Syntactic Identity on Merged Roots (`main.tex:375, 491`)**: when specification and
implementation have been merged into the same e-class (`rootS = rootI`), the ILP extracts
syntactically identical designs `S* = I*`. -/
theorem extractTerm_spec_eq_impl_of_same_root [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) {R : Finset C} {x : N → Bool} {topo : C → ℕ}
    (hvalid : G.IsValidExtraction R x topo) {rootS rootI : C}
    (hsame : rootS = rootI)
    (hS : G.SelectedClass x rootS) (hI : G.SelectedClass x rootI) :
    G.extractTerm hvalid rootS hS = G.extractTerm hvalid rootI hI := by
  subst hsame
  rfl

/-- Selected directed child relation on e-classes: `c₁` has a selected node pointing to child
e-class `c₂`. -/
def selectedChildRel (G : EGraph Op C N) (x : N → Bool) (c₁ c₂ : C) : Prop :=
  ∃ n : N, G.eclass n = c₁ ∧ x n = true ∧ c₂ ∈ G.children n

/-- **Zero Unused Signals (`main.tex:443`)**: under Equations (3)–(6) (with Equation (6) on
non-root e-classes) and topological acyclicity, every selected e-class whose non-root
ancestors have nonempty parent sets is used along a directed chain of selected nodes from some
root `r ∈ R`. -/
theorem selected_reaches_root_of_parents [Finite C] [Fintype N] [DecidableEq C]
    {G : EGraph Op C N} {R : Finset C} {x : N → Bool} {topo : C → ℕ}
    (hmin : G.IsMinimalExtraction R x topo)
    (hpar : ∀ c : C, c ∉ R → G.SelectedClass x c → (G.parentNodes c).Nonempty)
    {c : C} (hc : G.SelectedClass x c) :
    ∃ r ∈ R, Relation.ReflTransGen (G.selectedChildRel x) r c := by
  classical
  cases nonempty_fintype C
  have hne : (Finset.univ : Finset C).Nonempty := ⟨c, Finset.mem_univ c⟩
  let M := (Finset.univ.image topo).max' (hne.image topo)
  have hleM : ∀ d : C, topo d ≤ M := fun d ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem topo (Finset.mem_univ d))
  suffices h : ∀ (k : ℕ) (d : C), M - topo d ≤ k → G.SelectedClass x d →
      ∃ r ∈ R, Relation.ReflTransGen (G.selectedChildRel x) r d from
    h (M - topo c) c le_rfl hc
  intro k
  induction k with
  | zero =>
      intro d hdist hd
      by_cases hdR : d ∈ R
      · exact ⟨d, hdR, Relation.ReflTransGen.refl⟩
      · exfalso
        have hparNe := hpar d hdR hd
        have hple := hmin.parentsNonRoot d hdR hparNe
        rcases hd with ⟨n, hnd, hnx⟩
        have hpos : 1 ≤ ((G.classNodes d).filter fun m ↦ x m = true).card :=
          Finset.card_pos.mpr ⟨n, by simp [hnd, hnx]⟩
        have hparPos : ((G.parentNodes d).filter fun m ↦ x m = true).Nonempty :=
          Finset.card_pos.mp (by omega)
        rcases hparPos with ⟨p, hp⟩
        simp only [Finset.mem_filter, mem_parentNodes] at hp
        have hlt : topo d < topo (G.eclass p) := hmin.topoOrder p d hp.2 hp.1
        have hpM : topo (G.eclass p) ≤ M := hleM (G.eclass p)
        omega
  | succ k ih =>
      intro d hdist hd
      by_cases hdR : d ∈ R
      · exact ⟨d, hdR, Relation.ReflTransGen.refl⟩
      · have hparNe := hpar d hdR hd
        have hple := hmin.parentsNonRoot d hdR hparNe
        rcases hd with ⟨n, hnd, hnx⟩
        have hpos : 1 ≤ ((G.classNodes d).filter fun m ↦ x m = true).card :=
          Finset.card_pos.mpr ⟨n, by simp [hnd, hnx]⟩
        have hparPos : ((G.parentNodes d).filter fun m ↦ x m = true).Nonempty :=
          Finset.card_pos.mp (by omega)
        rcases hparPos with ⟨p, hp⟩
        simp only [Finset.mem_filter, mem_parentNodes] at hp
        have hlt : topo d < topo (G.eclass p) := hmin.topoOrder p d hp.2 hp.1
        have hpM : topo (G.eclass p) ≤ M := hleM (G.eclass p)
        have hdistP : M - topo (G.eclass p) ≤ k := by omega
        have hpSel : G.SelectedClass x (G.eclass p) := ⟨p, rfl, hp.2⟩
        rcases ih (G.eclass p) hdistP hpSel with ⟨r, hrR, hrt⟩
        exact ⟨r, hrR, Relation.ReflTransGen.tail hrt ⟨p, rfl, hp.2, hp.1⟩⟩

/-- **Existence of a Lexicographically Optimal ILP Extraction (`main.tex:435-443`)**:
whenever the set of feasible binary extractions `F` (satisfying Equation (5)) is nonempty on a
finite e-graph, there exists an optimal solution `xStar ∈ F` maximizing `ilpObjective` (and hence
lexicographically maximizing shared nodes while minimizing unshared/total nodes). -/
theorem exists_ilp_maximizer [Fintype C] [Fintype N] [DecidableEq C]
    (G : EGraph Op C N) (cShared : Finset C)
    (F : Set (N → Bool)) (hne : F.Nonempty) :
    ∃ xStar ∈ F, ∀ x ∈ F, G.ilpObjective cShared x ≤ G.ilpObjective cShared xStar := by
  classical
  let sF : Finset (N → Bool) := Finset.univ.filter (· ∈ F)
  have hsNe : sF.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, by simp [sF, hx]⟩
  obtain ⟨xStar, hxStarMem, hmax⟩ := Finset.exists_max_image sF (G.ilpObjective cShared) hsNe
  have hxStarF : xStar ∈ F := by simpa [sF] using hxStarMem
  refine ⟨xStar, hxStarF, fun x hx ↦ hmax x ?_⟩
  simp [sF, hx]

end ILPConstraintsAndExtraction

end EGraph

section FormalizationNoteWitnesses

/-- **Formalization Note Witness 1 (`main.tex:377 vs 489`)**:
on a 1-class, 1-leaf e-graph with merged root `0`, the literal `∅`-initialized strict-descendant
iteration (`EGraph.strictDescStep`) omits the root `0` itself (`0 ∉ lfp`), whereas reflexive
reachability (`EGraph.reachStep` / `EGraph.reachableClasses`) includes `0` and achieves
`C_shared = C` as claimed in `main.tex:489`. -/
theorem literal_empty_init_omits_root :
    let G : EGraph Unit (Fin 1) (Fin 1) :=
      { eclass := fun _ ↦ 0, op := fun _ ↦ (), children := fun _ ↦ [] }
    (0 : Fin 1) ∉ (G.strictDescStep 0).lfp ∧ G.sharedClasses 0 0 = Finset.univ := by
  dsimp only
  set G : EGraph Unit (Fin 1) (Fin 1) :=
    { eclass := fun _ ↦ 0, op := fun _ ↦ (), children := fun _ ↦ [] }
  refine ⟨?_, ?_⟩
  · have hle : (G.strictDescStep 0).lfp ≤ (∅ : Set (Fin 1)) := by
      refine OrderHom.lfp_le (G.strictDescStep 0) ?_
      intro c hc
      rcases hc with (hrel | hmem) | ⟨_, hmem, _⟩
      · change G.childRel 0 c at hrel
        rw [EGraph.childRel_iff] at hrel
        rcases hrel with ⟨_, _, hmem⟩
        exact False.elim (List.not_mem_nil hmem)
      · exact hmem
      · exact False.elim hmem
    intro h0
    exact hle h0
  · exact (G.sharedClasses_eq_univ_of_same_root fun c ↦ by
      fin_cases c
      exact Relation.ReflTransGen.refl).1

/-- **Formalization Note Witness 2 (`main.tex:440, 443`, Equation (6))**:
on a 1-class, 2-node e-graph `{x, f(x)}` with a self-loop on the root e-class `0 ∈ R`
(`P_0 = {1} ≠ ∅`), literal Equation (6) (`SatisfiesParentsLiteral`, applied to all `c ∈ C`
including `c ∈ R`) is jointly inconsistent with Equation (4) (`SatisfiesAllOutputs`) and
topological acyclicity (`HasTopoOrder`). By contrast, restricting Equation (6) to non-root
e-classes `c ∈ C \ R` (`IsMinimalExtraction`) is cleanly satisfied by selecting the leaf node. -/
theorem literal_parent_constraint_infeasible_on_root_self_loop :
    let G : EGraph Bool (Fin 1) (Fin 2) :=
      { eclass := fun _ ↦ 0
        op := fun n ↦ n.val == 1
        children := fun n ↦ if n.val == 0 then [] else [0] }
    let R : Finset (Fin 1) := {0}
    (∀ (x : Fin 2 → Bool) (topo : Fin 1 → ℕ),
      ¬(G.SatisfiesAllOutputs R x ∧ G.SatisfiesParentsLiteral x ∧ G.HasTopoOrder x topo)) ∧
    G.IsMinimalExtraction R (fun n ↦ n.val == 0) (fun _ ↦ 0) := by
  dsimp only
  set G : EGraph Bool (Fin 1) (Fin 2) :=
    { eclass := fun _ ↦ 0
      op := fun n ↦ n.val == 1
      children := fun n ↦ if n.val == 0 then [] else [0] }
  set R : Finset (Fin 1) := {0}
  refine ⟨?_, ?_⟩
  · intro x topo ⟨hOut, hPar, hTopo⟩
    have hparNe : (G.parentNodes 0).Nonempty := ⟨1, by simp [G]⟩
    have hcardOut : ((G.classNodes 0).filter fun n ↦ x n = true).card = 1 :=
      hOut 0 (by simp [R])
    have hcardPar : 1 ≤ ((G.parentNodes 0).filter fun n ↦ x n = true).card := by
      have := hPar 0 hparNe
      omega
    have hnePar : ((G.parentNodes 0).filter fun n ↦ x n = true).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hnePar with ⟨p, hp⟩
    simp only [Finset.mem_filter, EGraph.mem_parentNodes] at hp
    have hlt := hTopo p 0 hp.2 hp.1
    have hecl : G.eclass p = 0 := rfl
    rw [hecl] at hlt
    exact Nat.lt_irrefl (topo 0) hlt
  · have hfilter0 : ((G.classNodes 0).filter fun n ↦ (n.val == 0) = true) = {0} := by
      ext n
      fin_cases n <;> simp [G]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro n c hch hnx
      fin_cases n
      · simp [G] at hch
      · simp at hnx
    · intro c hc
      have hc0 : c = 0 := by simpa [R] using hc
      subst hc0
      rw [hfilter0]
      rfl
    · intro c
      have hc0 : c = 0 := Subsingleton.elim c 0
      rw [hc0, hfilter0]
      simp
    · intro n c hnx hch
      fin_cases n
      · simp [G] at hch
      · simp at hnx
    · intro c hcR _
      exfalso
      fin_cases c
      exact hcR (by simp [R])

end FormalizationNoteWitnesses

end Papers.arxiv_2308_00431
