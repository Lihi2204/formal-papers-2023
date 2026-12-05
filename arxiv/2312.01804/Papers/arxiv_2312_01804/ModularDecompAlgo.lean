module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2312_01804.Encoding
public import Papers.arxiv_2312_01804.ModularDecompCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# Polynomial-Time Modular Decomposition Algorithms (Theorem 9)

This module formalizes the polynomial-time algorithms for **Theorem 9 (`th:module-decomp`)** of
arXiv:2312.01804 on all finite DAGs:

1. `computeISModularPartition`: computes the **unique** minimum partition into independent set
   modules (false-twin equivalence classes) in polynomial time (`ComputableInPolyTime`), used by
   Theorem 11 (`FPTIndepSet`).
2. `computePathISModularPartition`: computes a **minimum** partition into induced directed path
   modules and independent set modules for **every** finite DAG in polynomial time
   (`ComputableInPolyTime`), via the three-block decomposition from `ModularDecompCore` (false-twin
   IS classes of size `≥ 2`, maximal `P_{≥3}` induced path modules, `LinearTwin` chains paired into
   `⌈s / 2⌉` path modules, and remaining singletons), used by Theorem 10 (`FPTPathIS`).

## Main definitions

* `Papers.arxiv_2312_01804.falseTwinBool`,
  `Papers.arxiv_2312_01804.computeISModularPartition`: polynomial-time IS-module partition.
* `Papers.arxiv_2312_01804.linearTwinBool`, `Papers.arxiv_2312_01804.traceLinearChain`,
  `Papers.arxiv_2312_01804.tracePath`, `Papers.arxiv_2312_01804.isInducedPathModuleBool`,
  `Papers.arxiv_2312_01804.computePathISModularPartition`: polynomial-time minimum path-or-IS
  modular partition.

## Main results

* `Papers.arxiv_2312_01804.computeISModularPartition_spec`,
  `Papers.arxiv_2312_01804.computableInPolyTime_computeISModularPartition`: exactness and
  polynomial-time bound for IS-module partitions.
* `Papers.arxiv_2312_01804.computePathISModularPartition_spec`,
  `Papers.arxiv_2312_01804.computableInPolyTime_computePathISModularPartition`: exactness and
  polynomial-time bound for minimum path-or-IS modular partitions on all finite DAGs.
-/

public section

namespace Papers.arxiv_2312_01804

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Executable Polynomial-Time IS-Module Partition -/

/-- Boolean false-twin test on `DigraphRep`. -/
@[expose] def falseTwinBool (G : DigraphRep) (u v : ℕ) : Bool :=
  (List.range G.numVertices).all fun z =>
    (G.adjBool z u == G.adjBool z v) && (G.adjBool u z == G.adjBool v z)

/-- Polynomial-time computation of the unique minimum IS-module partition (`falseTwinPartition`). -/
@[expose] def computeISModularPartition (G : DigraphRep) : List (List ℕ) :=
  let n := G.numVertices
  let reps := (List.range n).filter fun u => !((List.range u).any fun w => falseTwinBool G w u)
  reps.map fun u => (List.range n).filter fun v => falseTwinBool G u v

theorem falseTwinBool_eq_true_iff (G : DigraphRep) (u v : Fin G.numVertices) :
    falseTwinBool G u.val v.val = true ↔ FalseTwin G.toDigraph u v := by
  rw [falseTwin_iff]
  simp only [falseTwinBool, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    refine ⟨fun z => ?_, fun z => ?_⟩
    · have hz := (h z.val z.isLt).1
      rw [← G.adjBool_fin_eq_true_iff z u, ← G.adjBool_fin_eq_true_iff z v, hz]
    · have hz := (h z.val z.isLt).2
      rw [← G.adjBool_fin_eq_true_iff u z, ← G.adjBool_fin_eq_true_iff v z, hz]
  · rintro ⟨h1, h2⟩ z hz
    constructor
    · apply Bool.eq_iff_iff.mpr
      rw [G.adjBool_fin_eq_true_iff ⟨z, hz⟩ u, G.adjBool_fin_eq_true_iff ⟨z, hz⟩ v]
      exact h1 ⟨z, hz⟩
    · apply Bool.eq_iff_iff.mpr
      rw [G.adjBool_fin_eq_true_iff u ⟨z, hz⟩, G.adjBool_fin_eq_true_iff v ⟨z, hz⟩]
      exact h2 ⟨z, hz⟩

/-- Convert a list of vertex indices `< n` to a `Finset (Fin n)`. -/
def finsetOfNatList (n : ℕ) (L : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => v.val ∈ L

theorem mem_finsetOfNatList {n : ℕ} {L : List ℕ} {v : Fin n} :
    v ∈ finsetOfNatList n L ↔ v.val ∈ L := by
  simp [finsetOfNatList]

theorem card_finsetOfNatList {n : ℕ} {L : List ℕ} (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < n) :
    (finsetOfNatList n L).card = L.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun v _ => v.val)
    (fun v hv => List.mem_toFinset.mpr (mem_finsetOfNatList.mp hv))
    (fun _ _ _ _ h => Fin.ext h)
    (fun x hx => ⟨⟨x, hlt x (List.mem_toFinset.mp hx)⟩,
      mem_finsetOfNatList.mpr (List.mem_toFinset.mp hx), rfl⟩)

/-- Exactness of `computeISModularPartition` on any loopless finite digraph `G`. -/
theorem computeISModularPartition_spec (G : DigraphRep)
    (hloopless : ∀ v : Fin G.numVertices, ¬ G.toDigraph.Adj v v) :
    let blks := computeISModularPartition G
    (∀ b ∈ blks, b.Nodup ∧ b ≠ [] ∧ ∀ x ∈ b, x < G.numVertices) ∧
    (blks.map (finsetOfNatList G.numVertices)).Nodup ∧
    (blks.map (finsetOfNatList G.numVertices)).toFinset = falseTwinPartition G.toDigraph ∧
    blks.length = minISModuleCount G.toDigraph := by
  classical
  set n := G.numVertices
  set reps := (List.range n).filter fun u => !((List.range u).any fun w => falseTwinBool G w u)
  have hblk_eq : ∀ u : Fin n,
      finsetOfNatList n ((List.range n).filter fun v => falseTwinBool G u.val v) =
        falseTwinClass G.toDigraph u := by
    intro u; ext v
    simp only [mem_finsetOfNatList, List.mem_filter, List.mem_range, v.isLt, true_and,
      falseTwinBool_eq_true_iff, mem_falseTwinClass]
  have hreps_lt : ∀ u ∈ reps, u < n := fun u hu => List.mem_range.mp (List.mem_filter.mp hu).1
  have hreps_nd : reps.Nodup := List.nodup_range.filter _
  have h1 : ∀ b ∈ computeISModularPartition G, b.Nodup ∧ b ≠ [] ∧ ∀ x ∈ b, x < n := by
    intro b hb
    simp only [computeISModularPartition, List.mem_map] at hb
    obtain ⟨u, hu, rfl⟩ := hb
    have hult : u < n := hreps_lt u hu
    refine ⟨List.nodup_range.filter _, ?_, fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1⟩
    intro hemp
    have hu_in : u ∈ (List.range n).filter (fun v => falseTwinBool G u v) := by
      simp only [List.mem_filter, List.mem_range]
      exact ⟨hult, (falseTwinBool_eq_true_iff G ⟨u, hult⟩ ⟨u, hult⟩).mpr (falseTwin_refl _ _)⟩
    rw [hemp] at hu_in; simp at hu_in
  have h2 : ((computeISModularPartition G).map (finsetOfNatList n)).Nodup := by
    simp only [computeISModularPartition, List.map_map, Function.comp_def]
    rw [List.nodup_map_iff_inj_on hreps_nd]
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁_lt := hreps_lt u₁ hu₁
    have hu₂_lt := hreps_lt u₂ hu₂
    rw [hblk_eq ⟨u₁, hu₁_lt⟩, hblk_eq ⟨u₂, hu₂_lt⟩] at heq
    have hft : FalseTwin G.toDigraph ⟨u₁, hu₁_lt⟩ ⟨u₂, hu₂_lt⟩ := by
      have : (⟨u₂, hu₂_lt⟩ : Fin n) ∈ falseTwinClass G.toDigraph ⟨u₁, hu₁_lt⟩ :=
        heq ▸ mem_falseTwinClass.mpr (falseTwin_refl _ _)
      exact mem_falseTwinClass.mp this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot := (List.mem_filter.mp hu₂).2
      simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range] at hnot
      have h12 := (falseTwinBool_eq_true_iff G ⟨u₁, hu₁_lt⟩ ⟨u₂, hu₂_lt⟩).mpr hft
      exact hnot u₁ hlt h12
    · have hnot := (List.mem_filter.mp hu₁).2
      simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range] at hnot
      have h21 := (falseTwinBool_eq_true_iff G ⟨u₂, hu₂_lt⟩ ⟨u₁, hu₁_lt⟩).mpr (falseTwin_symm hft)
      exact hnot u₂ hgt h21
  have h3 : ((computeISModularPartition G).map (finsetOfNatList n)).toFinset =
      falseTwinPartition G.toDigraph := by
    ext C
    rw [mem_falseTwinPartition_iff]
    simp only [computeISModularPartition, List.map_map, Function.comp_def, List.mem_toFinset,
      List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hreps_lt u hu⟩, (hblk_eq ⟨u, hreps_lt u hu⟩).symm⟩
    · rintro ⟨v, rfl⟩
      -- Pick the minimum `u < n` false-twin to `v`.
      have hex' : ∃ u : ℕ, ∃ hu : u < n, FalseTwin G.toDigraph ⟨u, hu⟩ v :=
        ⟨v.val, v.isLt, falseTwin_refl _ _⟩
      let u0 := Nat.find hex'
      obtain ⟨hu0_lt, hu0_ft⟩ := Nat.find_spec hex'
      have hu0_rep : u0 ∈ reps := by
        simp only [reps, List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false]
        refine ⟨hu0_lt, fun w hw => ?_⟩
        by_contra hne
        have hft_wu : FalseTwin G.toDigraph ⟨w, lt_trans hw hu0_lt⟩ ⟨u0, hu0_lt⟩ :=
          (falseTwinBool_eq_true_iff G ⟨w, lt_trans hw hu0_lt⟩ ⟨u0, hu0_lt⟩).mp
            (by cases h : falseTwinBool G w u0 <;> simp_all)
        exact Nat.find_min hex' hw ⟨lt_trans hw hu0_lt, falseTwin_trans hft_wu hu0_ft⟩
      refine ⟨u0, hu0_rep, ?_⟩
      rw [hblk_eq ⟨u0, hu0_lt⟩]
      exact falseTwinClass_eq_of_mem (mem_falseTwinClass.mpr (falseTwin_symm hu0_ft))
  have h4 : (computeISModularPartition G).length = minISModuleCount G.toDigraph := by
    rw [minISModuleCount_eq_card_falseTwinPartition hloopless, ← h3,
      List.toFinset_card_of_nodup h2, List.length_map]
  exact ⟨h1, h2, h3, h4⟩

/-- Boolean equality of two polynomial-time predicates. -/
theorem bool_beq_poly {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x == g x) enc encBool := by
  have hite : ComputableInPolyTime (fun x => if f x = true then g x else !(g x)) enc encBool :=
    hf.ite hg (bool_not.comp hg)
  have heq : (fun x => if f x = true then g x else !(g x)) = fun x => f x == g x := by
    funext x; cases f x <;> cases g x <;> rfl
  rwa [heq] at hite

private theorem computableInPolyTime_falseTwinBool :
    ComputableInPolyTime (fun p : (DigraphRep × ℕ) × ℕ => falseTwinBool p.1.1 p.1.2 p.2)
      (encPair (encPair encDigraphRep encUnary) encUnary) encBool := by
  let encP := encPair (encPair encDigraphRep encUnary) encUnary
  let encQ := encPair encP encUnary
  have hr : ComputableInPolyTime (fun p : (DigraphRep × ℕ) × ℕ => List.range p.1.1.numVertices)
      encP (encList encUnary) := range.comp (by fun_prop)
  have hG : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × ℕ => q.1.1.1)
      encQ encDigraphRep := by fun_prop
  have hu : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × ℕ => q.1.1.2)
      encQ encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × ℕ => q.1.2)
      encQ encUnary := by fun_prop
  have hz : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × ℕ => q.2)
      encQ encUnary := by fun_prop
  have htest : ComputableInPolyTime
      (fun q : ((DigraphRep × ℕ) × ℕ) × ℕ =>
        (q.1.1.1.adjBool q.2 q.1.1.2 == q.1.1.1.adjBool q.2 q.1.2) &&
          (q.1.1.1.adjBool q.1.1.2 q.2 == q.1.1.1.adjBool q.1.2 q.2)) encQ encBool :=
    bool_and'
      (bool_beq_poly (computableInPolyTime_adjBool_unary.comp ((hG.prod hz).prod hu))
        (computableInPolyTime_adjBool_unary.comp ((hG.prod hz).prod hv)))
      (bool_beq_poly (computableInPolyTime_adjBool_unary.comp ((hG.prod hu).prod hz))
        (computableInPolyTime_adjBool_unary.comp ((hG.prod hv).prod hz)))
  exact allWithInput
    (test := fun (p : (DigraphRep × ℕ) × ℕ) (z : ℕ) =>
      (p.1.1.adjBool z p.1.2 == p.1.1.adjBool z p.2) &&
        (p.1.1.adjBool p.1.2 z == p.1.1.adjBool p.2 z)) hr htest

/-- `computeISModularPartition` is computable in polynomial time. -/
theorem computableInPolyTime_computeISModularPartition :
    ComputableInPolyTime computeISModularPartition encDigraphRep (encList (encList encUnary)) := by
  have hn : ComputableInPolyTime (fun G : DigraphRep => G.numVertices) encDigraphRep encUnary :=
    by fun_prop
  have hreps : ComputableInPolyTime
      (fun G : DigraphRep => (List.range G.numVertices).filter fun u =>
        !((List.range u).any fun w => falseTwinBool G w u))
      encDigraphRep (encList encUnary) := by
    have htest : ComputableInPolyTime
        (fun p : DigraphRep × ℕ => !((List.range p.2).any fun w => falseTwinBool p.1 w p.2))
        (encPair encDigraphRep encUnary) encBool :=
      bool_not.comp (anyWithInput (test := fun p w => falseTwinBool p.1 w p.2)
        (range.comp (snd _ _))
        (computableInPolyTime_falseTwinBool.comp
          ((((fst _ _).comp (fst _ _)).prod (snd _ _)).prod ((snd _ _).comp (fst _ _)))))
    exact filterWith htest id' (range.comp hn)
  have hcls : ComputableInPolyTime
      (fun p : DigraphRep × ℕ =>
        (List.range p.1.numVertices).filter fun v => falseTwinBool p.1 p.2 v)
      (encPair encDigraphRep encUnary) (encList encUnary) :=
    filterWith computableInPolyTime_falseTwinBool id' (range.comp (hn.comp (fst _ _)))
  exact mapWith hcls id' hreps

/-! ### Executable Polynomial-Time Minimum Path-or-IS Modular Partition (All DAGs) -/

/-- Boolean `LinearTwin` test (`P₂`-module arc) on `DigraphRep`. -/
@[expose] def linearTwinBool (G : DigraphRep) (u v : ℕ) : Bool :=
  G.adjBool u v && (List.range G.numVertices).all fun z =>
    (z == u) || (z == v) ||
      ((G.adjBool z u == G.adjBool z v) && (G.adjBool u z == G.adjBool v z))

/-- True iff `u` starts a maximal `LinearTwin` chain of length `≥ 2`. -/
@[expose] def isLinearTwinStart (G : DigraphRep) (u : ℕ) : Bool :=
  !((List.range G.numVertices).any fun w => linearTwinBool G w u) &&
    (List.range G.numVertices).any fun v => linearTwinBool G u v

/-- One reverse-prepend step tracing a `LinearTwin` chain. -/
@[expose] def traceLinearChainRevStep (G : DigraphRep) (revCh : List ℕ) : List ℕ :=
  let cur := revCh.headD 0
  match (List.range G.numVertices).find? fun v =>
      linearTwinBool G cur v && !(revCh.any fun x => x == v) with
  | some v => v :: revCh
  | none => revCh

/-- Trace the maximal `LinearTwin` chain starting at `u` in directed order. -/
@[expose] def traceLinearChain (G : DigraphRep) (u : ℕ) : List ℕ :=
  ((traceLinearChainRevStep G)^[G.numVertices] [u]).reverse

/-- Pair consecutive elements of a `LinearTwin` chain into `⌈s / 2⌉` path modules of size `2` or
`1`. -/
@[expose] def pairUpChain (ch : List ℕ) : List (List ℕ) :=
  (List.range ((ch.length + 1) / 2)).map fun i =>
    if decide (2 * i + 1 < ch.length) then [ch.getD (2 * i) 0, ch.getD (2 * i + 1) 0]
    else [ch.getD (2 * i) 0]

/-- One reverse-prepend step tracing a candidate `P_{≥3}` induced path module starting at `u`. -/
@[expose] def tracePathRevStep (G : DigraphRep) (u : ℕ) (revP : List ℕ) : List ℕ :=
  let cur := revP.headD 0
  let cands := (List.range G.numVertices).filter fun w => G.adjBool cur w && !(G.adjBool u w)
  if cands.length == 1 then
    let w := cands.headD 0
    if !(revP.any fun x => x == w) then w :: revP else revP
  else revP

/-- Trace the unique candidate `P_{≥3}` path module starting with arc `u → v`. -/
@[expose] def tracePath (G : DigraphRep) (u v : ℕ) : List ℕ :=
  ((tracePathRevStep G u)^[G.numVertices] [v, u]).reverse

/-- Boolean check that `p` is an ordered induced directed path module of length `≥ 3`. -/
@[expose] def isInducedPathModuleBool (G : DigraphRep) (p : List ℕ) : Bool :=
  let n := G.numVertices
  decide (3 ≤ p.length) &&
  p.all (fun v => decide (v < n)) &&
  (List.range p.length).all (fun i =>
    (List.range p.length).all fun j =>
      (i == j || !(p.getD i 0 == p.getD j 0)) &&
        (G.adjBool (p.getD i 0) (p.getD j 0) == (j == i + 1))) &&
  p.all (fun x => p.all fun y => (List.range n).all fun z =>
    p.any (fun w => w == z) ||
      ((G.adjBool z x == G.adjBool z y) && (G.adjBool x z == G.adjBool y z)))

/-- Polynomial-time computation of a **minimum** partition of any finite DAG `G` into induced
directed path modules (`(true, p)` in path order) and independent set modules (`(false, b)`). -/
@[expose] def computePathISModularPartition (G : DigraphRep) : List (Bool × List ℕ) :=
  let n := G.numVertices
  let isBlocks := (computeISModularPartition G).filter fun b => decide (2 ≤ b.length)
  let p3Blocks := (List.range n).flatMap fun u =>
    match (List.range n).find? fun v =>
        G.adjBool u v && isInducedPathModuleBool G (tracePath G u v) with
    | some v => [tracePath G u v]
    | none => []
  let ltBlocks := ((List.range n).filter (isLinearTwinStart G)).flatMap fun u =>
    pairUpChain (traceLinearChain G u)
  let covered := (isBlocks ++ p3Blocks ++ ltBlocks).flatten
  let singBlocks :=
    ((List.range n).filter fun v => !(covered.any fun x => x == v)).map fun v => [v]
  isBlocks.map (fun b => (false, b)) ++
    (p3Blocks ++ ltBlocks).map (fun b => (true, b)) ++
    singBlocks.map (fun b => (false, b))

theorem isLinearTwinStart_eq (G : DigraphRep) (u : ℕ) :
    isLinearTwinStart G u =
      (!((List.range G.numVertices).any fun w => linearTwinBool G w u) &&
        (List.range G.numVertices).any fun v => linearTwinBool G u v) := rfl

theorem traceLinearChainRevStep_eq (G : DigraphRep) (revCh : List ℕ) :
    traceLinearChainRevStep G revCh =
      (let cur := revCh.headD 0
      match (List.range G.numVertices).find? fun v =>
          linearTwinBool G cur v && !(revCh.any fun x => x == v) with
      | some v => v :: revCh
      | none => revCh) := rfl

theorem tracePathRevStep_eq (G : DigraphRep) (u : ℕ) (revP : List ℕ) :
    tracePathRevStep G u revP =
      (let cur := revP.headD 0
      let cands := (List.range G.numVertices).filter fun w => G.adjBool cur w && !(G.adjBool u w)
      if cands.length == 1 then
        let w := cands.headD 0
        if !(revP.any fun x => x == w) then w :: revP else revP
      else revP) := rfl

theorem computePathISModularPartition_eq (G : DigraphRep) :
    computePathISModularPartition G =
      (let n := G.numVertices
      let isBlocks := (computeISModularPartition G).filter fun b => decide (2 ≤ b.length)
      let p3Blocks := (List.range n).flatMap fun u =>
        match (List.range n).find? fun v =>
            G.adjBool u v && isInducedPathModuleBool G (tracePath G u v) with
        | some v => [tracePath G u v]
        | none => []
      let ltBlocks := ((List.range n).filter (isLinearTwinStart G)).flatMap fun u =>
        pairUpChain (traceLinearChain G u)
      let covered := (isBlocks ++ p3Blocks ++ ltBlocks).flatten
      let singBlocks :=
        ((List.range n).filter fun v => !(covered.any fun x => x == v)).map fun v => [v]
      isBlocks.map (fun b => (false, b)) ++
        (p3Blocks ++ ltBlocks).map (fun b => (true, b)) ++
        singBlocks.map (fun b => (false, b))) := rfl

/-! ### Correctness of `computePathISModularPartition` on All Finite DAGs -/

theorem linearTwinBool_eq_true_iff (G : DigraphRep) (u v : Fin G.numVertices) :
    linearTwinBool G u.val v.val = true ↔ LinearTwin G.toDigraph u v := by
  rw [linearTwin_iff]
  simp only [linearTwinBool, Bool.and_eq_true, G.adjBool_fin_eq_true_iff,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h z hzu hzv
    have hz := h z.val z.isLt
    have h1 : z.val ≠ u.val := fun heq => hzu (Fin.ext heq)
    have h2 : z.val ≠ v.val := fun heq => hzv (Fin.ext heq)
    rcases hz with (h' | h') | ⟨ha, hb⟩
    · exact absurd h' h1
    · exact absurd h' h2
    · constructor
      · rw [← G.adjBool_fin_eq_true_iff z u, ← G.adjBool_fin_eq_true_iff z v, ha]
      · rw [← G.adjBool_fin_eq_true_iff u z, ← G.adjBool_fin_eq_true_iff v z, hb]
  · intro h z hz
    by_cases h1 : z = u.val
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : z = v.val
      · exact Or.inl (Or.inr h2)
      · right
        have h' := h ⟨z, hz⟩ (fun heq => h1 (congrArg Fin.val heq))
          (fun heq => h2 (congrArg Fin.val heq))
        constructor
        · apply Bool.eq_iff_iff.mpr
          rw [G.adjBool_fin_eq_true_iff ⟨z, hz⟩ u, G.adjBool_fin_eq_true_iff ⟨z, hz⟩ v]; exact h'.1
        · apply Bool.eq_iff_iff.mpr
          rw [G.adjBool_fin_eq_true_iff u ⟨z, hz⟩, G.adjBool_fin_eq_true_iff v ⟨z, hz⟩]; exact h'.2

/-- Specification of `isInducedPathModuleBool`. -/
theorem isInducedPathModuleBool_spec (G : DigraphRep) {p : List ℕ}
    (hp : isInducedPathModuleBool G p = true) :
    3 ≤ p.length ∧ p.Nodup ∧ (∀ x ∈ p, x < G.numVertices) ∧
    IsPathModule G.toDigraph (finsetOfNatList G.numVertices p) ∧
    ∀ i j (hi : i < p.length) (hj : j < p.length)
      (h1 : p[i] < G.numVertices) (h2 : p[j] < G.numVertices),
      G.toDigraph.Adj ⟨p[i], h1⟩ ⟨p[j], h2⟩ ↔ j = i + 1 := by
  simp only [isInducedPathModuleBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    List.any_eq_true] at hp
  obtain ⟨⟨⟨hlen3, hlt⟩, hpath⟩, hmod⟩ := hp
  have hnd : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext
    rcases (hpath i hi j hj).1 with h | hne
    · exact h
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hne
      exact absurd heq hne
  have hadj_get : ∀ i j (hi : i < p.length) (hj : j < p.length)
      (h1 : p[i] < G.numVertices) (h2 : p[j] < G.numVertices),
      G.toDigraph.Adj ⟨p[i], h1⟩ ⟨p[j], h2⟩ ↔ j = i + 1 := by
    intro i j hi hj h1 h2
    have h := (hpath i hi j hj).2
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
    rw [← G.adjBool_fin_eq_true_iff, h, beq_iff_eq]
  have hpath_fin : IsInducedDirectedPath G.toDigraph (finsetOfNatList G.numVertices p) := by
    rw [isInducedDirectedPath_iff]
    let q : List (Fin G.numVertices) := p.attach.map fun x => ⟨x.val, hlt x.val x.property⟩
    refine ⟨q, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)]
      intro a _ b _ heq; exact Subtype.ext (congrArg Fin.val heq)
    · intro hnil
      have h0 : q.length = 0 := by rw [hnil]; rfl
      simp only [q, List.length_map, List.length_attach] at h0; omega
    · intro v
      simp only [q, mem_finsetOfNatList, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨a, ha, hv⟩ => by rw [← hv]; exact ha, fun hv => ⟨v.val, hv, Fin.eta v v.isLt⟩⟩
    · intro i j hi hj
      have hi' : i < p.length := by simpa [q] using hi
      have hj' : j < p.length := by simpa [q] using hj
      have hqi : q[i] = ⟨p[i], hlt _ (List.getElem_mem hi')⟩ := by simp [q]
      have hqj : q[j] = ⟨p[j], hlt _ (List.getElem_mem hj')⟩ := by simp [q]
      rw [hqi, hqj]
      exact hadj_get i j hi' hj' _ _
  have hmod_fin : IsModule G.toDigraph (finsetOfNatList G.numVertices p) := by
    rw [isModule_iff]
    intro x hx y hy z hz
    rw [mem_finsetOfNatList] at hx hy hz
    rcases hmod x.val hx y.val hy z.val z.isLt with ⟨w, hw, hzw⟩ | ⟨h1, h2⟩
    · exact absurd (hzw ▸ hw) hz
    · constructor
      · rw [← G.adjBool_fin_eq_true_iff z x, ← G.adjBool_fin_eq_true_iff z y, h1]
      · rw [← G.adjBool_fin_eq_true_iff x z, ← G.adjBool_fin_eq_true_iff y z, h2]
  exact ⟨hlen3, hnd, hlt, isPathModule_iff.mpr ⟨hmod_fin, hpath_fin⟩, hadj_get⟩

/-- Completeness of `tracePath`: if `P` is a `P_{≥3}` path module with ordered vertex list `p`,
then `tracePath G p[0] p[1] = p.map Fin.val` and `isInducedPathModuleBool` accepts it. -/
theorem tracePath_eq_of_isPathModule (G : DigraphRep) {P : Finset (Fin G.numVertices)}
    (hP : IsPathModule G.toDigraph P) (hP3 : 3 ≤ P.card)
    {p : List (Fin G.numVertices)} (hnd : p.Nodup) (hmem : ∀ v, v ∈ p ↔ v ∈ P)
    (hadj : ∀ i j (hi : i < p.length) (hj : j < p.length), G.toDigraph.Adj p[i] p[j] ↔ j = i + 1) :
    let u := (p[0]'(by
      have : p.length = P.card := by
        have hto : p.toFinset = P := by ext x; simp [hmem x]
        rw [← List.toFinset_card_of_nodup hnd, hto]
      omega)).val
    let v := (p[1]'(by
      have : p.length = P.card := by
        have hto : p.toFinset = P := by ext x; simp [hmem x]
        rw [← List.toFinset_card_of_nodup hnd, hto]
      omega)).val
    tracePath G u v = p.map Fin.val ∧ isInducedPathModuleBool G (p.map Fin.val) = true := by
  have hplen : p.length = P.card := by
    have hto : p.toFinset = P := by ext x; simp [hmem x]
    rw [← List.toFinset_card_of_nodup hnd, hto]
  have hplen_le : p.length ≤ G.numVertices := by
    rw [hplen]; exact (Finset.card_le_univ P).trans (by simp)
  set u0 : Fin G.numVertices := p[0]'(by omega)
  set v0 : Fin G.numVertices := p[1]'(by omega)
  -- Characterize `{w < n | G.adjBool p[i] w && !G.adjBool p[0] w}` for `1 ≤ i < p.length`.
  have hcands : ∀ i (hi : i < p.length), 1 ≤ i →
      ((List.range G.numVertices).filter fun w => G.adjBool p[i].val w && !(G.adjBool u0.val w)) =
        if hnext : i + 1 < p.length then [p[i + 1].val] else [] := by
    intro i hi hi1
    have hmem_filt : ∀ w : ℕ,
        w ∈ ((List.range G.numVertices).filter fun w =>
            G.adjBool p[i].val w && !(G.adjBool u0.val w)) ↔
          ∃ hnext : i + 1 < p.length, w = p[i + 1].val := by
      intro w
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨hw_lt, hadj_iw, hnadj_0w⟩
        have h1 : G.toDigraph.Adj p[i] ⟨w, hw_lt⟩ :=
          (G.adjBool_fin_eq_true_iff p[i] ⟨w, hw_lt⟩).mp hadj_iw
        have h0 : ¬ G.toDigraph.Adj u0 ⟨w, hw_lt⟩ := fun h => by
          have := (G.adjBool_fin_eq_true_iff u0 ⟨w, hw_lt⟩).mpr h
          rw [hnadj_0w] at this; exact Bool.false_ne_true this
        have hw_inP : (⟨w, hw_lt⟩ : Fin G.numVertices) ∈ P := by
          by_contra hnotP
          exact h0 ((isModule_iff.mp (isPathModule_iff.mp hP).1 p[i]
            ((hmem _).mp (List.getElem_mem hi))
            u0 ((hmem _).mp (List.getElem_mem (by omega))) ⟨w, hw_lt⟩ hnotP).2.mp h1)
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((hmem _).mpr hw_inP)
        have hj_eq : j = i + 1 := (hadj i j hi hj).mp (hjeq ▸ h1)
        exact ⟨hj_eq ▸ hj, by have := congrArg Fin.val hjeq; subst hj_eq; exact this.symm⟩
      · rintro ⟨hnext, rfl⟩
        refine ⟨p[i + 1].isLt, (G.adjBool_fin_eq_true_iff _ _).mpr ((hadj i (i +
          1) hi hnext).mpr rfl), ?_⟩
        cases hb : G.adjBool u0.val p[i + 1].val
        · rfl
        · have := (hadj 0 (i + 1) (by omega) hnext).mp ((G.adjBool_fin_eq_true_iff _ _).mp hb)
          omega
    split_ifs with hnext
    · have hnd_f : ((List.range G.numVertices).filter fun w =>
          G.adjBool p[i].val w && !(G.adjBool u0.val w)).Nodup := List.nodup_range.filter _
      cases hf : (List.range G.numVertices).filter
          (fun w => G.adjBool p[i].val w && !(G.adjBool u0.val w)) with
      | nil =>
        have := (hmem_filt p[i + 1].val).mpr ⟨hnext, rfl⟩
        rw [hf] at this; simp at this
      | cons a rest =>
        have ha : a = p[i + 1].val :=
          ((hmem_filt a).mp (by rw [hf]; exact List.mem_cons_self ..)).2
        have hrest : rest = [] := by
          cases rest with
          | nil => rfl
          | cons b bs =>
            have hb : b = p[i + 1].val :=
              ((hmem_filt b).mp
                (by rw [hf]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
            rw [hf, List.nodup_cons] at hnd_f
            exact absurd (ha.trans hb.symm ▸ List.mem_cons_self ..) hnd_f.1
        rw [ha, hrest]
    · rw [List.filter_eq_nil_iff]
      intro w hw
      by_contra htrue
      have hmem' : w ∈ (List.range G.numVertices).filter
          (fun w => G.adjBool p[i].val w && !(G.adjBool u0.val w)) :=
        List.mem_filter.mpr ⟨hw,
          by cases h : (G.adjBool p[i].val w && !(G.adjBool u0.val w)) <;> simp_all⟩
      exact hnext ((hmem_filt w).mp hmem').1
  -- Induction on iteration count `t`.
  have hiter : ∀ t : ℕ,
      (tracePathRevStep G u0.val)^[t] [v0.val, u0.val] =
        ((p.take (min p.length (t + 2))).map Fin.val).reverse := by
    intro t
    induction t with
    | zero =>
      have hmin : min p.length 2 = 2 := Nat.min_eq_right (by omega)
      rw [hmin]
      cases p with
      | nil => simp at hplen; omega
      | cons a tl =>
        cases tl with
        | nil => simp at hplen; omega
        | cons b tl2 => simp [u0, v0]
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hlt : t + 2 < p.length
      · have hm1 : min p.length (t + 2) = t + 2 := Nat.min_eq_right (by omega)
        have hm2 : min p.length (t + 1 + 2) = t + 3 := Nat.min_eq_right (by omega)
        rw [hm1, hm2]
        have htake_eq : p.take (t + 2) = p.take (t + 1) ++ [p[t + 1]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
        have hhead : (((p.take (t + 2)).map Fin.val).reverse).headD 0 =
          (p[t + 1]'(by omega)).val := by
          rw [htake_eq, List.map_append, List.map_singleton, List.reverse_append]; rfl
        unfold tracePathRevStep
        dsimp only
        rw [hhead, hcands (t + 1) (by omega) (by omega), dite_eq_left hlt]
        have hnot_in : (((p.take (t + 2)).map Fin.val).reverse.any fun x => x == p[t + 2].val) =
          false := by
          rw [List.any_eq_false]
          intro x hx
          simp only [List.mem_reverse, List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
          have hj_lt : j < t + 2 := by have := List.length_take_le (t + 2) p; omega
          simp only [beq_iff_eq]
          intro heq
          have hj_eq := (List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨j, by omega⟩) (a₂ := ⟨t + 2, hlt⟩)
            (Fin.ext (by simpa [List.getElem_take] using heq))
          simp at hj_eq; omega
        simp only [List.length_singleton, beq_self_eq_true, ↓reduceIte, List.headD_cons, hnot_in,
          Bool.not_false]
        have htake3 : p.take (t + 3) = p.take (t + 2) ++ [p[t + 2]'hlt] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
        rw [htake3, List.map_append, List.map_singleton, List.reverse_append]; rfl
      · have hm1 : min p.length (t + 2) = p.length := Nat.min_eq_left (by omega)
        have hm2 : min p.length (t + 1 + 2) = p.length := Nat.min_eq_left (by omega)
        rw [hm1, hm2, List.take_length]
        have hhead : ((p.map Fin.val).reverse).headD 0 = (p[p.length - 1]'(by omega)).val := by
          have hsp : p = p.take (p.length - 1) ++ [p[p.length - 1]'(by omega)] := by
            have := List.take_add_one (i := p.length - 1) (l := p)
            rw [Nat.sub_add_cancel (by omega), List.take_length,
              List.getElem?_eq_getElem (by omega), Option.toList_some] at this
            exact this
          conv_lhs => rw [hsp]
          rw [List.map_append, List.map_singleton, List.reverse_append]; rfl
        unfold tracePathRevStep
        dsimp only
        rw [hhead, hcands (p.length - 1) (by omega) (by omega), dite_eq_right (by omega)]
        simp
  have htrace : tracePath G u0.val v0.val = p.map Fin.val := by
    unfold tracePath
    rw [hiter G.numVertices, Nat.min_eq_left (by omega), List.take_length, List.reverse_reverse]
  refine ⟨htrace, ?_⟩
  simp only [isInducedPathModuleBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_map, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq, List.any_eq_true, List.length_map]
  refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.isLt
  · intro i hi j hj
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ (by simp [hj]),
      List.getElem_map, List.getElem_map]
    constructor
    · by_cases hij : i = j
      · exact Or.inl hij
      · right; intro heq
        have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ :=
          ⟨j, hj⟩) (Fin.ext heq)
        exact hij (congrArg Fin.val this)
    · apply Bool.eq_iff_iff.mpr
      rw [G.adjBool_fin_eq_true_iff, hadj i j hi hj, beq_iff_eq]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
    by_cases hzP : (⟨z, hz⟩ : Fin G.numVertices) ∈ P
    · left; exact ⟨z, ⟨⟨z, hz⟩, (hmem _).mpr hzP, rfl⟩, rfl⟩
    · right
      have hm := isModule_iff.mp (isPathModule_iff.mp hP).1 x ((hmem x).mp hx)
        y ((hmem y).mp hy) ⟨z, hz⟩ hzP
      constructor
      · apply Bool.eq_iff_iff.mpr
        rw [G.adjBool_fin_eq_true_iff ⟨z, hz⟩ x, G.adjBool_fin_eq_true_iff ⟨z, hz⟩ y]; exact hm.1
      · apply Bool.eq_iff_iff.mpr
        rw [G.adjBool_fin_eq_true_iff x ⟨z, hz⟩, G.adjBool_fin_eq_true_iff y ⟨z, hz⟩]; exact hm.2

/-- Exact properties of `traceLinearChain` on a finite DAG `G`: starting at any `LinearTwin` start
vertex `u`, `traceLinearChain G u` lists the maximal `LinearTwin` chain from `u` in order. -/
theorem traceLinearChain_spec (G : DigraphRep) (hDAG : IsDAG G.toDigraph)
    {u : Fin G.numVertices} (hstart : isLinearTwinStart G u.val = true) :
    let ch := traceLinearChain G u.val
    2 ≤ ch.length ∧ ch.Nodup ∧ (∀ x ∈ ch, x < G.numVertices) ∧
    (∀ i (hi : i + 1 < ch.length)
      (h1 : ch[i]'(by omega) < G.numVertices) (h2 : ch[i + 1] < G.numVertices),
      LinearTwin G.toDigraph ⟨ch[i]'(by omega), h1⟩ ⟨ch[i + 1], h2⟩) ∧
    ch.head? = some u.val ∧
    (∀ (hlast : ch.getLastD 0 < G.numVertices) (v : Fin G.numVertices),
      ¬ LinearTwin G.toDigraph ⟨ch.getLastD 0, hlast⟩ v) := by
  classical
  -- First prove an explicit step invariant for `(traceLinearChainRevStep G)^[t] [u.val]`.
  let n := G.numVertices
  let ValidRev (L : List ℕ) : Prop :=
    L ≠ [] ∧ L.Nodup ∧ (∀ x ∈ L, x < n) ∧ L.getLast? = some u.val ∧
    ∀ i (hi : i + 1 < L.length),
      ∃ h1 : L[i + 1] < n, ∃ h2 : L[i]'(by omega) < n,
        LinearTwin G.toDigraph ⟨L[i + 1], h1⟩ ⟨L[i]'(by omega), h2⟩
  have hvalid_init : ValidRev [u.val] :=
    ⟨List.cons_ne_nil _ _, List.nodup_singleton _, fun x hx => by simp at hx; omega, rfl,
      fun i hi => by simp at hi⟩
  have hstep_valid : ∀ L, ValidRev L →
      ValidRev (traceLinearChainRevStep G L) ∧
      ((traceLinearChainRevStep G L).length = L.length + 1 ∨
        (traceLinearChainRevStep G L = L ∧
          ∀ v : Fin n, ∀ h0 : L.headD 0 < n, ¬ LinearTwin G.toDigraph ⟨L.headD 0, h0⟩ v)) := by
    intro L ⟨hne, hnd, hlt, hlast, hchain⟩
    have hhead_lt : L.headD 0 < n := by
      cases L with
      | nil => exact absurd rfl hne
      | cons a tl => exact hlt a (List.mem_cons_self ..)
    unfold traceLinearChainRevStep
    dsimp only
    cases hfind : (List.range n).find?
        (fun v => linearTwinBool G (L.headD 0) v && !(L.any fun x => x == v)) with
    | none =>
      refine ⟨⟨hne, hnd, hlt, hlast, hchain⟩, Or.inr ⟨rfl, fun v h0 hlt_v => ?_⟩⟩
      have hf := List.find?_eq_none.mp hfind v.val (List.mem_range.mpr v.isLt)
      have htb : linearTwinBool G (L.headD 0) v.val = true :=
        (linearTwinBool_eq_true_iff G ⟨L.headD 0, h0⟩ v).mpr hlt_v
      -- Show `v.val ∉ L` because `G` is a DAG and every element of `L` reaches `L.headD 0`!
      have hv_notin : v.val ∉ L := by
        intro hvL
        -- Every element `L[j]` reaches `L[0] = L.headD 0` by induction on `j`!
        have hreach_head : ∀ j (hj : j < L.length),
            Reaches G.toDigraph ⟨L[j], hlt _ (List.getElem_mem hj)⟩ ⟨L.headD 0, h0⟩ := by
          intro j; induction j with
          | zero =>
            intro hj
            have h0eq : (⟨L[0], hlt _ (List.getElem_mem hj)⟩ : Fin n) = ⟨L.headD 0, h0⟩ := by
              cases L with
              | nil => exact absurd rfl hne
              | cons a tl => rfl
            rw [h0eq]; exact reaches_refl _ _
          | succ j ih =>
            intro hj
            obtain ⟨h1, h2, hlt_step⟩ := hchain j hj
            exact reaches_trans (reaches_single (linearTwin_iff.mp hlt_step).1) (ih (by omega))
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hvL
        have hreach : Reaches G.toDigraph v ⟨L.headD 0, h0⟩ := by
          have : (⟨L[j], hlt _ (List.getElem_mem hj)⟩ : Fin n) = v := Fin.ext hjeq
          exact this ▸ hreach_head j hj
        exact isDAG_iff.mp hDAG ⟨L.headD 0, h0⟩
          (strictReaches_of_strictReaches_of_reaches
            (strictReaches_single (linearTwin_iff.mp hlt_v).1) hreach)
      have hany_f : (L.any fun x => x == v.val) = false := by
        rw [List.any_eq_false]; intro x hx; simp only [beq_iff_eq]
        exact fun heq => hv_notin (heq ▸ hx)
      rw [htb, hany_f] at hf; exact absurd hf (by decide)
    | some v =>
      have hv_lt : v < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hv_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hv_pred
      have hv_notin : v ∉ L := fun h => hv_pred.2 v h rfl
      have hv_lt_adj : LinearTwin G.toDigraph ⟨L.headD 0, hhead_lt⟩ ⟨v, hv_lt⟩ :=
        (linearTwinBool_eq_true_iff G ⟨L.headD 0, hhead_lt⟩ ⟨v, hv_lt⟩).mp hv_pred.1
      refine ⟨⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hv_notin, hnd⟩, ?_, ?_, ?_⟩, Or.inl rfl⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv_lt
        · exact hlt x hx'
      · cases L with
        | nil => exact absurd rfl hne
        | cons a tl => simpa using hlast
      · intro i hi
        cases i with
        | zero =>
          cases L with
          | nil => exact absurd rfl hne
          | cons a tl => exact ⟨hhead_lt, hv_lt, by simpa using hv_lt_adj⟩
        | succ i =>
          simpa using hchain i (by simpa using hi)
  have hiter_valid : ∀ t, ValidRev ((traceLinearChainRevStep G)^[t] [u.val]) := by
    intro t; induction t with
    | zero => exact hvalid_init
    | succ t ih => rw [Function.iterate_succ_apply']; exact (hstep_valid _ ih).1
  -- Show that after `n` steps we MUST have reached a fixed point (since `Nodup` + `< n` caps length
  -- at `n`).
  have hfixed_exists : ∃ t < n,
      traceLinearChainRevStep G ((traceLinearChainRevStep G)^[t] [u.val]) =
        (traceLinearChainRevStep G)^[t] [u.val] ∧
      ∀ v : Fin n, ∀ h0 : (((traceLinearChainRevStep G)^[t] [u.val]).headD 0) < n,
        ¬ LinearTwin G.toDigraph ⟨((traceLinearChainRevStep G)^[t] [u.val]).headD 0, h0⟩ v := by
    by_contra hno
    push Not at hno
    have hlen_grow : ∀ t ≤ n, ((traceLinearChainRevStep G)^[t] [u.val]).length = t + 1 := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro htle
        rw [Function.iterate_succ_apply']
        rcases (hstep_valid _ (hiter_valid t)).2 with h1 | ⟨heq, hmax⟩
        · rw [h1, ih (by omega)]
        · exfalso
          obtain ⟨v, h0, hltv⟩ := hno t (by omega) heq
          exact hmax v h0 hltv
    have hlen_n : ((traceLinearChainRevStep G)^[n] [u.val]).length = n + 1 := hlen_grow n le_rfl
    have hval_n := hiter_valid n
    have hle_n : ((traceLinearChainRevStep G)^[n] [u.val]).length ≤ n := by
      rw [← card_finsetOfNatList hval_n.2.1 hval_n.2.2.1]
      exact (Finset.card_le_univ _).trans (by simp [n])
    omega
  obtain ⟨t0, ht0_lt, hfix0, hno_ext0⟩ := hfixed_exists
  have hstay : ∀ m, (traceLinearChainRevStep G)^[t0 + m] [u.val] =
      (traceLinearChainRevStep G)^[t0] [u.val] := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix0]
  have hrev_eq : (traceLinearChainRevStep G)^[n] [u.val] =
      (traceLinearChainRevStep G)^[t0] [u.val] := by
    have h := hstay (n - t0)
    rwa [Nat.add_sub_of_le (Nat.le_of_lt ht0_lt)] at h
  dsimp only
  unfold traceLinearChain
  set rev := (traceLinearChainRevStep G)^[n] [u.val] with hrev_def
  obtain ⟨hne_r, hnd_r, hlt_r, hlast_r, hchain_r⟩ := hiter_valid n
  rw [← hrev_def] at hne_r hnd_r hlt_r hlast_r hchain_r
  have hch_nd : rev.reverse.Nodup := List.nodup_reverse.mpr hnd_r
  have hch_lt : ∀ x ∈ rev.reverse, x < n := fun x hx => hlt_r x (List.mem_reverse.mp hx)
  -- Check `2 ≤ rev.length` (from `hstart`, `u` has a `LinearTwin` successor, so step 0 grows!).
  have hge2 : 2 ≤ rev.reverse.length := by
    rw [List.length_reverse]
    by_contra hlt2
    have hlen1 : rev.length = 1 := by
      have hpos : 0 < rev.length := List.length_pos_iff.mpr hne_r
      omega
    have hrev_sing : rev = [u.val] := by
      cases hrev : rev with
      | nil => exact absurd hrev hne_r
      | cons a tl =>
        rw [hrev] at hlast_r hlen1
        cases tl with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hlast_r; rw [hlast_r]
        | cons _ _ => simp at hlen1
    simp only [isLinearTwinStart, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hstart
    obtain ⟨v, hv_lt, hv_ltb⟩ := hstart.2
    have hlt_uv := (linearTwinBool_eq_true_iff G u ⟨v, hv_lt⟩).mp hv_ltb
    rw [← hrev_eq, hrev_sing] at hno_ext0
    exact hno_ext0 ⟨v, hv_lt⟩ u.isLt hlt_uv
  refine ⟨hge2, hch_nd, hch_lt, ?_, ?_, ?_⟩
  · intro i hi h1 h2
    have hi' : i + 1 < rev.length := by simpa using hi
    set j := rev.length - 2 - i
    have hj : j + 1 < rev.length := by omega
    obtain ⟨h1', h2', hlt_step⟩ := hchain_r j hj
    have heq1 : rev.reverse[i]'(by rw [List.length_reverse]; omega) = rev[j + 1] := by
      rw [List.getElem_reverse]; congr 1; omega
    have heq2 : rev.reverse[i + 1]'(by rw [List.length_reverse]; omega) = rev[j]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have hf1 : (⟨rev.reverse[i]'(by rw [List.length_reverse]; omega), h1⟩ : Fin n) =
        ⟨rev[j + 1], h1'⟩ := Fin.ext heq1
    have hf2 : (⟨rev.reverse[i + 1]'(by rw [List.length_reverse]; omega), h2⟩ : Fin n) =
        ⟨rev[j]'(by omega), h2'⟩ := Fin.ext heq2
    convert hlt_step using 1
  · rw [List.head?_reverse]; exact hlast_r
  · intro hlast v
    have hgl : rev.reverse.getLastD 0 = rev.headD 0 := by
      cases hrev : rev with
      | nil => exact absurd hrev hne_r
      | cons a tl => simp
    have hhead_lt : rev.headD 0 < n := by
      cases hrev : rev with
      | nil => exact absurd hrev hne_r
      | cons a tl =>
        rw [hrev] at hlt_r
        exact hlt_r a (List.mem_cons_self ..)
    have hno := hno_ext0 v (hrev_eq ▸ hhead_lt)
    have hf : (⟨rev.reverse.getLastD 0, hlast⟩ : Fin n) =
        ⟨((traceLinearChainRevStep G)^[t0] [u.val]).headD 0, hrev_eq ▸ hhead_lt⟩ :=
      Fin.ext (by dsimp only; rw [hgl, hrev_eq])
    rw [hf]; exact hno

/-- `tracePath G u v` always has head `u`. -/
theorem tracePath_head (G : DigraphRep) (u v : ℕ) :
    (tracePath G u v).head? = some u := by
  have hlast : ∀ t, ((tracePathRevStep G u)^[t] [v, u]).getLast? = some u := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      set L := (tracePathRevStep G u)^[t] [v, u]
      have hne : L ≠ [] := fun h => by rw [h] at ih; simp at ih
      unfold tracePathRevStep; dsimp only
      split_ifs
      · cases hL : L with
        | nil => exact absurd hL hne
        | cons a tl => rw [hL] at ih; simpa using ih
      · exact ih
      · exact ih
  unfold tracePath
  rw [List.head?_reverse]
  exact hlast G.numVertices

/-- Exact properties of `pairUpChain` on a `LinearTwin` chain. -/
theorem pairUpChain_spec (G : DigraphRep) (hDAG : IsDAG G.toDigraph)
    {ch : List ℕ} (hnd : ch.Nodup) (hlt : ∀ x ∈ ch, x < G.numVertices)
    (hlt_adj : ∀ i (hi : i + 1 < ch.length)
      (h1 : ch[i]'(by omega) < G.numVertices) (h2 : ch[i + 1] < G.numVertices),
      LinearTwin G.toDigraph ⟨ch[i]'(by omega), h1⟩ ⟨ch[i + 1], h2⟩) :
    (pairUpChain ch).length = (ch.length + 1) / 2 ∧
    (∀ b ∈ pairUpChain ch, b.Nodup ∧ b ≠ [] ∧ (∀ x ∈ b, x < G.numVertices) ∧
      IsPathModule G.toDigraph (finsetOfNatList G.numVertices b) ∧
      ∀ i j (hi : i < b.length) (hj : j < b.length)
        (h1 : b[i] < G.numVertices) (h2 : b[j] < G.numVertices),
        G.toDigraph.Adj ⟨b[i], h1⟩ ⟨b[j], h2⟩ ↔ j = i + 1) ∧
    (∀ x, (∃ b ∈ pairUpChain ch, x ∈ b) ↔ x ∈ ch) ∧
    (pairUpChain ch).Pairwise (fun b₁ b₂ => ∀ x ∈ b₁, x ∉ b₂) := by
  set n := G.numVertices
  have hlen : (pairUpChain ch).length = (ch.length + 1) / 2 := by simp [pairUpChain]
  have hmem_at : ∀ i (hi : i < (ch.length + 1) / 2),
      let b := if decide (2 * i + 1 < ch.length)
        then [ch.getD (2 * i) 0, ch.getD (2 * i + 1) 0] else [ch.getD (2 * i) 0]
      (∀ x ∈ b, x = ch[2 * i]'(by omega) ∨ ∃ h1 : 2 * i + 1 < ch.length, x = ch[2 * i + 1]) := by
    intro i hi b x hx
    dsimp only [b] at hx
    by_cases h1 : 2 * i + 1 < ch.length
    · rw [decide_eq_true h1, ite_eq_left rfl, List.mem_cons, List.mem_singleton] at hx
      rcases hx with rfl | rfl
      · left; exact List.getD_eq_getElem _ _ (by omega)
      · right; exact ⟨h1, List.getD_eq_getElem _ _ h1⟩
    · rw [decide_eq_false h1] at hx
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hx
      left; rw [hx]; exact List.getD_eq_getElem _ _ (by omega)
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro b hb
    simp only [pairUpChain, List.mem_map, List.mem_range] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    by_cases h1 : 2 * i + 1 < ch.length
    · rw [decide_eq_true h1, ite_eq_left rfl,
        List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h1]
      set a := ch[2 * i]'(by omega)
      set c := ch[2 * i + 1]'h1
      have ha : a < n := hlt _ (List.getElem_mem _)
      have hc : c < n := hlt _ (List.getElem_mem _)
      have hac_ne : a ≠ c := fun heq => by
        have := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨2 * i, by omega⟩) (a₂ := ⟨2 * i + 1, h1⟩) heq
        simp at this
      have hlt_ac : LinearTwin G.toDigraph ⟨a, ha⟩ ⟨c, hc⟩ := hlt_adj (2 * i) h1 ha hc
      have hset : finsetOfNatList n [a, c] = {⟨a, ha⟩, ⟨c, hc⟩} := by
        ext v; simp [mem_finsetOfNatList, Fin.ext_iff]
      have hpm : IsPathModule G.toDigraph (finsetOfNatList n [a, c]) := by
        rw [hset]
        exact (isPathModule_pair_iff hDAG (fun h => hac_ne (congrArg Fin.val h))).mpr
          (Or.inl hlt_ac)
      refine ⟨by simp [hac_ne], List.cons_ne_nil _ _,
        fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> assumption,
        hpm, fun p q hp hq hp1 hq1 => ?_⟩
      simp only [List.length_cons, List.length_nil] at hp hq
      interval_cases p <;> interval_cases q
      · simp [hDAG.irrefl]
      · simp [(linearTwin_iff.mp hlt_ac).1]
      · have hca : ¬ G.toDigraph.Adj ⟨c, hc⟩ ⟨a, ha⟩ := fun h =>
          isDAG_iff.mp hDAG ⟨a, ha⟩ (strictReaches_trans
            (strictReaches_single (linearTwin_iff.mp hlt_ac).1) (strictReaches_single h))
        simp [hca]
      · simp [hDAG.irrefl]
    · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by omega)]
      set a := ch[2 * i]'(by omega)
      have ha : a < n := hlt _ (List.getElem_mem _)
      have hset : finsetOfNatList n [a] = {⟨a, ha⟩} := by
        ext v; simp [mem_finsetOfNatList, Fin.ext_iff]
      refine ⟨List.nodup_singleton _, List.cons_ne_nil _ _,
        fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact ha,
        hset ▸ isPathModule_singleton hDAG.irrefl ⟨a, ha⟩, fun p q hp hq hp1 hq1 => ?_⟩
      simp only [List.length_cons, List.length_nil] at hp hq
      interval_cases p; interval_cases q; simp [hDAG.irrefl]
  · intro x
    constructor
    · rintro ⟨b, hb, hxb⟩
      simp only [pairUpChain, List.mem_map, List.mem_range] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      rcases hmem_at i hi x hxb with rfl | ⟨_, rfl⟩ <;> exact List.getElem_mem _
    · intro hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      refine ⟨_, List.mem_map.mpr ⟨j / 2, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
      by_cases h1 : 2 * (j / 2) + 1 < ch.length
      · rw [decide_eq_true h1, ite_eq_left rfl,
          List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h1,
          List.mem_cons, List.mem_singleton]
        by_cases heven : j % 2 = 0
        · left; congr 1; omega
        · right; congr 1; omega
      · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by omega), List.mem_singleton]
        congr 1; omega
  · unfold pairUpChain
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {i₁ i₂} hi₁ hi₂ hlt_i => ?_
    intro x hx1 hx2
    have hi1_lt : i₁ < (ch.length + 1) / 2 := List.mem_range.mp hi₁
    have hi2_lt : i₂ < (ch.length + 1) / 2 := List.mem_range.mp hi₂
    have h1 := hmem_at i₁ hi1_lt x hx1
    have h2 := hmem_at i₂ hi2_lt x hx2
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    rcases h1 with rfl | ⟨h1', rfl⟩ <;> rcases h2 with heq | ⟨h2', heq⟩
    · have := hinj (a₁ := ⟨2 * i₁, by omega⟩) (a₂ := ⟨2 * i₂, by omega⟩) heq; simp at this; omega
    · have := hinj (a₁ := ⟨2 * i₁, by omega⟩) (a₂ := ⟨2 * i₂ + 1, h2'⟩) heq; simp at this; omega
    · have := hinj (a₁ := ⟨2 * i₁ + 1, h1'⟩) (a₂ := ⟨2 * i₂, by omega⟩) heq; simp at this; omega
    · have := hinj (a₁ := ⟨2 * i₁ + 1, h1'⟩) (a₂ := ⟨2 * i₂ + 1, h2'⟩) heq; simp at this; omega

/-- Pairwise disjointness of `zones` implies sum of filtered block counts is `≤ P.card`. -/
theorem sum_card_filter_subset_le {V : Type*} [DecidableEq V]
    {P : Finset (Finset V)} (hne : ∀ M ∈ P, M.Nonempty) :
    ∀ (zones : List (Finset V)), zones.Pairwise Disjoint →
      (zones.map fun Z => (P.filter fun M => M ⊆ Z).card).sum ≤ P.card := by
  suffices ∀ (zones : List (Finset V)), zones.Pairwise Disjoint →
      (zones.map fun Z => (P.filter fun M => M ⊆ Z).card).sum =
        (P.filter fun M => ∃ Z ∈ zones, M ⊆ Z).card by
    intro zones hpw
    rw [this zones hpw]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  intro zones; induction zones with
  | nil => intro _; simp
  | cons Z rest ih =>
    intro hpw
    obtain ⟨hZdisj, hrest⟩ := List.pairwise_cons.mp hpw
    simp only [List.map_cons, List.sum_cons, ih hrest]
    have hdisj : Disjoint (P.filter fun M => M ⊆ Z)
        (P.filter fun M => ∃ Z' ∈ rest, M ⊆ Z') := by
      rw [Finset.disjoint_left]
      intro M hM1 hM2
      obtain ⟨hMP, hMZ⟩ := Finset.mem_filter.mp hM1
      obtain ⟨_, Z', hZ'mem, hMZ'⟩ := Finset.mem_filter.mp hM2
      obtain ⟨v, hv⟩ := hne M hMP
      exact Finset.disjoint_left.mp (hZdisj Z' hZ'mem) (hMZ hv) (hMZ' hv)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext M
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_cons]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, Z', hZ', h2⟩)
      · exact ⟨h1, Z, Or.inl rfl, h2⟩
      · exact ⟨h1, Z', Or.inr hZ', h2⟩
    · rintro ⟨h1, Z', rfl | hZ', h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, Z', hZ', h2⟩

end Papers.arxiv_2312_01804
