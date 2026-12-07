module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Limiting Sets in Digital
   Topology", arXiv:2302.01383 (v3), https://arxiv.org/abs/2302.01383v3. Original paper copyright
   (c) 2023 Laurence Boxer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DigitalTopology.Basic
public import PaperLib.Combinatorics.DigitalTopology.Homotopy
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Grid.IntRect
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases

/-!
# Preliminaries and Freezing Sets in Digital Topology

This module formalizes Section 2 (*Preliminaries*) of Laurence Boxer, *"Limiting Sets in Digital
Topology"*, `arXiv:2302.01383v3`, under standard Lean axioms.

Building on `Combinatorics.Grid` (`cuAdj`, `cuAdjGraph`, `intInterval`, `GenIntRect`) and
`SimpleGraph` (`IsDigitalContinuous`, `DigitalMap`, `IsDigitalIso`, `DigitalPath`,
`DigitalHomotopy`, `IsDigitalRetraction`, `IsDigitalRetract`, `closedNeighborSet`, `metricBall`,
`dist`, `diam`, `cycleGraph`), we establish finite $c_u$-neighborhoods and low-dimensional
regularity counts, the Rosenfeld boundary $\mathrm{Bd}(X)$ and its facet characterization on boxes,
coordinate projections, digital arcs in bijection with simple graph paths, walk pushforward and
metric non-expansion for digitally continuous maps, closed $m$-neighborhoods and diameter properties
on finite connected graphs, exact modular distance and unique shortest arcs on cycle graphs, and the
freezing-set results for unique shortest paths, $n$-dimensional boxes, and $3$-point cycle covers.

## Main declarations

- **Adjacencies, boundaries, projections & arcs**: `cuNeighbors`, `cuAdjGraph_degree_one`,
  `cuAdjGraph_degree_top`, `cuAdjGraph_low_dim_degrees`, `digitalBoundary`,
  `mem_digitalBoundary_genIntRect_iff`, `coordProj`, `coordProjVec`,
  `isDigitalContinuous_coordProj`, `exists_digitalPath_iff_exists_intInterval_map`, `IsDigitalArc`,
  `isDigitalArc_toDigitalPath_of_isPath`, `exists_isPath_of_isDigitalArc`.
- **Digital continuity & metric non-expansion**: `IsDigitalContinuous.exists_walk_length_le`,
  `IsDigitalContinuous.edist_le`, `IsDigitalContinuous.dist_le`, `DigitalMap.dist_le`.
- **Shortest-arc metric, balls, diameter & cycles**: `dist_eq_sInf_isDigitalArc`,
  `mem_metricBall_iff_dist_le`, `metricBall_one_eq_closedNeighborSet`,
  `exists_dist_eq_diam_of_connected`, `cycleGraph_dist_eq`, `cycleShortestArcSet`,
  `mem_cycleShortestArcSet_iff_sub_le`, `exists_unique_shortest_walk_cycleGraph`.
- **Freezing sets**: `IsFreezingSet`, `IsMinimalFreezingSet`, `fixed_on_unique_shortest_walk`,
  `fixed_on_unique_shortest_digitalPath`, `rectCorners`, `dist_cuOne_induce_genIntRect`,
  `fixed_of_fixed_on_rectCorners`, `isFreezingSet_rectCorners_cuOne`,
  `not_isMinimalFreezingSet_singleton_interval_witness`, `isMinimalFreezingSet_rectCorners_iff`,
  `eq_id_iff_fixed_on_triple_cycleGraph`, `isFreezingSet_triple_cycleGraph`,
  `not_isFreezingSet_pair_cycleGraph`, `isMinimalFreezingSet_triple_cycleGraph`,
  `isMinimalFreezingSet_cycleGraph_five_witness`.

## Source correspondence

- **§2.1 Adjacencies** (`arXiv:2302.01383v3`, lines 107–187): $c_u$-adjacencies and degrees
  (`cuNeighbors`, `cuAdjGraph_degree_one`, `cuAdjGraph_degree_top`, `cuAdjGraph_low_dim_degrees`);
  $N(x), N^*(x)$ (`SimpleGraph.neighborSet`, `SimpleGraph.closedNeighborSet`); Definition 2.1
  (`digitalBoundary`, `mem_digitalBoundary_genIntRect_iff`); Definition 2.2
  (`SimpleGraph.DigitalPath`).
- **§2.2 Digitally continuous functions** (lines 189–284; lines 242–249 uncompiled comment):
  Definition 2.3 (`SimpleGraph.IsDigitalContinuous`); Theorem 2.4 (,
  `SimpleGraph.isDigitalContinuous_iff_adjOrEq`); Theorem 2.5 (,
  `SimpleGraph.IsDigitalContinuous.comp`, `IsDigitalContinuous.edist_le`,
  `IsDigitalContinuous.dist_le`); isomorphisms (`SimpleGraph.IsDigitalIso`); projections $p_i$
  (`coordProj`, `coordProjVec`, `isDigitalContinuous_coordProj`); Definition 2.6 and retracts
  (`SimpleGraph.DigitalHomotopy`, `SimpleGraph.IsDigitalRetraction`,
  `SimpleGraph.IsDigitalRetract`).
- **§2.3 Digital paths and simple closed curves** (lines 285–335): path maps and arcs
  (`exists_digitalPath_iff_exists_intInterval_map`, `IsDigitalArc`,
  `exists_isPath_of_isDigitalArc`); Definition 2.7 (`dist_eq_sInf_isDigitalArc`); $N^*(x, m)$
  (`mem_metricBall_iff_dist_le`, `metricBall_one_eq_closedNeighborSet`); $\mathrm{diam}(X, \kappa)$
  (`dist_le_diam_of_connected`, `exists_dist_eq_diam_of_connected`); cycles $C_n$
  (`cycleGraph_dist_eq`, `cycleShortestArcSet`, `exists_unique_shortest_walk_cycleGraph`).
- **§2.4 Freezing sets** (, lines 336–390): Definition 2.8
  (, `IsFreezingSet`, `IsMinimalFreezingSet`); Proposition 2.9
  (, `fixed_on_unique_shortest_walk`,
  `fixed_on_unique_shortest_digitalPath`); Theorem 2.10 (,
  `fixed_of_fixed_on_rectCorners`, `isFreezingSet_rectCorners_cuOne`,
  `isMinimalFreezingSet_rectCorners_iff`); Theorem 2.11 (,
  `eq_id_iff_fixed_on_triple_cycleGraph`, `isFreezingSet_triple_cycleGraph`,
  `isMinimalFreezingSet_triple_cycleGraph`).

## Formalization Notes

- In `arXiv:2302.01383v3`, Theorem 2.10 (, second bullet, lines 372–374),
  minimality of the corner freezing set $A = \prod_{i=1}^n \{r_i, s_i\}$ for
  $X = \prod_{i=1}^n [r_i, s_i]_{\mathbb{Z}}$ under $c_1$-adjacency when $n \in \{1, 2\}$ omits the
  nontriviality condition $\#X > 1$ (i.e. $\exists i,\ r_i < s_i$; compare Theorem 4.1 on line 860
  and Proposition 3.5 at $m = 0$ on line 495). When $r_i = s_i$ for all $i$, $X = A = \{r\}$ is a
  singleton so $\emptyset \subsetneq A$ already freezes $X$
  (`not_isMinimalFreezingSet_rectCorners_of_lower_eq_upper`,
  `not_isMinimalFreezingSet_singleton_interval_witness`); `isMinimalFreezingSet_rectCorners_iff`
  proves the exact equivalence with $\exists i,\ r_i < s_i$ for $n \in \{1, 2\}$.
-/

@[expose] public section

namespace Papers.arxiv_2302_01383

open Combinatorics.Grid SimpleGraph
open scoped Fin.CommRing

/-! ### 1. Adjacencies, Digital Boundary, Coordinate Projections, and Digital Arcs -/

section AdjacenciesAndBoundary

/-- The finite set of $c_u$-neighbors of a lattice point $x \in \mathbb{Z}^n$, carved out of
`Combinatorics.Grid.intStarNeighbors`. -/
def cuNeighbors {n : ℕ} (u : ℕ) (x : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  (intStarNeighbors x).filter ((cuAdjGraph n u).Adj x)

/-- Definitional unfolding of `cuNeighbors`. -/
lemma cuNeighbors_def {n : ℕ} (u : ℕ) (x : Fin n → ℤ) :
    cuNeighbors u x = (intStarNeighbors x).filter ((cuAdjGraph n u).Adj x) := rfl

/-- Membership in `cuNeighbors u x` is equivalent to $c_u$-adjacency with `x`. -/
@[simp, grind =]
lemma mem_cuNeighbors_iff {n u : ℕ} {x y : Fin n → ℤ} :
    y ∈ cuNeighbors u x ↔ (cuAdjGraph n u).Adj x y := by
  rw [cuNeighbors_def, Finset.mem_filter, mem_intStarNeighbors_iff, intStarGraph_adj_iff]
  exact ⟨fun h ↦ h.2,
    fun h ↦ ⟨(cuAdj_iff_intLInfDist_eq_one_and_card_le.mp (cuAdjGraph_adj.mp h)).1, h⟩⟩

/-- Finite neighbor-set instance on `Combinatorics.Grid.cuAdjGraph` via `cuNeighbors`. -/
instance instFintypeCuAdjGraphNeighborSet (n u : ℕ) (x : Fin n → ℤ) :
    Fintype ((cuAdjGraph n u).neighborSet x) :=
  Fintype.ofFinset (cuNeighbors u x) fun _ ↦ mem_cuNeighbors_iff

/-- The `neighborFinset` of `x` in `Combinatorics.Grid.cuAdjGraph n u` equals `cuNeighbors u x`. -/
@[simp]
lemma cuAdjGraph_neighborFinset {n u : ℕ} (x : Fin n → ℤ) :
    (cuAdjGraph n u).neighborFinset x = cuNeighbors u x := by
  ext y; simp only [mem_neighborFinset, mem_cuNeighbors_iff]

/-- Every lattice point $x \in \mathbb{Z}^n$ has degree $2n$ under $c_1$-adjacency. -/
theorem cuAdjGraph_degree_one {n : ℕ} (x : Fin n → ℤ) :
    (cuAdjGraph n 1).degree x = 2 * n := by
  rw [← card_neighborFinset_eq_degree, cuAdjGraph_neighborFinset]
  have hEq : cuNeighbors 1 x = intLatticeNeighbors x := by
    ext y; rw [mem_cuNeighbors_iff, cuAdjGraph_one_eq_intLatticeGraph, mem_intLatticeNeighbors]
  rw [hEq, card_intLatticeNeighbors]

/-- Every lattice point $x \in \mathbb{Z}^n$ ($n > 0$) has degree $3^n - 1$ under $c_u$-adjacency
whenever $n \le u$. -/
theorem cuAdjGraph_degree_top {n u : ℕ} (hn : 0 < n) (hnu : n ≤ u) (x : Fin n → ℤ) :
    (cuAdjGraph n u).degree x = 3 ^ n - 1 := by
  rw [← card_neighborFinset_eq_degree, cuAdjGraph_neighborFinset]
  have hEq : cuNeighbors u x = intStarNeighbors x := by
    ext y
    rw [mem_cuNeighbors_iff, cuAdjGraph_eq_intStarGraph_of_le hn hnu, mem_intStarNeighbors_iff]
  rw [hEq, card_intStarNeighbors]

private lemma cuNeighbors_translate {n u : ℕ} (x : Fin n → ℤ) :
    cuNeighbors u x =
      (cuNeighbors u (0 : Fin n → ℤ)).map ⟨fun z ↦ x + z, add_right_injective x⟩ := by
  ext y
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_cuNeighbors_iff, cuAdjGraph_adj,
    cuAdj_iff]
  constructor
  · intro h
    refine ⟨y - x, ⟨fun h0 ↦ h.1 (sub_eq_zero.mp h0.symm).symm, ?_, fun j hj ↦ ?_⟩,
      add_sub_cancel x y⟩
    · have hfilt : (Finset.univ.filter fun i : Fin n ↦ |(0 : Fin n → ℤ) i - (y - x) i| = 1) =
          Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, Pi.sub_apply,
          zero_sub, abs_neg, abs_sub_comm]
      exact hfilt ▸ h.2.1
    · rw [Pi.zero_apply, Pi.sub_apply, zero_sub, abs_neg, abs_sub_comm] at hj
      simp [h.2.2 j hj]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun h0 ↦ hz.1 (add_left_cancel ((add_zero x).trans h0)), ?_, fun j hj ↦ ?_⟩
    · have hfilt : (Finset.univ.filter fun i : Fin n ↦ |x i - (x + z) i| = 1) =
          Finset.univ.filter fun i : Fin n ↦ |(0 : Fin n → ℤ) i - z i| = 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
          sub_add_cancel_left, Pi.zero_apply, zero_sub]
      exact hfilt ▸ hz.2.1
    · have hj' : |(0 : Fin n → ℤ) j - z j| ≠ 1 := by
        simpa only [Pi.add_apply, sub_add_cancel_left, Pi.zero_apply, zero_sub] using hj
      have hz0 := hz.2.2 j hj'; simp only [Pi.zero_apply] at hz0; simp [← hz0]

/-- Low-dimensional regularity counts of $c_u$-adjacencies: $c_1$ on $\mathbb{Z}$ is $2$-regular;
$c_1$ and $c_2$ on $\mathbb{Z}^2$ are $4$- and $8$-regular; and $c_1$, $c_2$, and $c_3$ on
$\mathbb{Z}^3$ are $6$-, $18$-, and $26$-regular. -/
theorem cuAdjGraph_low_dim_degrees :
    (∀ x : Fin 1 → ℤ, (cuAdjGraph 1 1).degree x = 2) ∧
    (∀ x : Fin 2 → ℤ, (cuAdjGraph 2 1).degree x = 4 ∧ (cuAdjGraph 2 2).degree x = 8) ∧
    (∀ x : Fin 3 → ℤ, (cuAdjGraph 3 1).degree x = 6 ∧
      (cuAdjGraph 3 2).degree x = 18 ∧ (cuAdjGraph 3 3).degree x = 26) := by
  refine ⟨fun x ↦ cuAdjGraph_degree_one x,
    fun x ↦ ⟨cuAdjGraph_degree_one x, cuAdjGraph_degree_top (by decide) le_rfl x⟩,
    fun x ↦ ⟨cuAdjGraph_degree_one x, ?_, cuAdjGraph_degree_top (by decide) le_rfl x⟩⟩
  rw [← card_neighborFinset_eq_degree, cuAdjGraph_neighborFinset, cuNeighbors_translate,
    Finset.card_map]
  decide

/-- The digital boundary $\mathrm{Bd}(X)$ of $X \subseteq \mathbb{Z}^n$: points $x \in X$ that are
$c_1$-adjacent to at least one background point in $\mathbb{Z}^n \setminus X$. -/
def digitalBoundary {n : ℕ} (X : Set (Fin n → ℤ)) : Set (Fin n → ℤ) :=
  {x ∈ X | ∃ y ∉ X, (cuAdjGraph n 1).Adj x y}

/-- Definitional unfolding of `digitalBoundary`. -/
lemma digitalBoundary_def {n : ℕ} (X : Set (Fin n → ℤ)) :
    digitalBoundary X = {x ∈ X | ∃ y ∉ X, (cuAdjGraph n 1).Adj x y} := rfl

/-- Membership characterization for `digitalBoundary`. -/
@[simp, grind =]
lemma mem_digitalBoundary_iff {n : ℕ} {X : Set (Fin n → ℤ)} {x : Fin n → ℤ} :
    x ∈ digitalBoundary X ↔ x ∈ X ∧ ∃ y ∉ X, (cuAdjGraph n 1).Adj x y := Iff.rfl

/-- Every point of `digitalBoundary X` belongs to `X`. -/
lemma digitalBoundary_subset {n : ℕ} (X : Set (Fin n → ℤ)) : digitalBoundary X ⊆ X :=
  fun _ hx ↦ hx.1

/-- `digitalBoundary X` coincides with `Combinatorics.Grid.outerVertexBoundary Xᶜ X`. -/
lemma digitalBoundary_eq_outerVertexBoundary {n : ℕ} (X : Set (Fin n → ℤ)) :
    digitalBoundary X = outerVertexBoundary Xᶜ X := by
  ext x; simp only [mem_digitalBoundary_iff, mem_outerVertexBoundary_iff, Set.mem_compl_iff,
    cuAdjGraph_one_eq_intLatticeGraph, adj_comm]

/-- A lattice point belongs to the digital boundary of $R = \prod_i [a_i, b_i]_{\mathbb{Z}}$ if
and only if it belongs to $R$ and attains $a_i$ or $b_i$ in at least one coordinate. -/
theorem mem_digitalBoundary_genIntRect_iff {n : ℕ} {R : GenIntRect n} {x : Fin n → ℤ} :
    x ∈ digitalBoundary R.toSet ↔
      x ∈ R.toSet ∧ ∃ i : Fin n, x i = R.lower i ∨ x i = R.upper i := by
  rw [mem_digitalBoundary_iff, cuAdjGraph_one_eq_intLatticeGraph]
  refine ⟨fun ⟨hx, y, hy, hadj⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, i, hi⟩ ↦ ⟨hx, ?_⟩⟩
  · obtain ⟨i, heq, habs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
    rw [GenIntRect.mem_toSet] at hy; push Not at hy; obtain ⟨k, hk⟩ := hy
    have hki : k = i := by by_contra hne; have hxk := hx k; have heqk := heq k hne; omega
    subst hki; have hxi := hx k; rw [← Int.natCast_natAbs] at habs; exact ⟨k, by omega⟩
  · rcases hi with hlow | hupp
    · refine ⟨x - intAxisPoint n i 1, fun hy ↦ ?_, ?_⟩
      · have hyi := (hy i).1; simp only [Pi.sub_apply, intAxisPoint_apply_self] at hyi; omega
      · rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def, sub_sub_cancel,
          intL1Norm_intAxisPoint]; rfl
    · refine ⟨x + intAxisPoint n i 1, fun hy ↦ ?_, ?_⟩
      · have hyi := (hy i).2; simp only [Pi.add_apply, intAxisPoint_apply_self] at hyi; omega
      · rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_comm, intL1Dist_def,
          add_sub_cancel_left, intL1Norm_intAxisPoint]; rfl

/-- Projection $p_i : \mathbb{Z}^n \to \mathbb{Z}$ onto the $i$-th coordinate. -/
def coordProj {n : ℕ} (i : Fin n) (x : Fin n → ℤ) : ℤ := x i

/-- Definitional unfolding of `coordProj`. -/
lemma coordProj_def {n : ℕ} (i : Fin n) (x : Fin n → ℤ) : coordProj i x = x i := rfl

/-- Evaluation of `coordProj`. -/
@[simp, grind =]
lemma coordProj_apply {n : ℕ} (i : Fin n) (x : Fin n → ℤ) : coordProj i x = x i := rfl

/-- Coordinate projection viewed as a lattice map $\mathbb{Z}^n \to \mathbb{Z}^1$ (`Fin 1 → ℤ`). -/
def coordProjVec {n : ℕ} (i : Fin n) (x : Fin n → ℤ) : Fin 1 → ℤ := fun _ ↦ coordProj i x

/-- Definitional unfolding of `coordProjVec`. -/
lemma coordProjVec_def {n : ℕ} (i : Fin n) (x : Fin n → ℤ) :
    coordProjVec i x = fun _ ↦ coordProj i x := rfl

/-- Evaluation of `coordProjVec`. -/
@[simp, grind =]
lemma coordProjVec_apply {n : ℕ} (i : Fin n) (x : Fin n → ℤ) (j : Fin 1) :
    coordProjVec i x j = x i := rfl

/-- Under reflexive $c_u$-adjacency in $\mathbb{Z}^n$, every coordinate changes by at most $1$. -/
lemma abs_coordProj_sub_le_of_cuAdjOrEq {n u : ℕ} (i : Fin n) {x y : Fin n → ℤ}
    (hxy : (cuAdjGraph n u).AdjOrEq x y) : |coordProj i x - coordProj i y| ≤ 1 := by
  rcases adjOrEq_iff.mp hxy with hadj | rfl
  · have h1 := (cuAdj_iff_intLInfDist_eq_one_and_card_le.mp (cuAdjGraph_adj.mp hadj)).1
    have hi := intLInfDist_le_iff.mp h1.le i
    rw [coordProj_apply, coordProj_apply, ← Int.natCast_natAbs]; omega
  · simp

/-- Every coordinate projection `coordProjVec i` is digitally continuous from `cuAdjGraph n u`
to `cuAdjGraph 1 1`. -/
theorem isDigitalContinuous_coordProj {n : ℕ} (u : ℕ) (i : Fin n) :
    (cuAdjGraph n u).IsDigitalContinuous (cuAdjGraph 1 1) (coordProjVec i) := by
  rw [isDigitalContinuous_iff_adjOrEq]; intro x y hadj
  have hle := abs_coordProj_sub_le_of_cuAdjOrEq i (adjOrEq_iff.mpr (Or.inl hadj))
  by_cases hEq : x i = y i
  · exact adjOrEq_iff.mpr (Or.inr (funext fun _ ↦ hEq))
  · refine adjOrEq_iff.mpr (Or.inl ?_)
    rw [cuAdjGraph_one_eq_intLatticeGraph, intLatticeGraph_adj, Fin.sum_univ_one,
      coordProjVec_apply, coordProjVec_apply]
    rw [coordProj_apply, coordProj_apply] at hle
    have hpos : 0 < |x i - y i| := abs_pos.mpr (sub_ne_zero.mpr hEq); omega

/-- Bundled `SimpleGraph.DigitalMap` for the $i$-th coordinate projection. -/
def coordProjDigitalMap {n : ℕ} (u : ℕ) (i : Fin n) :
    DigitalMap (cuAdjGraph n u) (cuAdjGraph 1 1) :=
  ⟨coordProjVec i, fun hadj ↦ (isDigitalContinuous_coordProj u i).adjOrEq hadj⟩

@[simp]
lemma coordProjDigitalMap_apply {n : ℕ} (u : ℕ) (i : Fin n) (x : Fin n → ℤ) (j : Fin 1) :
    coordProjDigitalMap u i x j = x i := rfl

/-- View `p : DigitalPath G m x y` as a digitally continuous map from $[0, m]_{\mathbb{Z}}$
(`intInterval 0 m` with $c_1$-adjacency) into $G$. -/
def digitalPathToIntIntervalMap {V : Type*} {G : SimpleGraph V} {m : ℕ} {x y : V}
    (p : DigitalPath G m x y) :
    DigitalMap ((cuAdjGraph 1 1).induce (intInterval 0 (m : ℤ))) G where
  toFun t := p ⟨(t.1 0).toNat, by obtain ⟨h0, hm⟩ := t.2; omega⟩
  map_adjOrEq' {a b} hab := by
    obtain ⟨ha0, ham⟩ := a.2; obtain ⟨hb0, hbm⟩ := b.2
    change (cuAdjGraph 1 1).Adj a.1 b.1 at hab
    rw [cuAdjGraph_one_eq_intLatticeGraph, intLatticeGraph_adj, Fin.sum_univ_one,
      ← Int.natCast_natAbs] at hab
    apply p.map_adjOrEq; rw [pathGraph_adj]; dsimp only; omega

@[simp]
lemma digitalPathToIntIntervalMap_apply {V : Type*} {G : SimpleGraph V} {m : ℕ} {x y : V}
    (p : DigitalPath G m x y) (t : intInterval 0 (m : ℤ)) :
    digitalPathToIntIntervalMap p t = p ⟨(t.1 0).toNat, by obtain ⟨h0, hm⟩ := t.2; omega⟩ := rfl

/-- Construct a `SimpleGraph.DigitalPath G m x y` from a $(c_1, G)$-digitally continuous map on
$[0, m]_{\mathbb{Z}}$ sending $0$ to $x$ and $m$ to $y$. -/
def digitalPathOfIntIntervalMap {V : Type*} {G : SimpleGraph V} {m : ℕ} {x y : V}
    (f : intInterval 0 (m : ℤ) → V)
    (hf : ((cuAdjGraph 1 1).induce (intInterval 0 (m : ℤ))).IsDigitalContinuous G f)
    (h0 : f ⟨fun _ ↦ 0, mem_intInterval.mpr ⟨le_rfl, Nat.cast_nonneg m⟩⟩ = x)
    (hm : f ⟨fun _ ↦ (m : ℤ), mem_intInterval.mpr ⟨Nat.cast_nonneg m, le_rfl⟩⟩ = y) :
    DigitalPath G m x y where
  toFun i := f ⟨fun _ ↦ (i.1 : ℤ), mem_intInterval.mpr ⟨Nat.cast_nonneg i.1, by omega⟩⟩
  map_adjOrEq' {i j} hij := by
    apply hf.adjOrEq
    change (cuAdjGraph 1 1).Adj (fun _ ↦ (i.1 : ℤ)) (fun _ ↦ (j.1 : ℤ))
    rw [cuAdjGraph_one_eq_intLatticeGraph, intLatticeGraph_adj, Fin.sum_univ_one,
      ← Int.natCast_natAbs]
    rcases pathGraph_adj.mp hij with h1 | h2 <;> omega
  map_zero' := by simpa using h0
  map_last' := by simpa using hm

/-- Existence of a `SimpleGraph.DigitalPath G m x y` is equivalent to existence of a
$(c_1, G)$-digitally continuous map $f : [0, m]_{\mathbb{Z}} \to V$ with $f(0) = x, f(m) = y$. -/
theorem exists_digitalPath_iff_exists_intInterval_map {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (x y : V) :
    Nonempty (DigitalPath G m x y) ↔
      ∃ f : intInterval 0 (m : ℤ) → V,
        ((cuAdjGraph 1 1).induce (intInterval 0 (m : ℤ))).IsDigitalContinuous G f ∧
        f ⟨fun _ ↦ 0, mem_intInterval.mpr ⟨le_rfl, Nat.cast_nonneg m⟩⟩ = x ∧
        f ⟨fun _ ↦ (m : ℤ), mem_intInterval.mpr ⟨Nat.cast_nonneg m, le_rfl⟩⟩ = y := by
  constructor
  · rintro ⟨p⟩
    refine ⟨digitalPathToIntIntervalMap p, (digitalPathToIntIntervalMap p).isDigitalContinuous,
      ?_, ?_⟩
    · rw [digitalPathToIntIntervalMap_apply]
      have hzero : (⟨((0 : ℤ)).toNat, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [hzero, p.apply_zero]
    · rw [digitalPathToIntIntervalMap_apply]
      have hlast : (⟨((m : ℤ)).toNat, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
      rw [hlast, p.apply_last]
  · rintro ⟨f, hf, h0, hm⟩; exact ⟨digitalPathOfIntIntervalMap f hf h0 hm⟩

/-- A digital path `p : DigitalPath G m x y` is a *digital arc* if its vertex map is injective. -/
def IsDigitalArc {V : Type*} (G : SimpleGraph V) {m : ℕ} {x y : V}
    (p : DigitalPath G m x y) : Prop := Function.Injective p

/-- Definitional unfolding of `IsDigitalArc`. -/
lemma isDigitalArc_def {V : Type*} (G : SimpleGraph V) {m : ℕ} {x y : V}
    (p : DigitalPath G m x y) : IsDigitalArc G p = Function.Injective p := rfl

/-- Logical characterization of `IsDigitalArc`. -/
@[simp, grind =]
lemma isDigitalArc_iff {V : Type*} {G : SimpleGraph V} {m : ℕ} {x y : V}
    {p : DigitalPath G m x y} : IsDigitalArc G p ↔ Function.Injective p := Iff.rfl

/-- Every simple graph path (`Walk.IsPath`) converts to a digital arc of the same length. -/
theorem isDigitalArc_toDigitalPath_of_isPath {V : Type*} {G : SimpleGraph V} {x y : V}
    {w : G.Walk x y} (hw : w.IsPath) : IsDigitalArc G w.toDigitalPath := by
  intro i j hij
  rw [Walk.toDigitalPath_apply, Walk.toDigitalPath_apply] at hij
  exact Fin.ext (hw.getVert_injOn (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) hij)

private def arcToWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} {x y : V} (p : DigitalPath G m x y),
      (∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)) → G.Walk x y
  | 0, _, _, p, _ => Walk.nil.copy rfl p.eq_of_length_zero
  | m + 1, _, _, p, hadj =>
      have hadj0 : G.Adj _ (p 1) := by
        have h0 := hadj 0
        rw [Fin.castSucc_zero, p.apply_zero, show (0 : Fin (m + 1)).succ = 1 from rfl] at h0
        exact h0
      Walk.cons hadj0 (arcToWalk p.tail fun i ↦ by
        simpa only [DigitalPath.tail_apply, Fin.succ_castSucc] using hadj i.succ)

private lemma arcToWalk_length {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} {x y : V} (p : DigitalPath G m x y)
      (hadj : ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)), (arcToWalk p hadj).length = m
  | 0, _, _, _, _ => by simp [arcToWalk]
  | _ + 1, _, _, p, hadj => by dsimp only [arcToWalk]; rw [Walk.length_cons, arcToWalk_length]

private lemma arcToWalk_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} {x y : V} (p : DigitalPath G m x y)
      (hadj : ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)) (i : Fin (m + 1)),
      (arcToWalk p hadj).getVert i.1 = p i
  | 0, _, _, p, _, i => by obtain rfl := Fin.eq_zero i; simp [arcToWalk]
  | _ + 1, _, _, p, hadj, i => by
      refine Fin.cases (by simp [arcToWalk]) (fun j ↦ ?_) i
      dsimp only [arcToWalk]
      rw [Fin.val_succ, Walk.getVert_cons_succ, arcToWalk_getVert, DigitalPath.tail_apply]

/-- Every digital arc of step length `m` arises from a simple graph path (`Walk.IsPath`) of
length `m` with the same vertex sequence. -/
theorem exists_isPath_of_isDigitalArc {V : Type*} {G : SimpleGraph V} {m : ℕ} {x y : V}
    {p : DigitalPath G m x y} (hp : IsDigitalArc G p) :
    ∃ w : G.Walk x y, w.IsPath ∧ w.length = m ∧ ∀ i : Fin (m + 1), w.getVert i.1 = p i := by
  have hadj : ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ) := fun i ↦ by
    have hp_step : (pathGraph (m + 1)).Adj i.castSucc i.succ :=
      pathGraph_adj.mpr (Or.inl (by simp [Fin.val_castSucc]))
    have hne : p i.castSucc ≠ p i.succ := fun hEq ↦
      absurd (congrArg Fin.val (hp hEq)) (by simp [Fin.val_castSucc])
    exact (adjOrEq_iff.mp (p.map_adjOrEq hp_step)).resolve_right hne
  let w := arcToWalk p hadj
  have hlen : w.length = m := arcToWalk_length p hadj
  have hget : ∀ i : Fin (m + 1), w.getVert i.1 = p i := arcToWalk_getVert p hadj
  refine ⟨w, Walk.isPath_iff_injective_get_support _ |>.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_,
    hlen, hget⟩
  have hi' : i < m + 1 := by simpa [Walk.length_support, hlen] using hi
  have hj' : j < m + 1 := by simpa [Walk.length_support, hlen] using hj
  simp only [List.get_eq_getElem, Walk.support_getElem_eq_getVert] at hij
  have hij_eq : i = j :=
    congrArg Fin.val (hp ((hget ⟨i, hi'⟩).symm.trans (hij.trans (hget ⟨j, hj'⟩))))
  exact Fin.ext hij_eq

end AdjacenciesAndBoundary

/-! ### 2. Digitally Continuous Functions and Metric Non-Expansion -/

section ContinuityAndMetricNonExpansion

private noncomputable def mapWalkAux {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} (hf : G₁.IsDigitalContinuous G₂ f) :
    ∀ {x y : V}, G₁.Walk x y → G₂.Walk (f x) (f y)
  | _, _, .nil => .nil
  | x, _, @Walk.cons _ _ _ y _ hadj q => by
      classical
      exact if hEq : f x = f y then (mapWalkAux hf q).copy hEq.symm rfl
      else Walk.cons ((adjOrEq_iff.mp (hf.adjOrEq hadj)).resolve_right hEq) (mapWalkAux hf q)

private lemma mapWalkAux_length_le {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} (hf : G₁.IsDigitalContinuous G₂ f) :
    ∀ {x y : V} (w : G₁.Walk x y), (mapWalkAux hf w).length ≤ w.length
  | _, _, .nil => le_rfl
  | _, _, @Walk.cons _ _ _ _ _ _ q => by
      dsimp only [mapWalkAux]; split_ifs with hEq
      · rw [Walk.length_copy]; exact (mapWalkAux_length_le hf q).trans (Nat.le_succ _)
      · rw [Walk.length_cons, Walk.length_cons]; exact Nat.succ_le_succ (mapWalkAux_length_le hf q)

private lemma mapWalkAux_getVert_of_length_eq {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {f : V → W} (hf : G₁.IsDigitalContinuous G₂ f) :
    ∀ {x y : V} (w : G₁.Walk x y), (mapWalkAux hf w).length = w.length →
      ∀ k ≤ w.length, (mapWalkAux hf w).getVert k = f (w.getVert k)
  | _, _, .nil, _, k, hk => by have hk0 := Nat.eq_zero_of_le_zero hk; subst hk0; rfl
  | _, _, @Walk.cons _ _ _ _ _ _ q, hlen, k, hk => by
      dsimp only [mapWalkAux] at hlen ⊢; split_ifs at hlen ⊢ with hEq
      · rw [Walk.length_copy, Walk.length_cons] at hlen
        have hle := mapWalkAux_length_le hf q; omega
      · rw [Walk.length_cons, Walk.length_cons] at hlen
        cases k with
        | zero => rfl
        | succ k' =>
          rw [Walk.getVert_cons_succ, Walk.getVert_cons_succ]
          exact mapWalkAux_getVert_of_length_eq hf q (Nat.succ.inj hlen) k'
            (Nat.le_of_succ_le_succ (by simpa only [Walk.length_cons] using hk))

/-- Every walk in `G₁` pushes forward along a digitally continuous map `f` to a walk in `G₂`
between the endpoint images of length at most the original walk length. -/
theorem IsDigitalContinuous.exists_walk_length_le {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {f : V → W} (hf : G₁.IsDigitalContinuous G₂ f) {x y : V}
    (w : G₁.Walk x y) : ∃ w' : G₂.Walk (f x) (f y), w'.length ≤ w.length :=
  ⟨mapWalkAux hf w, mapWalkAux_length_le hf w⟩

/-- Digitally continuous maps preserve vertex reachability. -/
theorem IsDigitalContinuous.reachable {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} (hf : G₁.IsDigitalContinuous G₂ f) {x y : V} (hxy : G₁.Reachable x y) :
    G₂.Reachable (f x) (f y) :=
  let ⟨w⟩ := hxy; ⟨mapWalkAux hf w⟩

/-- Digitally continuous maps are non-expanding with respect to `SimpleGraph.edist`. -/
theorem IsDigitalContinuous.edist_le {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} (hf : G₁.IsDigitalContinuous G₂ f) (x y : V) :
    G₂.edist (f x) (f y) ≤ G₁.edist x y :=
  le_iInf fun w ↦
    (G₂.edist_le (mapWalkAux hf w)).trans (Nat.cast_le.mpr (mapWalkAux_length_le hf w))

/-- If `x` and `y` are reachable in `G₁`, any digitally continuous map `f` from `G₁` to `G₂`
satisfies `G₂.dist (f x) (f y) ≤ G₁.dist x y`. -/
theorem Reachable.dist_le_of_isDigitalContinuous {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {f : V → W} {x y : V} (hxy : G₁.Reachable x y)
    (hf : G₁.IsDigitalContinuous G₂ f) : G₂.dist (f x) (f y) ≤ G₁.dist x y := by
  obtain ⟨w, hw⟩ := hxy.exists_walk_length_eq_dist
  exact (G₂.dist_le (mapWalkAux hf w)).trans ((mapWalkAux_length_le hf w).trans_eq hw)

/-- On a connected domain graph `G₁`, every digitally continuous map `f` into `G₂` is
non-expanding with respect to `SimpleGraph.dist`. -/
theorem IsDigitalContinuous.dist_le {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (hG₁ : G₁.Connected) {f : V → W} (hf : G₁.IsDigitalContinuous G₂ f) (x y : V) :
    G₂.dist (f x) (f y) ≤ G₁.dist x y :=
  Reachable.dist_le_of_isDigitalContinuous (hG₁ x y) hf

/-- Bundled `SimpleGraph.DigitalMap` version of extended-distance non-expansion. -/
theorem DigitalMap.edist_le {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : DigitalMap G₁ G₂) (x y : V) : G₂.edist (f x) (f y) ≤ G₁.edist x y :=
  IsDigitalContinuous.edist_le f.isDigitalContinuous x y

/-- Bundled `SimpleGraph.DigitalMap` version of shortest-path distance non-expansion on a
connected domain graph `G₁`. -/
theorem DigitalMap.dist_le {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (hG₁ : G₁.Connected) (f : DigitalMap G₁ G₂) (x y : V) : G₂.dist (f x) (f y) ≤ G₁.dist x y :=
  IsDigitalContinuous.dist_le hG₁ f.isDigitalContinuous x y

end ContinuityAndMetricNonExpansion

/-! ### 3. Shortest-Arc Metric, Closed Metric Balls, Diameter, and Simple Closed Curves -/

section MetricBallsDiameterAndCycles

/-- Every `SimpleGraph.DigitalPath G m x y` yields an upper bound `G.dist x y ≤ m`. -/
theorem dist_le_of_digitalPath {V : Type*} {G : SimpleGraph V} {m : ℕ} {x y : V}
    (p : DigitalPath G m x y) : G.dist x y ≤ m :=
  (G.dist_le p.toWalk).trans p.length_toWalk_le

/-- Every digital arc of step length `m` from `x` to `y` bounds `G.dist x y` above by `m`. -/
theorem dist_le_of_isDigitalArc {V : Type*} {G : SimpleGraph V} {m : ℕ} {x y : V}
    {p : DigitalPath G m x y} (hp : IsDigitalArc G p) : G.dist x y ≤ m := by
  obtain ⟨w, _, hlen, _⟩ := exists_isPath_of_isDigitalArc hp
  exact (G.dist_le w).trans_eq hlen

private lemma isDigitalArc_cast_length {V : Type*} {G : SimpleGraph V} {m₁ m₂ : ℕ} {x y : V}
    (hm : m₁ = m₂) {p : DigitalPath G m₁ x y} (hp : IsDigitalArc G p) :
    IsDigitalArc G (hm ▸ p) := by subst hm; exact hp

/-- In a connected simple graph `G`, there exists a digital arc from `x` to `y` of step length
equal to `G.dist x y`. -/
theorem exists_isDigitalArc_dist {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (x y : V) :
    ∃ p : DigitalPath G (G.dist x y) x y, IsDigitalArc G p := by
  obtain ⟨w, hw_path, hw_len⟩ := hG.exists_path_of_dist x y
  exact ⟨hw_len ▸ w.toDigitalPath,
    isDigitalArc_cast_length hw_len (isDigitalArc_toDigitalPath_of_isPath hw_path)⟩

/-- Equivalence of `SimpleGraph.dist` on a connected graph `G` with the shortest-arc metric. -/
theorem dist_eq_sInf_isDigitalArc {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (x y : V) :
    G.dist x y = sInf {m : ℕ | ∃ p : DigitalPath G m x y, IsDigitalArc G p} :=
  le_antisymm
    (le_csInf ⟨G.dist x y, exists_isDigitalArc_dist hG x y⟩ fun _ ⟨_, hp⟩ ↦
      dist_le_of_isDigitalArc hp)
    (Nat.sInf_le (exists_isDigitalArc_dist hG x y))

/-- On a connected graph `G`, membership in `G.metricBall x m` ($N^*(x, m)$) is equivalent to
`G.dist x y ≤ m`. -/
theorem mem_metricBall_iff_dist_le {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {x y : V} {m : ℕ} : y ∈ G.metricBall x m ↔ G.dist x y ≤ m := by
  rw [mem_metricBall_iff, ← (hG x y).coe_dist_eq_edist, Nat.cast_le]

/-- The closed radius-$1$ metric ball $N^*(x, 1)$ coincides with $N^*(x)$
(`G.closedNeighborSet x`) on every simple graph. -/
theorem metricBall_one_eq_closedNeighborSet {V : Type*} (G : SimpleGraph V) (x : V) :
    G.metricBall x 1 = G.closedNeighborSet x := by
  ext y; rw [mem_metricBall_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq, mem_closedNeighborSet]
  exact ⟨fun h ↦ h.elim Or.inr (fun hxy ↦ Or.inl hxy.symm),
    fun h ↦ h.elim (fun hyx ↦ Or.inr hyx.symm) Or.inl⟩

/-- On a finite connected simple graph `G`, every pairwise distance is bounded above by `G.diam`. -/
theorem dist_le_diam_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (x y : V) : G.dist x y ≤ G.diam := by
  have _ : Nonempty V := hG.nonempty
  exact G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hG)

/-- On a finite connected simple graph `G`, there exist vertices `x, y : V` achieving `G.diam`
with finite extended diameter `(G.dist x y : ℕ∞) = G.ediam`. -/
theorem exists_dist_eq_diam_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ x y : V, G.dist x y = G.diam ∧ (G.dist x y : ℕ∞) = G.ediam := by
  have _ : Nonempty V := hG.nonempty
  obtain ⟨x, y, hxy⟩ := G.exists_edist_eq_ediam_of_finite
  have hcast : (G.dist x y : ℕ∞) = G.ediam := ((hG x y).coe_dist_eq_edist).trans hxy
  exact ⟨x, y, by rw [SimpleGraph.diam, ← hcast, ENat.toNat_natCast], hcast⟩

/-- On a finite connected simple graph `G`, `G.diam ≤ k` iff every pairwise distance is `≤ k`. -/
theorem diam_le_iff_forall_dist_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} : G.diam ≤ k ↔ ∀ x y : V, G.dist x y ≤ k := by
  refine ⟨fun hk x y ↦ (dist_le_diam_of_connected hG x y).trans hk, fun hall ↦ ?_⟩
  obtain ⟨x, y, hd, _⟩ := exists_dist_eq_diam_of_connected hG
  exact hd ▸ hall x y

private def cyclePosWalk {m : ℕ} :
    ∀ (u : Fin (m + 2)) (k : ℕ), (cycleGraph (m + 2)).Walk u (u + (k : Fin (m + 2)))
  | _, 0 => Walk.nil.copy rfl (by simp)
  | u, k + 1 =>
      have hadj : (cycleGraph (m + 2)).Adj u (u + 1) :=
        cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left u 1))
      (Walk.cons hadj (cyclePosWalk (u + 1) k)).copy rfl (by push_cast; ring)

private lemma cyclePosWalk_length {m : ℕ} :
    ∀ (u : Fin (m + 2)) (k : ℕ), (cyclePosWalk u k).length = k
  | _, 0 => by simp [cyclePosWalk]
  | u, k + 1 => by
      dsimp only [cyclePosWalk]
      rw [Walk.length_copy, Walk.length_cons, cyclePosWalk_length (u + 1) k]

private lemma cyclePosWalk_getVert {m : ℕ} :
    ∀ (u : Fin (m + 2)) (k r : ℕ), r ≤ k →
      (cyclePosWalk u k).getVert r = u + (r : Fin (m + 2))
  | _, 0, r, hr => by have hr0 := Nat.eq_zero_of_le_zero hr; subst hr0; simp [cyclePosWalk]
  | _, _ + 1, 0, _ => by simp [cyclePosWalk]
  | u, k + 1, r + 1, hr => by
      simp only [cyclePosWalk, Walk.getVert_copy, Walk.getVert_cons_succ,
        cyclePosWalk_getVert (u + 1) k r (Nat.le_of_succ_le_succ hr)]
      push_cast; ring

private def cycleCwWalk {m : ℕ} (i j : Fin (m + 2)) : (cycleGraph (m + 2)).Walk i j :=
  (cyclePosWalk i (j - i).val).copy rfl (by rw [Fin.cast_val_eq_self, add_sub_cancel])

private lemma cycleCwWalk_length {m : ℕ} (i j : Fin (m + 2)) :
    (cycleCwWalk i j).length = (j - i).val := by simp [cycleCwWalk, cyclePosWalk_length]

private lemma cycleCwWalk_getVert {m : ℕ} (i j : Fin (m + 2)) {r : ℕ} (hr : r ≤ (j - i).val) :
    (cycleCwWalk i j).getVert r = i + (r : Fin (m + 2)) := by
  simp [cycleCwWalk, cyclePosWalk_getVert i (j - i).val r hr]

private lemma fin_val_one_mod {m : ℕ} : (1 : Fin (m + 3)).val = 1 :=
  Nat.mod_eq_of_lt (by omega : 1 < m + 3)

private lemma fin_add_one_dvd {m : ℕ} (u : Fin (m + 3)) :
    ((m + 3 : ℕ) : ℤ) ∣ (((u.val : ℤ) + 1) - ((u + 1).val : ℤ)) := by
  have hadd : (u + 1).val = (u.val + 1) % (m + 3) := by rw [Fin.val_add, fin_val_one_mod]
  by_cases hlt : u.val + 1 < m + 3
  · rw [hadd, Nat.mod_eq_of_lt hlt]; exact ⟨0, by omega⟩
  · rw [hadd, show u.val + 1 = m + 3 by omega, Nat.mod_self]; exact ⟨1, by omega⟩

private lemma fin_sub_one_dvd {m : ℕ} (u : Fin (m + 3)) :
    ((m + 3 : ℕ) : ℤ) ∣ (((u.val : ℤ) - 1) - ((u - 1).val : ℤ)) := by
  obtain ⟨q, hq⟩ := fin_add_one_dvd (u - 1)
  rw [sub_add_cancel] at hq; exact ⟨-q, by linear_combination -hq⟩

private def cycleWalkDisp {m : ℕ} :
    ∀ {u v : Fin (m + 3)}, (cycleGraph (m + 3)).Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, @Walk.cons _ _ _ v _ _ q =>
      (if v = u + 1 then (1 : ℤ) else -1) + cycleWalkDisp q

private lemma abs_cycleWalkDisp_le {m : ℕ} :
    ∀ {u v : Fin (m + 3)} (w : (cycleGraph (m + 3)).Walk u v), |cycleWalkDisp w| ≤ (w.length : ℤ)
  | _, _, .nil => by simp [cycleWalkDisp]
  | _, _, @Walk.cons _ _ _ _ _ _ q => by
      dsimp only [cycleWalkDisp]; rw [Walk.length_cons, Nat.cast_succ]
      have h1 := le_of_max_le_left (abs_cycleWalkDisp_le q)
      have h2 := neg_le_of_abs_le (abs_cycleWalkDisp_le q)
      split_ifs <;> rw [abs_le] <;> constructor <;> omega

private lemma cycleWalkDisp_dvd {m : ℕ} :
    ∀ {u v : Fin (m + 3)} (w : (cycleGraph (m + 3)).Walk u v),
      ((m + 3 : ℕ) : ℤ) ∣ ((u.val : ℤ) + cycleWalkDisp w - (v.val : ℤ))
  | _, _, .nil => by simp [cycleWalkDisp]
  | u, _, @Walk.cons _ _ _ v _ hadj q => by
      dsimp only [cycleWalkDisp]; have ih := cycleWalkDisp_dvd q
      split_ifs with hv
      · subst hv; convert dvd_add (fin_add_one_dvd u) ih using 1; ring
      · have hv' : v = u - 1 := by
          rcases cycleGraph_adj.mp hadj with h1 | h2
          · linear_combination -h1
          · exact False.elim (hv (eq_add_of_sub_eq' h2))
        subst hv'; convert dvd_add (fin_sub_one_dvd u) ih using 1; ring

private lemma cycleWalkDisp_pos_getVert {m : ℕ} :
    ∀ {u v : Fin (m + 3)} (w : (cycleGraph (m + 3)).Walk u v),
      cycleWalkDisp w = (w.length : ℤ) → ∀ r ≤ w.length, w.getVert r = u + (r : Fin (m + 3))
  | _, _, .nil, _, r, hr => by have hr0 := Nat.eq_zero_of_le_zero hr; subst hr0; simp
  | u, _, @Walk.cons _ _ _ v _ _ q, hdisp, r, hr => by
      dsimp only [cycleWalkDisp] at hdisp; rw [Walk.length_cons, Nat.cast_succ] at hdisp
      have hle_q := le_of_max_le_left (abs_cycleWalkDisp_le q)
      have hv : v = u + 1 := by by_contra hne; simp only [hne, ↓reduceIte] at hdisp; omega
      simp only [hv, ↓reduceIte] at hdisp
      cases r with
      | zero => simp
      | succ r' =>
        rw [Walk.getVert_cons_succ,
          cycleWalkDisp_pos_getVert q (by omega) r'
            (Nat.le_of_succ_le_succ (by simpa only [Walk.length_cons] using hr)), hv]
        push_cast; ring

private lemma fin_sub_val_add_rev {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    (j - i).val + (i - j).val = n := by
  by_cases hle : i.val ≤ j.val
  · rw [Fin.sub_val_of_le hle, Fin.coe_sub_iff_lt.mpr (lt_of_le_of_ne hle hne)]; omega
  · rw [Fin.coe_sub_iff_lt.mpr (by omega : j.val < i.val), Fin.sub_val_of_le (by omega)]; omega

private lemma fin_sub_val_dvd {n : ℕ} (i j : Fin n) :
    (n : ℤ) ∣ (((j.val : ℤ) - (i.val : ℤ)) - ((j - i).val : ℤ)) := by
  by_cases hle : i.val ≤ j.val
  · rw [Fin.sub_val_of_le hle]; exact ⟨0, by omega⟩
  · rw [Fin.coe_sub_iff_lt.mpr (by omega : j.val < i.val)]; exact ⟨-1, by omega⟩

private lemma cycleWalk_length_ge_min {m : ℕ} {i j : Fin (m + 3)}
    (w : (cycleGraph (m + 3)).Walk i j) : min (j - i).val (i - j).val ≤ w.length := by
  by_cases hij : i = j
  · subst hij; simp
  · obtain ⟨q₁, hq₁⟩ := cycleWalkDisp_dvd w
    obtain ⟨q₂, hq₂⟩ := fin_sub_val_dvd i j
    have hsum := fin_sub_val_add_rev hij
    have habs := abs_cycleWalkDisp_le w
    have hd : cycleWalkDisp w - ((j - i).val : ℤ) = ((m + 3 : ℕ) : ℤ) * (q₁ + q₂) := by
      linear_combination hq₁ + hq₂
    set k := q₁ + q₂
    by_cases hk : 0 ≤ k
    · have hnonneg : 0 ≤ ((m + 3 : ℕ) : ℤ) * k := mul_nonneg (by omega) hk
      have hlen : ((j - i).val : ℤ) ≤ (w.length : ℤ) :=
        (by omega : ((j - i).val : ℤ) ≤ cycleWalkDisp w).trans (le_of_max_le_left habs)
      exact (Nat.min_le_left _ _).trans (Int.ofNat_le.mp hlen)
    · have hnonpos : ((m + 3 : ℕ) : ℤ) * (k + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have hexp : ((m + 3 : ℕ) : ℤ) * k = ((m + 3 : ℕ) : ℤ) * (k + 1) - ((m + 3 : ℕ) : ℤ) := by
        ring
      have h1 := neg_le_of_abs_le habs
      exact (Nat.min_le_right _ _).trans (Int.ofNat_le.mp (by omega : ((i - j).val : ℤ) ≤ w.length))

/-- Exact shortest-path distance formula on `SimpleGraph.cycleGraph n` for all `n : ℕ` and
vertices `i, j : Fin n`. -/
theorem cycleGraph_dist_eq {n : ℕ} (i j : Fin n) :
    (cycleGraph n).dist i j = min (j - i).val (i - j).val := by
  match n with
  | 0 => exact i.elim0
  | 1 => have hij := Subsingleton.elim i j; subst hij; simp
  | 2 =>
      fin_cases i <;> fin_cases j
      · simp
      · change (cycleGraph 2).dist 0 1 = min 1 1; rw [Nat.min_self, dist_eq_one_iff_adj]; decide
      · change (cycleGraph 2).dist 1 0 = min 1 1; rw [Nat.min_self, dist_eq_one_iff_adj]; decide
      · simp
  | m + 3 =>
      have hccw : ((cycleCwWalk j i).reverse).length = (i - j).val := by
        rw [Walk.length_reverse, cycleCwWalk_length]
      refine le_antisymm (le_min
        (((cycleGraph (m + 3)).dist_le (cycleCwWalk i j)).trans_eq (cycleCwWalk_length i j))
        (((cycleGraph (m + 3)).dist_le (cycleCwWalk j i).reverse).trans_eq hccw)) ?_
      obtain ⟨w, hw⟩ := (connected_cycleGraph_add_one (n := m + 2)).exists_walk_length_eq_dist i j
      exact (cycleWalk_length_ge_min w).trans_eq hw

/-- The metric geodesic interval between `i` and `j` on `SimpleGraph.cycleGraph n`. When
`2 * (cycleGraph n).dist i j < n`, this set equals the vertex support of the unique shortest arc
between `i` and `j`. -/
def cycleShortestArcSet (n : ℕ) (i j : Fin n) : Set (Fin n) :=
  {z : Fin n | (cycleGraph n).dist i z + (cycleGraph n).dist z j = (cycleGraph n).dist i j}

/-- Definitional unfolding of `cycleShortestArcSet`. -/
lemma cycleShortestArcSet_def (n : ℕ) (i j : Fin n) :
    cycleShortestArcSet n i j =
      {z : Fin n |
        (cycleGraph n).dist i z + (cycleGraph n).dist z j = (cycleGraph n).dist i j} := rfl

/-- Membership characterization for `cycleShortestArcSet`. -/
@[simp, grind =]
lemma mem_cycleShortestArcSet_iff {n : ℕ} {i j z : Fin n} :
    z ∈ cycleShortestArcSet n i j ↔
      (cycleGraph n).dist i z + (cycleGraph n).dist z j = (cycleGraph n).dist i j := Iff.rfl

/-- Symmetry of `cycleShortestArcSet` in its endpoints. -/
lemma cycleShortestArcSet_comm (n : ℕ) (i j : Fin n) :
    cycleShortestArcSet n i j = cycleShortestArcSet n j i := by
  ext z; simp only [mem_cycleShortestArcSet_iff, dist_comm, add_comm]

/-- The starting vertex `i` belongs to `cycleShortestArcSet n i j`. -/
lemma left_mem_cycleShortestArcSet (n : ℕ) (i j : Fin n) : i ∈ cycleShortestArcSet n i j := by simp

/-- The ending vertex `j` belongs to `cycleShortestArcSet n i j`. -/
lemma right_mem_cycleShortestArcSet (n : ℕ) (i j : Fin n) : j ∈ cycleShortestArcSet n i j := by simp

/-- When `2 * (j - i).val < n`, membership in `cycleShortestArcSet n i j` is equivalent to
`(z - i).val ≤ (j - i).val`. -/
theorem mem_cycleShortestArcSet_iff_sub_le {n : ℕ} {i j z : Fin n}
    (h : 2 * (j - i).val < n) :
    z ∈ cycleShortestArcSet n i j ↔ (z - i).val ≤ (j - i).val := by
  have _ : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
  rw [mem_cycleShortestArcSet_iff, cycleGraph_dist_eq i z, cycleGraph_dist_eq z j,
    cycleGraph_dist_eq i j]
  have hd_ij : min (j - i).val (i - j).val = (j - i).val := by
    by_cases hij : i = j
    · subst hij; simp
    · have hsum := fin_sub_val_add_rev hij; omega
  rw [hd_ij]
  constructor
  · intro hsum_eq
    by_cases hiz : (z - i).val ≤ (i - z).val
    · rw [min_eq_left hiz] at hsum_eq; omega
    · exfalso
      have hrev_iz := fin_sub_val_add_rev (fun hEq : i = z ↦ by subst hEq; omega)
      by_cases hzj : z = j
      · subst hzj; omega
      · have hrev_zj := fin_sub_val_add_rev hzj
        have hjz_eq : j - z = (j - i) - (z - i) := by ring
        have hjz_val : (j - z).val = n + (j - i).val - (z - i).val := by
          rw [hjz_eq, Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]
        omega
  · intro hle
    have hd_iz : min (z - i).val (i - z).val = (z - i).val := by
      by_cases hiz : i = z
      · subst hiz; simp
      · have hrev := fin_sub_val_add_rev hiz; omega
    have hjz_eq : j - z = (j - i) - (z - i) := by ring
    have hjz_val : (j - z).val = (j - i).val - (z - i).val := by
      rw [hjz_eq, Fin.sub_val_of_le (Fin.le_def.mpr hle)]
    have hd_zj : min (j - z).val (z - j).val = (j - i).val - (z - i).val := by
      by_cases hzj : z = j
      · subst hzj; simp
      · have hrev := fin_sub_val_add_rev hzj; omega
    omega

private lemma unique_cw_walk_cycleGraph {m : ℕ} {i j : Fin (m + 3)}
    (h : 2 * (j - i).val < m + 3) (q : (cycleGraph (m + 3)).Walk i j)
    (hq : q.length ≤ (cycleCwWalk i j).length) : q = cycleCwWalk i j := by
  rw [cycleCwWalk_length] at hq
  obtain ⟨k₁, hk₁⟩ := cycleWalkDisp_dvd q
  obtain ⟨k₂, hk₂⟩ := fin_sub_val_dvd i j
  have habs := abs_cycleWalkDisp_le q
  have hd : cycleWalkDisp q - ((j - i).val : ℤ) = ((m + 3 : ℕ) : ℤ) * (k₁ + k₂) := by
    linear_combination hk₁ + hk₂
  have hk0 : k₁ + k₂ = 0 := by
    by_contra hne0
    have hle1 := le_of_max_le_left habs
    have hge1 := neg_le_of_abs_le habs
    by_cases hpos : 1 ≤ k₁ + k₂
    · have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ (m + 3 : ℕ)) hpos; omega
    · have hmul := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ (m + 3 : ℕ))
        (by omega : 1 ≤ -(k₁ + k₂))
      rw [mul_neg] at hmul; omega
  have hdisp_eq : cycleWalkDisp q = ((j - i).val : ℤ) := by
    rw [hk0, mul_zero] at hd; omega
  have hq_len : q.length = (j - i).val := by have := le_of_max_le_left habs; omega
  apply Walk.support_injective
  refine List.ext_getElem (by simp [hq_len, cycleCwWalk_length]) fun r hr₁ _ ↦ ?_
  rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
  have hr : r ≤ q.length := Nat.lt_succ_iff.mp (by simpa [Walk.length_support] using hr₁)
  rw [cycleWalkDisp_pos_getVert q (hdisp_eq.trans (by rw [hq_len])) r hr,
    cycleCwWalk_getVert i j (hq_len ▸ hr)]

/-- Whenever `2 * (cycleGraph n).dist i j < n`, there is a unique shortest walk `p` in
`cycleGraph n` from `i` to `j`, `p` is a simple path (`Walk.IsPath`), and its vertex support
coincides with `cycleShortestArcSet n i j`. -/
theorem exists_unique_shortest_walk_cycleGraph {n : ℕ} {i j : Fin n}
    (h : 2 * (cycleGraph n).dist i j < n) :
    ∃ p : (cycleGraph n).Walk i j,
      p.length = (cycleGraph n).dist i j ∧ p.IsPath ∧
      (∀ q : (cycleGraph n).Walk i j, q.length ≤ p.length → q = p) ∧
      {z : Fin n | z ∈ p.support} = cycleShortestArcSet n i j := by
  match n with
  | 0 => exact i.elim0
  | 1 =>
      obtain rfl := Subsingleton.elim i j
      refine ⟨Walk.nil, by simp, Walk.IsPath.nil, fun q hq ↦ by cases q <;> simp_all, ?_⟩
      ext z; obtain rfl := Subsingleton.elim z i; simp
  | 2 =>
      rw [cycleGraph_dist_eq] at h
      obtain rfl : i = j := by fin_cases i <;> fin_cases j <;> simp_all
      refine ⟨Walk.nil, by simp, Walk.IsPath.nil, fun q hq ↦ by cases q <;> simp_all, ?_⟩
      · ext z
        simp only [Set.mem_ofPred_eq, Walk.support_nil, List.mem_singleton,
          mem_cycleShortestArcSet_iff, SimpleGraph.dist_self]
        fin_cases i <;> fin_cases z <;> simp [cycleGraph_dist_eq]
  | m + 3 =>
      have hconn : (cycleGraph (m + 3)).Connected := connected_cycleGraph_add_one (n := m + 2)
      have huniq_support : ∀ (p : (cycleGraph (m + 3)).Walk i j),
          p.length = (cycleGraph (m + 3)).dist i j →
          (∀ q : (cycleGraph (m + 3)).Walk i j, q.length ≤ p.length → q = p) →
          {z : Fin (m + 3) | z ∈ p.support} = cycleShortestArcSet (m + 3) i j := by
        intro p hp huniq; ext z; simp only [Set.mem_ofPred_eq, mem_cycleShortestArcSet_iff]
        constructor
        · intro hz
          have hlen_sum : (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
            rw [← Walk.length_append, Walk.take_spec p hz]
          have h1 := (cycleGraph (m + 3)).dist_le (p.takeUntil z hz)
          have h2 := (cycleGraph (m + 3)).dist_le (p.dropUntil z hz)
          have h3 := hconn.dist_triangle (u := i) (v := z) (w := j); omega
        · intro hdist_sum
          obtain ⟨q₁, hq₁⟩ := hconn.exists_walk_length_eq_dist i z
          obtain ⟨q₂, hq₂⟩ := hconn.exists_walk_length_eq_dist z j
          have hq_eq : q₁.append q₂ = p :=
            huniq _ (by rw [Walk.length_append, hq₁, hq₂, hdist_sum, hp])
          rw [← hq_eq]
          exact Walk.support_subset_support_append_right q₁ q₂ (Walk.start_mem_support q₂)
      rw [cycleGraph_dist_eq] at h
      by_cases hcw : (j - i).val ≤ (i - j).val
      · rw [min_eq_left hcw] at h
        have hp_len : (cycleCwWalk i j).length = (cycleGraph (m + 3)).dist i j := by
          rw [cycleCwWalk_length, cycleGraph_dist_eq, min_eq_left hcw]
        have huniq := unique_cw_walk_cycleGraph h
        exact ⟨cycleCwWalk i j, hp_len, (cycleCwWalk i j).isPath_of_length_eq_dist hp_len, huniq,
          huniq_support _ hp_len huniq⟩
      · have hle_rev : (i - j).val ≤ (j - i).val := by omega
        rw [min_eq_right hle_rev] at h
        let p := (cycleCwWalk j i).reverse
        have hp_len : p.length = (cycleGraph (m + 3)).dist i j := by
          rw [Walk.length_reverse, cycleCwWalk_length, cycleGraph_dist_eq, min_eq_right hle_rev]
        have huniq : ∀ q : (cycleGraph (m + 3)).Walk i j, q.length ≤ p.length → q = p := by
          intro q hq
          have hrev := unique_cw_walk_cycleGraph h q.reverse
            (by simpa [p, Walk.length_reverse] using hq)
          simpa [p] using congrArg Walk.reverse hrev
        exact ⟨p, hp_len, p.isPath_of_length_eq_dist hp_len, huniq,
          huniq_support p hp_len huniq⟩

end MetricBallsDiameterAndCycles

/-! ### 4. Freezing Sets, Unique Shortest Paths, Box Corners, and Cycle Triples -/

section FreezingSets

/-- A subset $A \subseteq V$ is a *freezing set* for $G$ if every digitally continuous self-map
$f : V \to V$ of $G$ fixing $A$ pointwise equals `id`. -/
def IsFreezingSet {V : Type*} (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ f : V → V, G.IsDigitalContinuous G f → (∀ a ∈ A, f a = a) → f = id

/-- Definitional unfolding of `IsFreezingSet`. -/
lemma isFreezingSet_def {V : Type*} (G : SimpleGraph V) (A : Set V) :
    IsFreezingSet G A =
      (∀ f : V → V, G.IsDigitalContinuous G f → (∀ a ∈ A, f a = a) → f = id) := rfl

/-- Logical characterization of `IsFreezingSet`. -/
@[simp, grind =]
lemma isFreezingSet_iff {V : Type*} {G : SimpleGraph V} {A : Set V} :
    IsFreezingSet G A ↔
      ∀ f : V → V, G.IsDigitalContinuous G f → (∀ a ∈ A, f a = a) → f = id := Iff.rfl

/-- Characterization of `IsFreezingSet` in terms of bundled `SimpleGraph.DigitalMap`
endomorphisms. -/
theorem isFreezingSet_iff_digitalMap {V : Type*} {G : SimpleGraph V} {A : Set V} :
    IsFreezingSet G A ↔ ∀ f : DigitalMap G G, (∀ a ∈ A, f a = a) → f = DigitalMap.id G :=
  ⟨fun hA f hfix ↦ DigitalMap.ext (congrFun (hA f f.isDigitalContinuous hfix)),
    fun hA f hf hfix ↦ congrArg DFunLike.coe (hA ⟨f, fun hadj ↦ hf.adjOrEq hadj⟩ hfix)⟩

/-- The full vertex set `Set.univ` is always a freezing set. -/
lemma isFreezingSet_univ {V : Type*} (G : SimpleGraph V) : IsFreezingSet G Set.univ :=
  fun _ _ hfix ↦ funext fun x ↦ hfix x (Set.mem_univ x)

/-- Supersets of freezing sets are freezing sets. -/
theorem IsFreezingSet.mono {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hA : IsFreezingSet G A) (hAB : A ⊆ B) : IsFreezingSet G B :=
  fun f hf hfix ↦ hA f hf fun a ha ↦ hfix a (hAB ha)

/-- The empty set is a freezing set for `G` if and only if `V` has at most one vertex. -/
theorem isFreezingSet_empty_iff_subsingleton {V : Type*} (G : SimpleGraph V) :
    IsFreezingSet G ∅ ↔ Subsingleton V :=
  ⟨fun hempty ↦ ⟨fun x y ↦ (congrFun (hempty (fun _ ↦ y) (G.isDigitalContinuous_const G y)
    (fun _ ha ↦ False.elim ha)) x).symm⟩,
    fun _ _ _ _ ↦ funext fun x ↦ Subsingleton.elim _ x⟩

/-- Graph isomorphisms transport freezing sets. -/
theorem Iso.isFreezingSet_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (A : Set V) : IsFreezingSet H (e '' A) ↔ IsFreezingSet G A := by
  constructor
  · intro hH f hf hfix
    let g : W → W := e ∘ f ∘ e.symm
    have hg := e.isDigitalIso.2.1.comp (hf.comp e.symm.isDigitalIso.2.1)
    have hg_id := hH g hg (by rintro _ ⟨a, ha, rfl⟩; simp [g, hfix a ha])
    ext x; have hx := congrFun hg_id (e x)
    simp only [g, Function.comp_apply, RelIso.symm_apply_apply, id_eq] at hx
    exact e.injective hx
  · intro hG g hg hfix
    let f : V → V := e.symm ∘ g ∘ e
    have hf := e.symm.isDigitalIso.2.1.comp (hg.comp e.isDigitalIso.2.1)
    have hf_id := hG f hf (fun a ha ↦ by simp [f, hfix (e a) ⟨a, ha, rfl⟩])
    ext y; have hy := congrFun hf_id (e.symm y)
    simp only [f, Function.comp_apply, RelIso.apply_symm_apply, id_eq] at hy
    exact e.symm.injective hy

/-- A subset $A \subseteq V$ is a *minimal freezing set* for $G$ if $A$ is a freezing set and no
proper subset $B \subsetneq A$ is a freezing set for $G$. -/
def IsMinimalFreezingSet {V : Type*} (G : SimpleGraph V) (A : Set V) : Prop :=
  IsFreezingSet G A ∧ ∀ B : Set V, B ⊂ A → ¬ IsFreezingSet G B

/-- Definitional unfolding of `IsMinimalFreezingSet`. -/
lemma isMinimalFreezingSet_def {V : Type*} (G : SimpleGraph V) (A : Set V) :
    IsMinimalFreezingSet G A =
      (IsFreezingSet G A ∧ ∀ B : Set V, B ⊂ A → ¬ IsFreezingSet G B) := rfl

/-- Logical characterization of `IsMinimalFreezingSet`. -/
@[simp, grind =]
lemma isMinimalFreezingSet_iff {V : Type*} {G : SimpleGraph V} {A : Set V} :
    IsMinimalFreezingSet G A ↔
      IsFreezingSet G A ∧ ∀ B : Set V, B ⊂ A → ¬ IsFreezingSet G B := Iff.rfl

/-- A freezing set `A` is minimal iff removing any single element `a ∈ A` destroys freezing. -/
theorem isMinimalFreezingSet_iff_erase {V : Type*} {G : SimpleGraph V} {A : Set V} :
    IsMinimalFreezingSet G A ↔
      IsFreezingSet G A ∧ ∀ a ∈ A, ¬ IsFreezingSet G (A \ {a}) := by
  refine ⟨fun ⟨hA, hmin⟩ ↦ ⟨hA, fun a ha ↦
    hmin (A \ {a}) ⟨Set.sdiff_subset, fun hsub ↦ (hsub ha).2 rfl⟩⟩,
    fun ⟨hA, herase⟩ ↦ ⟨hA, fun B hBA hB ↦ ?_⟩⟩
  obtain ⟨a, haA, haB⟩ := Set.exists_of_ssubset hBA
  exact herase a haA (hB.mono fun x hx ↦ ⟨hBA.1 hx, fun hxa ↦ haB (hxa ▸ hx)⟩)

/-- Graph isomorphisms transport minimal freezing sets. -/
theorem Iso.isMinimalFreezingSet_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (A : Set V) : IsMinimalFreezingSet H (e '' A) ↔ IsMinimalFreezingSet G A := by
  rw [isMinimalFreezingSet_iff_erase, isMinimalFreezingSet_iff_erase,
    Iso.isFreezingSet_image_iff e A]
  refine and_congr_right fun _ ↦ ⟨fun h a ha ↦ ?_, fun h b ⟨a, ha, hba⟩ ↦ ?_⟩
  · have hEq : e '' (A \ {a}) = (e '' A) \ {e a} :=
      (Set.image_sdiff e.injective A {a}).trans (by rw [Set.image_singleton])
    rw [← Iso.isFreezingSet_image_iff e (A \ {a}), hEq]; exact h (e a) ⟨a, ha, rfl⟩
  · subst hba
    have hEq : (e '' A) \ {e a} = e '' (A \ {a}) :=
      ((Set.image_sdiff e.injective A {a}).trans (by rw [Set.image_singleton])).symm
    rw [hEq, Iso.isFreezingSet_image_iff e (A \ {a})]; exact h a ha

/-- If a digitally continuous self-map `f` of `G` fixes `x` and `x'`, and `p` is the unique walk
in `G` from `x` to `x'` of length at most `p.length`, then `f` fixes every vertex in `p.support`. -/
theorem fixed_on_unique_shortest_walk {V : Type*} {G : SimpleGraph V} {f : V → V}
    (hf : G.IsDigitalContinuous G f) {x x' : V} (hx : f x = x) (hx' : f x' = x')
    {p : G.Walk x x'} (huniq : ∀ q : G.Walk x x', q.length ≤ p.length → q = p) :
    ∀ z ∈ p.support, f z = z := by
  let q : G.Walk x x' := (mapWalkAux hf p).copy hx hx'
  have hqp : q = p := huniq q ((Walk.length_copy _ _ _).trans_le (mapWalkAux_length_le hf p))
  have hlen_eq : (mapWalkAux hf p).length = p.length :=
    (Walk.length_copy _ _ _).symm.trans (congrArg Walk.length hqp)
  intro z hz
  obtain ⟨k, hget_z, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hget_q : q.getVert k = (mapWalkAux hf p).getVert k := by simp [q]
  rw [← hget_z, ← mapWalkAux_getVert_of_length_eq hf p hlen_eq k hk, ← hget_q, hqp]

/-- Digital-path formulation of fixation along a unique shortest path. -/
theorem fixed_on_unique_shortest_digitalPath {V : Type*} {G : SimpleGraph V} {f : V → V}
    (hf : G.IsDigitalContinuous G f) {x x' : V} (hx : f x = x) (hx' : f x' = x')
    {p : DigitalPath G (G.dist x x') x x'}
    (huniq : ∀ q : DigitalPath G (G.dist x x') x x', q = p) :
    ∀ i : Fin (G.dist x x' + 1), f (p i) = p i := by
  let F : DigitalMap G G := ⟨f, fun hadj ↦ hf.adjOrEq hadj⟩
  let q : DigitalPath G (G.dist x x') x x' :=
    ⟨fun i ↦ f (p i), fun hij ↦ (p.map F).map_adjOrEq hij, by simp [hx], by simp [hx']⟩
  exact fun i ↦ congrArg (fun r : DigitalPath G (G.dist x x') x x' ↦ r i) (huniq q)

/-- On `cycleGraph n`, if a digitally continuous self-map `f` fixes `i` and `j` with
`2 * (cycleGraph n).dist i j < n`, then `f` fixes every vertex of `cycleShortestArcSet n i j`. -/
theorem fixed_on_cycleShortestArcSet {n : ℕ} {f : Fin n → Fin n}
    (hf : (cycleGraph n).IsDigitalContinuous (cycleGraph n) f) {i j : Fin n}
    (hi : f i = i) (hj : f j = j) (h : 2 * (cycleGraph n).dist i j < n) :
    ∀ z ∈ cycleShortestArcSet n i j, f z = z := by
  obtain ⟨p, _, _, huniq, hsupp⟩ := exists_unique_shortest_walk_cycleGraph h
  exact fun z hz ↦ fixed_on_unique_shortest_walk hf hi hj huniq z ((Set.ext_iff.mp hsupp z).mpr hz)

/-- The corner set $\prod_{i=0}^{n-1} \{r_i, s_i\} \subseteq \mathbb{Z}^n$ determined by two
endpoint vectors `r, s : Fin n → ℤ`. -/
def rectCorners {n : ℕ} (r s : Fin n → ℤ) : Set (Fin n → ℤ) :=
  {x : Fin n → ℤ | ∀ i : Fin n, x i = r i ∨ x i = s i}

/-- Definitional unfolding of `rectCorners`. -/
lemma rectCorners_def {n : ℕ} (r s : Fin n → ℤ) :
    rectCorners r s = {x : Fin n → ℤ | ∀ i : Fin n, x i = r i ∨ x i = s i} := rfl

/-- Coordinatewise membership characterization for `rectCorners`. -/
@[simp, grind =]
lemma mem_rectCorners_iff {n : ℕ} {r s x : Fin n → ℤ} :
    x ∈ rectCorners r s ↔ ∀ i : Fin n, x i = r i ∨ x i = s i := Iff.rfl

/-- `rectCorners R.lower R.upper` coincides with `Set.range R.corner`. -/
theorem rectCorners_eq_range_corner {n : ℕ} (R : GenIntRect n) :
    rectCorners R.lower R.upper = Set.range R.corner := by
  ext x; simp only [mem_rectCorners_iff, Set.mem_range]
  refine ⟨fun hx ↦ ⟨fun i ↦ decide (x i = R.upper i), funext fun i ↦ ?_⟩,
    fun ⟨mask, hmask⟩ i ↦ ?_⟩
  · rw [GenIntRect.corner_apply]
    rcases hx i with hlow | hupp
    · by_cases hEq : R.lower i = R.upper i <;> simp [hlow, hEq]
    · simp [hupp]
  · subst hmask; rw [GenIntRect.corner_apply]; cases mask i <;> simp

/-- Every corner in `rectCorners R.lower R.upper` belongs to `R.toSet`. -/
lemma rectCorners_subset_toSet {n : ℕ} (R : GenIntRect n) :
    rectCorners R.lower R.upper ⊆ R.toSet := by
  rw [rectCorners_eq_range_corner]; rintro _ ⟨mask, rfl⟩; exact R.corner_mem_toSet mask

private lemma exists_walk_cuOne_induce_genIntRect {n : ℕ} (R : GenIntRect n) (x y : R.toSet) :
    ∃ w : ((cuAdjGraph n 1).induce R.toSet).Walk x y, w.length = intL1Dist x.1 y.1 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, intL1Dist x.1 y.1 = d := ⟨intL1Dist x.1 y.1, rfl⟩
  induction d generalizing x with
  | zero =>
    obtain rfl : x = y := Subtype.ext (intL1Dist_eq_zero_iff.mp hd)
    exact ⟨Walk.nil, by simp⟩
  | succ d ih =>
    have hne : x.1 ≠ y.1 := fun hEq ↦ by rw [hEq, intL1Dist_self] at hd; omega
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x.1 i ≠ y.1 i := by by_contra! hall; exact hne (funext hall)
    let step : ℤ := if x.1 i < y.1 i then 1 else -1
    let z₀ : Fin n → ℤ := x.1 + intAxisPoint n i step
    have hzR : z₀ ∈ R.toSet := fun j ↦ by
      by_cases hj : j = i
      · subst hj; have hxj := x.2 j; have hyj := y.2 j
        simp only [z₀, Pi.add_apply, intAxisPoint_apply_self, step]; split_ifs <;> omega
      · simpa [z₀, hj] using x.2 j
    let z : R.toSet := ⟨z₀, hzR⟩
    have hadj : ((cuAdjGraph n 1).induce R.toSet).Adj x z := by
      change (cuAdjGraph n 1).Adj x.1 z₀
      rw [cuAdjGraph_one_eq_intLatticeGraph, intLatticeGraph_adj_iff_intL1Dist_eq_one,
        intL1Dist_comm, intL1Dist_def, add_sub_cancel_left, intL1Norm_intAxisPoint]
      dsimp only [step]; split_ifs <;> rfl
    have hdist : intL1Dist z.1 y.1 = d := by
      have hcast : (intL1Dist z₀ y.1 : ℤ) = (intL1Dist x.1 y.1 : ℤ) - 1 := by
        rw [natCast_intL1Dist, natCast_intL1Dist,
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |z₀ j - y.1 j|) (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |x.1 j - y.1 j|) (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, |z₀ j - y.1 j| =
            ∑ j ∈ Finset.univ.erase i, |x.1 j - y.1 j| :=
          Finset.sum_congr rfl fun j hj ↦ by simp [z₀, Finset.ne_of_mem_erase hj]
        rw [hrest, show z₀ i = x.1 i + step by simp [z₀]]
        simp only [step, ← Int.natCast_natAbs]; split_ifs <;> omega
      change intL1Dist z₀ y.1 = d; omega
    obtain ⟨w, hw⟩ := ih z hdist
    exact ⟨Walk.cons hadj w, by rw [Walk.length_cons, hw, hdist, hd]⟩

/-- Every generalized integer rectangle `R : GenIntRect n` is connected under induced
$c_1$-adjacency. -/
theorem connected_cuOne_induce_genIntRect {n : ℕ} (R : GenIntRect n) :
    ((cuAdjGraph n 1).induce R.toSet).Connected where
  preconnected x y := let ⟨w, _⟩ := exists_walk_cuOne_induce_genIntRect R x y; ⟨w⟩
  nonempty := ⟨⟨R.lower, R.lower_mem_toSet⟩⟩

/-- Shortest-path distance on `((cuAdjGraph n 1).induce R.toSet)` coincides with `intL1Dist`. -/
theorem dist_cuOne_induce_genIntRect {n : ℕ} (R : GenIntRect n) (x y : R.toSet) :
    ((cuAdjGraph n 1).induce R.toSet).dist x y = intL1Dist x.1 y.1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := exists_walk_cuOne_induce_genIntRect R x y
    exact (((cuAdjGraph n 1).induce R.toSet).dist_le w).trans hw.le
  · have hval : ((cuAdjGraph n 1).induce R.toSet).IsDigitalContinuous (cuAdjGraph n 1)
        Subtype.val := isDigitalContinuous_iff_adjOrEq.mpr fun _ _ h ↦ adjOrEq_iff.mpr (Or.inl h)
    have hdist : (cuAdjGraph n 1).dist x.1 y.1 = intL1Dist x.1 y.1 := by
      rw [cuAdjGraph_one_eq_intLatticeGraph, intLatticeGraph_dist_eq_intL1Dist]
    exact hdist ▸ IsDigitalContinuous.dist_le (connected_cuOne_induce_genIntRect R) hval x y

/-- Any $c_1$-digitally continuous map $f : R \to \mathbb{Z}^n$ on a generalized integer rectangle
$R$ that fixes every corner of $R$ fixes every point of $R$. -/
theorem fixed_of_fixed_on_rectCorners_cuAdjGraph {n : ℕ} (R : GenIntRect n)
    {f : R.toSet → Fin n → ℤ}
    (hf : ((cuAdjGraph n 1).induce R.toSet).IsDigitalContinuous (cuAdjGraph n 1) f)
    (hfix : ∀ c : R.toSet, c.1 ∈ rectCorners R.lower R.upper → f c = c.1) :
    ∀ x : R.toSet, f x = x.1 := by
  intro x
  let mask : Fin n → Bool := fun j ↦ decide ((f x) j < x.1 j)
  let c : R.toSet := ⟨R.corner mask, R.corner_mem_toSet mask⟩
  have hfc : f c = R.corner mask := hfix c (rectCorners_eq_range_corner R ▸ ⟨mask, rfl⟩)
  have hcoord : ∀ j : Fin n,
      |x.1 j - R.corner mask j| + |(f x) j - x.1 j| = |(f x) j - R.corner mask j| := fun j ↦ by
    have hxj := x.2 j; rw [GenIntRect.corner_apply]
    by_cases hlt : (f x) j < x.1 j <;>
      simp only [mask, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        ← Int.natCast_natAbs] <;> omega
  have hsum : (intL1Dist x.1 (R.corner mask) : ℤ) + (intL1Dist (f x) x.1 : ℤ) =
      (intL1Dist (f x) (R.corner mask) : ℤ) := by
    rw [natCast_intL1Dist, natCast_intL1Dist, natCast_intL1Dist, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hcoord j
  have hdist_le := IsDigitalContinuous.dist_le (connected_cuOne_induce_genIntRect R) hf x c
  rw [dist_cuOne_induce_genIntRect, cuAdjGraph_one_eq_intLatticeGraph,
    intLatticeGraph_dist_eq_intL1Dist, hfc] at hdist_le
  change intL1Dist (f x) (R.corner mask) ≤ intL1Dist x.1 (R.corner mask) at hdist_le
  exact intL1Dist_eq_zero_iff.mp (by omega)

/-- If $R \subseteq S$ are generalized integer rectangles in $\mathbb{Z}^n$ and
$f : R \to S$ is a $c_1$-digitally continuous map agreeing with the inclusion on all corners of
$R$, then $f$ equals `Set.inclusion hRS` on all of $R$. -/
theorem fixed_of_fixed_on_rectCorners {n : ℕ} (R S : GenIntRect n) (hRS : R.toSet ⊆ S.toSet)
    {f : R.toSet → S.toSet}
    (hf : ((cuAdjGraph n 1).induce R.toSet).IsDigitalContinuous
      ((cuAdjGraph n 1).induce S.toSet) f)
    (hfix : ∀ c : R.toSet, c.1 ∈ rectCorners R.lower R.upper → f c = Set.inclusion hRS c) :
    f = Set.inclusion hRS := by
  have hval := (DigitalMap.subtypeVal (cuAdjGraph n 1) S.toSet).isDigitalContinuous
  have hall := fixed_of_fixed_on_rectCorners_cuAdjGraph R (hval.comp hf)
    fun c hc ↦ congrArg Subtype.val (hfix c hc)
  exact funext fun x ↦ Subtype.ext (hall x)

/-- The corner set of any $n$-dimensional generalized integer rectangle `R` is a freezing set for
`R` under $c_1$-adjacency. -/
theorem isFreezingSet_rectCorners_cuOne {n : ℕ} (R : GenIntRect n) :
    IsFreezingSet ((cuAdjGraph n 1).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} :=
  fun _ hf hfix ↦ fixed_of_fixed_on_rectCorners R R Set.Subset.rfl hf fun c hc ↦ hfix c hc

/-- When `R.lower = R.upper`, `R` is a singleton while its corner set is nonempty, so `∅` is
already freezing and the corner set is not minimal. -/
theorem not_isMinimalFreezingSet_rectCorners_of_lower_eq_upper {n : ℕ} (R : GenIntRect n)
    (hEq : R.lower = R.upper) :
    ¬ IsMinimalFreezingSet ((cuAdjGraph n 1).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} := by
  intro hmin
  have hsub : Subsingleton R.toSet := ⟨fun x y ↦ Subtype.ext (funext fun i ↦ by
    have hxi := x.2 i; have hyi := y.2 i; have hi := congrFun hEq i; omega)⟩
  have hempty := (isFreezingSet_empty_iff_subsingleton ((cuAdjGraph n 1).induce R.toSet)).mpr hsub
  exact hmin.2 ∅
    (Set.empty_ssubset.mpr ⟨⟨R.lower, R.lower_mem_toSet⟩, fun _ ↦ Or.inl rfl⟩) hempty

/-- Concrete witness on $[0, 0]_{\mathbb{Z}}$: $\{0\}$ freezes $[0, 0]_{\mathbb{Z}}$ under
$c_1$-adjacency, yet is not a minimal freezing set since $\emptyset \subsetneq \{0\}$ freezes it. -/
theorem not_isMinimalFreezingSet_singleton_interval_witness :
    let R : GenIntRect 1 := ⟨0, 0, fun _ ↦ le_rfl⟩
    IsFreezingSet ((cuAdjGraph 1 1).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} ∧
    ¬ IsMinimalFreezingSet ((cuAdjGraph 1 1).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} :=
  ⟨isFreezingSet_rectCorners_cuOne _,
    not_isMinimalFreezingSet_rectCorners_of_lower_eq_upper _ rfl⟩

private lemma not_isFreezingSet_erase_corner_of_unique_lt {n : ℕ} (R : GenIntRect n)
    {i₀ : Fin n} (hi₀ : R.lower i₀ < R.upper i₀)
    (hall_eq : ∀ j : Fin n, j ≠ i₀ → R.lower j = R.upper j)
    {c : R.toSet} (hc : c.1 ∈ rectCorners R.lower R.upper) :
    ¬ IsFreezingSet ((cuAdjGraph n 1).induce R.toSet)
      ({x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} \ {c}) := by
  let alt₀ : Fin n → ℤ := fun j ↦
    if j = i₀ then (if c.1 i₀ = R.lower i₀ then R.upper i₀ else R.lower i₀) else R.lower j
  have halt_mem : alt₀ ∈ R.toSet := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; dsimp only [alt₀]; split_ifs <;> simp [le_of_lt hi₀]
    · simp [alt₀, hj, R.le j]
  let c' : R.toSet := ⟨alt₀, halt_mem⟩
  have hne : c' ≠ c := fun hEq ↦ by
    have hi := congrFun (congrArg Subtype.val hEq) i₀; dsimp only [c', alt₀] at hi
    rcases hc i₀ with hlow | hupp
    · simp only [↓reduceIte, hlow] at hi; omega
    · simp only [↓reduceIte, hupp, ne_of_gt hi₀] at hi; omega
  intro hfreeze
  have hfix : ∀ a ∈ ({x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} \ {c}),
      (fun _ : R.toSet ↦ c') a = a := by
    rintro a ⟨ha_corner, ha_ne⟩; refine Subtype.ext (funext fun j ↦ ?_)
    by_cases hj : j = i₀
    · subst hj; dsimp only [c', alt₀]; simp only [↓reduceIte]
      have hai₀_ne : a.1 j ≠ c.1 j := fun hEq_i ↦ ha_ne (Subtype.ext (funext fun k ↦ by
        by_cases hk : k = j
        · exact hk ▸ hEq_i
        · have hak := a.2 k; have hck := c.2 k; have heqk := hall_eq k hk; omega))
      rcases hc j with hcl | hcu <;> rcases ha_corner j with hal | hau
      · exact False.elim (hai₀_ne (hal.trans hcl.symm))
      · simp [hcl, hau]
      · rw [ite_eq_right_iff.mpr fun hEq ↦ absurd (hEq.symm.trans hcu) (ne_of_lt hi₀), hal]
      · exact False.elim (hai₀_ne (hau.trans hcu.symm))
    · have haj := a.2 j; have heqj := hall_eq j hj
      dsimp only [c', alt₀]; simp only [hj, ↓reduceIte]; omega
  exact hne (congrFun (hfreeze (fun _ ↦ c') (isDigitalContinuous_const _ _ c') hfix) c)

private lemma not_isFreezingSet_erase_corner_dim_two (R : GenIntRect 2)
    (h0 : R.lower 0 < R.upper 0) (h1 : R.lower 1 < R.upper 1)
    {c : R.toSet} (hc : c.1 ∈ rectCorners R.lower R.upper) :
    ¬ IsFreezingSet ((cuAdjGraph 2 1).induce R.toSet)
      ({x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} \ {c}) := by
  have hlt : ∀ i : Fin 2, R.lower i < R.upper i := fun i ↦ by fin_cases i <;> assumption
  let d₀ : Fin 2 → ℤ := fun i ↦ if c.1 i = R.lower i then c.1 i + 1 else c.1 i - 1
  have hdR : d₀ ∈ R.toSet := fun i ↦ by
    have hli := hlt i
    change R.lower i ≤ (if c.1 i = R.lower i then c.1 i + 1 else c.1 i - 1) ∧
      (if c.1 i = R.lower i then c.1 i + 1 else c.1 i - 1) ≤ R.upper i
    rcases hc i with hcl | hcu
    · simp only [hcl, ↓reduceIte]; omega
    · rw [ite_eq_right_iff.mpr fun hEq ↦ absurd (hEq.symm.trans hcu) (ne_of_lt hli), hcu]; omega
  let d : R.toSet := ⟨d₀, hdR⟩
  have hdc_ne : d ≠ c := fun hEq ↦ by
    have h0' := congrFun (congrArg Subtype.val hEq) 0
    dsimp only [d, d₀] at h0'; split_ifs at h0' <;> omega
  let g : R.toSet → R.toSet := fun x ↦ if x = c then d else x
  have hg_cont : ((cuAdjGraph 2 1).induce R.toSet).IsDigitalContinuous
      ((cuAdjGraph 2 1).induce R.toSet) g := by
    rw [isDigitalContinuous_iff_adjOrEq]
    have hstep : ∀ y : R.toSet, ((cuAdjGraph 2 1).induce R.toSet).Adj c y →
        ((cuAdjGraph 2 1).induce R.toSet).AdjOrEq d y := by
      intro y hadj; change (cuAdjGraph 2 1).Adj c.1 y.1 at hadj
      rw [cuAdjGraph_one_eq_intLatticeGraph] at hadj
      obtain ⟨i, heq, habs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
      have hyi_eq : y.1 i = d₀ i := by
        have hyi := y.2 i; have hli := hlt i
        change y.1 i = if c.1 i = R.lower i then c.1 i + 1 else c.1 i - 1
        rw [← Int.natCast_natAbs] at habs
        rcases hc i with hcl | hcu
        · simp only [hcl, ↓reduceIte]; omega
        · rw [ite_eq_right_iff.mpr fun hEq ↦ absurd (hEq.symm.trans hcu) (ne_of_lt hli)]; omega
      refine adjOrEq_iff.mpr (Or.inl ?_); change (cuAdjGraph 2 1).Adj d₀ y.1
      rw [cuAdjGraph_one_eq_intLatticeGraph, intLatticeGraph_adj_iff_exists_unique_coord]
      let i' : Fin 2 := 1 - i
      have hi'_ne : i' ≠ i := by fin_cases i <;> decide
      refine ⟨i', fun j hj ↦ ?_, ?_⟩
      · have hji : j = i := by fin_cases i <;> fin_cases j <;> simp_all [i']
        exact hji ▸ hyi_eq.symm
      · rw [← heq i' hi'_ne]; dsimp only [d₀]; split_ifs <;> simp
    intro x y hadj
    by_cases hxc : x = c
    · subst hxc
      have hyc : y ≠ x := fun hEq ↦ ((cuAdjGraph 2 1).induce R.toSet).ne_of_adj hadj hEq.symm
      simp only [g, ↓reduceIte, hyc]; exact hstep y hadj
    · by_cases hyc : y = c
      · subst hyc; simp only [g, hxc, ↓reduceIte]; exact adjOrEq_symm (hstep x hadj.symm)
      · simp only [g, hxc, hyc, ↓reduceIte]; exact adjOrEq_iff.mpr (Or.inl hadj)
  intro hfreeze
  have hgc : g c = c := congrFun (hfreeze g hg_cont fun a ha ↦ ite_eq_right_iff.mpr fun h ↦
    False.elim (ha.2 h)) c
  simp only [g, ↓reduceIte] at hgc; exact hdc_ne hgc

/-- For dimensions $n \in \{1, 2\}$, the corner set of `R : GenIntRect n` is a minimal freezing set
under $c_1$-adjacency if and only if `∃ i, R.lower i < R.upper i`. -/
theorem isMinimalFreezingSet_rectCorners_iff {n : ℕ} (hn : n = 1 ∨ n = 2) (R : GenIntRect n) :
    IsMinimalFreezingSet ((cuAdjGraph n 1).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} ↔
      ∃ i : Fin n, R.lower i < R.upper i := by
  constructor
  · intro hmin; by_contra! hall_ge
    exact not_isMinimalFreezingSet_rectCorners_of_lower_eq_upper R
      (funext fun i ↦ le_antisymm (R.le i) (hall_ge i)) hmin
  · rintro ⟨i₀, hi₀⟩
    rw [isMinimalFreezingSet_iff_erase]
    refine ⟨isFreezingSet_rectCorners_cuOne R, fun c hc ↦ ?_⟩
    rcases hn with rfl | rfl
    · exact not_isFreezingSet_erase_corner_of_unique_lt R hi₀
        (fun j hj ↦ absurd (Subsingleton.elim j i₀) hj) hc
    · by_cases hboth : R.lower 0 < R.upper 0 ∧ R.lower 1 < R.upper 1
      · exact not_isFreezingSet_erase_corner_dim_two R hboth.1 hboth.2 hc
      · refine not_isFreezingSet_erase_corner_of_unique_lt R hi₀ (fun j hj ↦ ?_) hc
        fin_cases i₀ <;> fin_cases j
        · exact False.elim (hj rfl)
        · exact le_antisymm (R.le 1) (not_lt.mp fun h1 ↦ hboth ⟨hi₀, h1⟩)
        · exact le_antisymm (R.le 0) (not_lt.mp fun h0 ↦ hboth ⟨h0, hi₀⟩)
        · exact False.elim (hj rfl)

/-- Corollary of `isMinimalFreezingSet_rectCorners_iff` for nontrivial boxes in dimension
$n \in \{1, 2\}$. -/
theorem isMinimalFreezingSet_rectCorners_of_lt {n : ℕ} (hn : n = 1 ∨ n = 2)
    (R : GenIntRect n) (hR : ∃ i : Fin n, R.lower i < R.upper i) :
    IsMinimalFreezingSet ((cuAdjGraph n 1).induce R.toSet)
      {x : R.toSet | x.1 ∈ rectCorners R.lower R.upper} :=
  (isMinimalFreezingSet_rectCorners_iff hn R).mpr hR

/-- If three vertices `x_i, x_j, x_k` of `cycleGraph n` have pairwise unique shortest arcs covering
`cycleGraph n`, then a digitally continuous self-map `f` of `cycleGraph n` equals `id` iff `f`
fixes `{x_i, x_j, x_k}`. -/
theorem eq_id_iff_fixed_on_triple_cycleGraph {n : ℕ} {x_i x_j x_k : Fin n}
    (hd_ij : 2 * (cycleGraph n).dist x_i x_j < n)
    (hd_jk : 2 * (cycleGraph n).dist x_j x_k < n)
    (hd_ki : 2 * (cycleGraph n).dist x_k x_i < n)
    (hcover : cycleShortestArcSet n x_i x_j ∪ cycleShortestArcSet n x_j x_k ∪
      cycleShortestArcSet n x_k x_i = Set.univ)
    {f : Fin n → Fin n} (hf : (cycleGraph n).IsDigitalContinuous (cycleGraph n) f) :
    f = id ↔ ∀ a ∈ ({x_i, x_j, x_k} : Set (Fin n)), f a = a := by
  refine ⟨fun hEq a _ ↦ congrFun hEq a, fun hfix ↦ funext fun z ↦ ?_⟩
  rcases (hcover.symm ▸ Set.mem_univ z : z ∈ _) with (hz_ij | hz_jk) | hz_ki
  · exact fixed_on_cycleShortestArcSet hf (hfix x_i (by simp)) (hfix x_j (by simp)) hd_ij z hz_ij
  · exact fixed_on_cycleShortestArcSet hf (hfix x_j (by simp)) (hfix x_k (by simp)) hd_jk z hz_jk
  · exact fixed_on_cycleShortestArcSet hf (hfix x_k (by simp)) (hfix x_i (by simp)) hd_ki z hz_ki

/-- Any triple `{x_i, x_j, x_k}` whose unique shortest arcs cover `cycleGraph n` is a freezing set
for `cycleGraph n`. -/
theorem isFreezingSet_triple_cycleGraph {n : ℕ} {x_i x_j x_k : Fin n}
    (hd_ij : 2 * (cycleGraph n).dist x_i x_j < n)
    (hd_jk : 2 * (cycleGraph n).dist x_j x_k < n)
    (hd_ki : 2 * (cycleGraph n).dist x_k x_i < n)
    (hcover : cycleShortestArcSet n x_i x_j ∪ cycleShortestArcSet n x_j x_k ∪
      cycleShortestArcSet n x_k x_i = Set.univ) :
    IsFreezingSet (cycleGraph n) ({x_i, x_j, x_k} : Set (Fin n)) :=
  fun _ hf hfix ↦ (eq_id_iff_fixed_on_triple_cycleGraph hd_ij hd_jk hd_ki hcover hf).mpr hfix

private lemma not_isFreezingSet_pair_cycleGraph_ordered {m : ℕ} (u v : Fin (m + 3))
    (huv : u ≠ v) (hle : (v - u).val ≤ (u - v).val) :
    ¬ IsFreezingSet (cycleGraph (m + 3)) ({u, v} : Set (Fin (m + 3))) := by
  let d : ℕ := (v - u).val
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ huv (sub_eq_zero.mp (Fin.ext h0)).symm
  have hsum := fin_sub_val_add_rev huv
  have h2d : 2 * d ≤ m + 3 := by omega
  let g : ℕ → ℕ := fun t ↦ if t ≤ d then t else 2 * d - t
  let f : Fin (m + 3) → Fin (m + 3) := fun z ↦ u + (g (z - u).val : Fin (m + 3))
  have hcast_adjOrEq : ∀ a b : ℕ, (a : ℤ) - (b : ℤ) ≤ 1 → (b : ℤ) - (a : ℤ) ≤ 1 →
      (cycleGraph (m + 3)).AdjOrEq (u + (a : Fin (m + 3))) (u + (b : Fin (m + 3))) := by
    intro a b hab hba
    by_cases hEq : a = b
    · subst hEq; exact adjOrEq_refl _ _
    · refine adjOrEq_iff.mpr (Or.inl (cycleGraph_adj.mpr ?_))
      by_cases hab' : a < b
      · obtain rfl : b = a + 1 := by omega
        right; push_cast; ring
      · obtain rfl : a = b + 1 := by omega
        left; push_cast; ring
  have hf_cont : (cycleGraph (m + 3)).IsDigitalContinuous (cycleGraph (m + 3)) f := by
    rw [isDigitalContinuous_iff_adjOrEq]
    have hstep : ∀ z : Fin (m + 3), (cycleGraph (m + 3)).AdjOrEq (f z) (f (z + 1)) := by
      intro z; let t := (z - u).val; have ht_lt : t < m + 3 := (z - u).isLt
      have hnext : (z + 1 - u).val = (t + 1) % (m + 3) := by
        rw [show z + 1 - u = (z - u) + 1 by ring, Fin.val_add, fin_val_one_mod]
      by_cases hwrap : t + 1 < m + 3
      · change (cycleGraph (m + 3)).AdjOrEq (u + (g t : Fin (m + 3)))
          (u + (g (z + 1 - u).val : Fin (m + 3)))
        rw [hnext, Nat.mod_eq_of_lt hwrap]; apply hcast_adjOrEq <;> dsimp only [g] <;>
          split_ifs <;> omega
      · change (cycleGraph (m + 3)).AdjOrEq (u + (g t : Fin (m + 3)))
          (u + (g (z + 1 - u).val : Fin (m + 3)))
        rw [show t = m + 2 by omega, hnext, show t + 1 = m + 3 by omega, Nat.mod_self]
        apply hcast_adjOrEq <;> dsimp only [g] <;> split_ifs <;> omega
    intro x y hadj
    rcases cycleGraph_adj.mp hadj with h1 | h2
    · obtain rfl : x = y + 1 := eq_add_of_sub_eq' h1; exact adjOrEq_symm (hstep y)
    · obtain rfl : y = x + 1 := eq_add_of_sub_eq' h2; exact hstep x
  have hfu : f u = u := by dsimp only [f, g]; simp
  have hfv : f v = v := by
    dsimp only [f]; rw [show g d = d by simp [g], Fin.cast_val_eq_self, add_sub_cancel]
  have hf_ne_id : f ≠ id := by
    intro hid; have hd1_lt : d + 1 < m + 3 := by omega
    let w : Fin (m + 3) := u + ((d + 1 : ℕ) : Fin (m + 3))
    have hwu : (w - u).val = d + 1 := by
      rw [show w - u = ((d + 1 : ℕ) : Fin (m + 3)) from add_sub_cancel_left u _,
        Fin.val_natCast, Nat.mod_eq_of_lt hd1_lt]
    have hgd1 : g (d + 1) = d - 1 := by dsimp only [g]; split_ifs <;> omega
    have hEq := congrFun hid w
    rw [show f w = u + ((d - 1 : ℕ) : Fin (m + 3)) by dsimp only [f]; rw [hwu, hgd1], id_eq] at hEq
    have hval_eq := congrArg Fin.val (add_left_cancel hEq)
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hd1_lt] at hval_eq
    omega
  exact fun hfreeze ↦ hf_ne_id (hfreeze f hf_cont fun a ha ↦ by
    rcases ha with rfl | rfl; exacts [hfu, hfv])

/-- On any cycle graph `cycleGraph n` with `3 ≤ n`, no subset of size `≤ 2` is a freezing set. -/
theorem not_isFreezingSet_pair_cycleGraph {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    ¬ IsFreezingSet (cycleGraph n) ({u, v} : Set (Fin n)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  by_cases huv : u = v
  · subst huv; intro hfreeze
    have hconst := hfreeze (fun _ ↦ u) (isDigitalContinuous_const _ _ u) (fun a ha ↦ by simp_all)
    have h1 : (1 : Fin (m + 3)) ≠ 0 := fun h ↦ by
      have hval := congrArg Fin.val h; rw [fin_val_one_mod, Fin.val_zero] at hval; omega
    exact (fun hEq : u + 1 = u ↦ h1 (add_left_cancel (hEq.trans (add_zero u).symm)))
      (congrFun hconst (u + 1)).symm
  · by_cases hle : (v - u).val ≤ (u - v).val
    · exact not_isFreezingSet_pair_cycleGraph_ordered u v huv hle
    · rw [Set.pair_comm]
      exact not_isFreezingSet_pair_cycleGraph_ordered v u (Ne.symm huv) (by omega)

/-- When `4 < n` and the three unique shortest arcs among `x_i, x_j, x_k` cover `cycleGraph n`,
the three vertices are necessarily pairwise distinct. -/
theorem pairwise_ne_of_cycleShortestArcSet_cover {n : ℕ} (hn : 4 < n) {x_i x_j x_k : Fin n}
    (hd_ij : 2 * (cycleGraph n).dist x_i x_j < n)
    (hd_jk : 2 * (cycleGraph n).dist x_j x_k < n)
    (hd_ki : 2 * (cycleGraph n).dist x_k x_i < n)
    (hcover : cycleShortestArcSet n x_i x_j ∪ cycleShortestArcSet n x_j x_k ∪
      cycleShortestArcSet n x_k x_i = Set.univ) :
    x_i ≠ x_j ∧ x_j ≠ x_k ∧ x_k ≠ x_i := by
  have hf := isFreezingSet_triple_cycleGraph hd_ij hd_jk hd_ki hcover
  have hnopair := not_isFreezingSet_pair_cycleGraph (by omega : 3 ≤ n)
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · subst hEq; exact hnopair x_i x_k (hf.mono fun a ha ↦ by rcases ha with rfl | rfl | rfl <;> simp)
  · subst hEq; exact hnopair x_i x_j (hf.mono fun a ha ↦ by rcases ha with rfl | rfl | rfl <;> simp)
  · subst hEq; exact hnopair x_k x_j (hf.mono fun a ha ↦ by rcases ha with rfl | rfl | rfl <;> simp)

/-- For `4 < n`, if the unique shortest arcs determined by pairs from `{x_i, x_j, x_k}` cover
`cycleGraph n`, then `{x_i, x_j, x_k}` is a minimal freezing set for `cycleGraph n`. -/
theorem isMinimalFreezingSet_triple_cycleGraph {n : ℕ} (hn : 4 < n) {x_i x_j x_k : Fin n}
    (hd_ij : 2 * (cycleGraph n).dist x_i x_j < n)
    (hd_jk : 2 * (cycleGraph n).dist x_j x_k < n)
    (hd_ki : 2 * (cycleGraph n).dist x_k x_i < n)
    (hcover : cycleShortestArcSet n x_i x_j ∪ cycleShortestArcSet n x_j x_k ∪
      cycleShortestArcSet n x_k x_i = Set.univ) :
    IsMinimalFreezingSet (cycleGraph n) ({x_i, x_j, x_k} : Set (Fin n)) := by
  rw [isMinimalFreezingSet_iff_erase]
  refine ⟨isFreezingSet_triple_cycleGraph hd_ij hd_jk hd_ki hcover, fun a ha hB ↦ ?_⟩
  have hnopair := not_isFreezingSet_pair_cycleGraph (by omega : 3 ≤ n)
  rcases ha with rfl | rfl | rfl
  · exact hnopair x_j x_k (hB.mono fun x ⟨hx, hne⟩ ↦ by rcases hx with rfl | h <;> simp_all)
  · exact hnopair x_i x_k (hB.mono fun x ⟨hx, hne⟩ ↦ by
      rcases hx with rfl | rfl | h <;> simp_all)
  · exact hnopair x_i x_j (hB.mono fun x ⟨hx, hne⟩ ↦ by
      rcases hx with rfl | rfl | rfl <;> simp_all)

/-- Concrete non-vacuity witness on `cycleGraph 5`: `{0, 2, 3}` satisfies all hypotheses of
`isMinimalFreezingSet_triple_cycleGraph` and is a minimal freezing set for `C_5`. -/
theorem isMinimalFreezingSet_cycleGraph_five_witness :
    IsMinimalFreezingSet (cycleGraph 5) ({0, 2, 3} : Set (Fin 5)) := by
  have hd02 : 2 * (cycleGraph 5).dist 0 2 < 5 := by rw [cycleGraph_dist_eq]; decide
  have hd23 : 2 * (cycleGraph 5).dist 2 3 < 5 := by rw [cycleGraph_dist_eq]; decide
  have hd30 : 2 * (cycleGraph 5).dist 3 0 < 5 := by rw [cycleGraph_dist_eq]; decide
  refine isMinimalFreezingSet_triple_cycleGraph (by decide) hd02 hd23 hd30 ?_
  ext z
  simp only [Set.mem_union, mem_cycleShortestArcSet_iff, Set.mem_univ, iff_true, cycleGraph_dist_eq]
  fin_cases z <;> decide

end FreezingSets

end Papers.arxiv_2302_01383
