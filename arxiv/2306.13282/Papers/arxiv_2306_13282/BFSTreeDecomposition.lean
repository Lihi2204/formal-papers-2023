module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Berger, Paul Seymour, "Bounded diameter
   tree-decompositions", arXiv:2306.13282, https://arxiv.org/abs/2306.13282v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.TreeLength
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# BFS Layer-Component Tree Decomposition

This module formalizes the BFS distance-layer component tree decomposition from Section 4 of Eli
Berger and Paul Seymour's *Bounded diameter tree-decompositions* (`arXiv:2306.13282`), together
with a refinement of its bags and concrete `[Nontrivial]` witnesses:

1. **BFS layer components (`Papers.arxiv_2306_13282.BFSLayerComponent`)**:
   - `Papers.arxiv_2306_13282.BFSLayerComponent`,
     `Papers.arxiv_2306_13282.BFSLayerComponent.layerSet`,
     `Papers.arxiv_2306_13282.BFSLayerComponent.ofVertex`,
     `Papers.arxiv_2306_13282.BFSLayerComponent.parent`, and
     `Papers.arxiv_2306_13282.BFSLayerComponent.root`: for any simple graph `H : SimpleGraph U`
     and root `r`, partitioning each distance sphere $L_i = \{w \mid d_H(r, w) = i\}$ by
     connectivity in the tail subgraph $H[\{w \mid i \le d_H(r, w)\}]$.
2. **BFS component tree and refined bags (`Papers.arxiv_2306_13282.bfsTree`,
   `Papers.arxiv_2306_13282.bfsBag`)**:
   - `Papers.arxiv_2306_13282.bfsTreeAdj`, `Papers.arxiv_2306_13282.bfsTree`,
     `Papers.arxiv_2306_13282.bfsBag`, `Papers.arxiv_2306_13282.isTree_bfsTree`, and
     `Papers.arxiv_2306_13282.isTreeDecomposition_bfsBag`: when `H` is connected, `bfsTree H r`
     is a tree and the refined bags
     $W'_t = A_t \cup \{u \in A_{\mathrm{parent}(t)} \mid \exists w \in A_t,\,
       H.\mathrm{Adj}\, u\, w\}$
     (empty cross-term when `t.level = 0`) form a valid tree decomposition of `H`.
3. **Concrete `[Nontrivial]` witnesses**:
   - `Papers.arxiv_2306_13282.bfsBag_witness_pathGraph_three` on `pathGraph 3` (positive tree
     decomposition and membership/non-membership witness) and
     `Papers.arxiv_2306_13282.not_connected_bfsTree_bot_fin_two` (negative witness on
     `⊥ : SimpleGraph (Fin 2)` showing connectedness of `H` is required for `bfsTree H r` to be
     connected).

## Main declarations

- `Papers.arxiv_2306_13282.BFSLayerComponent`,
  `Papers.arxiv_2306_13282.BFSLayerComponent.layerSet`,
  `Papers.arxiv_2306_13282.BFSLayerComponent.ofVertex`,
  `Papers.arxiv_2306_13282.BFSLayerComponent.parent`,
  `Papers.arxiv_2306_13282.BFSLayerComponent.root`
- `Papers.arxiv_2306_13282.bfsTreeAdj`, `Papers.arxiv_2306_13282.bfsTree`,
  `Papers.arxiv_2306_13282.bfsBag`
- `Papers.arxiv_2306_13282.isTree_bfsTree`,
  `Papers.arxiv_2306_13282.isTreeDecomposition_bfsBag`
- `Papers.arxiv_2306_13282.bfsBag_witness_pathGraph_three`,
  `Papers.arxiv_2306_13282.not_connected_bfsTree_bot_fin_two`

## Source correspondence

- `main.tex` (Section 4, lines 428–453, Claim (1) of
  `\label{mainthm3}`): `Papers.arxiv_2306_13282.BFSLayerComponent`,
  `Papers.arxiv_2306_13282.bfsTree`, `Papers.arxiv_2306_13282.bfsBag`,
  `Papers.arxiv_2306_13282.isTree_bfsTree`,
  `Papers.arxiv_2306_13282.isTreeDecomposition_bfsBag`.

## Formalization notes

- Claim (2) of `\label{mainthm3}` in `main.tex` (lines 456–498)
  requires either bounding cross-layer pairs or handling pairs between `A` and its parent directly
  against `2 * k`. Refining `bfsBag` to `A ∪ {u ∈ parent A | ∃ w ∈ A, H.Adj u w}` yields a
  smaller tree decomposition whose bags only add neighbors of `A` in `parent A`, enabling direct
  analysis in `MainTheorem.lean`.
-/

public section

universe u

namespace Papers.arxiv_2306_13282

open SimpleGraph

/-! ### 1. BFS Layer Components -/

section BFSLayerComponents

/-- A BFS layer component `(level, comp)` of a simple graph `H` rooted at `r`: `level : ℕ` is a
BFS distance layer and `comp` is a connected component of `H.induce {w | level ≤ H.dist r w}`. -/
@[ext]
structure BFSLayerComponent {U : Type u} (H : SimpleGraph U) (r : U) where
  /-- BFS distance layer index. -/
  level : ℕ
  /-- Connected component of `H.induce {w | level ≤ H.dist r w}`. -/
  comp : (H.induce {w : U | level ≤ H.dist r w}).ConnectedComponent

variable {U : Type u} {H : SimpleGraph U} {r : U}

namespace BFSLayerComponent

/-- The BFS layer slice $A_t = \{w \in L_{\mathrm{level}} \mid w \in \mathrm{comp}\}$ of a
`BFSLayerComponent`. -/
def layerSet (t : BFSLayerComponent H r) : Set U :=
  {w : U | H.dist r w = t.level ∧ ∃ hw : t.level ≤ H.dist r w,
    (H.induce {x : U | t.level ≤ H.dist r x}).connectedComponentMk ⟨w, hw⟩ = t.comp}

/-- Definitional expansion of `BFSLayerComponent.layerSet`. -/
theorem layerSet_def (t : BFSLayerComponent H r) :
    t.layerSet = {w : U | H.dist r w = t.level ∧ ∃ hw : t.level ≤ H.dist r w,
      (H.induce {x : U | t.level ≤ H.dist r x}).connectedComponentMk ⟨w, hw⟩ = t.comp} := by
  rfl

/-- Membership characterization for `BFSLayerComponent.layerSet`. -/
@[simp, grind =]
theorem mem_layerSet_iff {t : BFSLayerComponent H r} {w : U} :
    w ∈ t.layerSet ↔ H.dist r w = t.level ∧ ∃ hw : t.level ≤ H.dist r w,
      (H.induce {x : U | t.level ≤ H.dist r x}).connectedComponentMk ⟨w, hw⟩ = t.comp := Iff.rfl

/-- Every vertex in `t.layerSet` lies at distance `t.level` from `r`. -/
theorem dist_eq_of_mem_layerSet {t : BFSLayerComponent H r} {w : U} (hw : w ∈ t.layerSet) :
    H.dist r w = t.level := hw.1

/-- Two vertices in the same `layerSet t` lie in the same connected component of
`H.induce {x | t.level ≤ H.dist r x}`. -/
theorem reachable_induce_of_mem_layerSet {t : BFSLayerComponent H r} {u v : U}
    (hu : u ∈ t.layerSet) (hv : v ∈ t.layerSet) :
    ∃ (hu' : t.level ≤ H.dist r u) (hv' : t.level ≤ H.dist r v),
      (H.induce {x : U | t.level ≤ H.dist r x}).Reachable ⟨u, hu'⟩ ⟨v, hv'⟩ := by
  obtain ⟨_, hu', hcu⟩ := hu
  obtain ⟨_, hv', hcv⟩ := hv
  exact ⟨hu', hv', ConnectedComponent.exact (hcu.trans hcv.symm)⟩

/-- Canonical `BFSLayerComponent` containing a vertex `w` at layer `H.dist r w`. -/
noncomputable def ofVertex (H : SimpleGraph U) (r w : U) : BFSLayerComponent H r :=
  ⟨H.dist r w,
    (H.induce {x : U | H.dist r w ≤ H.dist r x}).connectedComponentMk
      ⟨w, show H.dist r w ≤ H.dist r w from le_rfl⟩⟩

/-- Definitional expansion of `BFSLayerComponent.ofVertex`. -/
theorem ofVertex_def (H : SimpleGraph U) (r w : U) :
    ofVertex H r w = ⟨H.dist r w,
      (H.induce {x : U | H.dist r w ≤ H.dist r x}).connectedComponentMk
        ⟨w, show H.dist r w ≤ H.dist r w from le_rfl⟩⟩ := by rfl

/-- The level of `ofVertex H r w` equals `H.dist r w`. -/
@[simp, grind =]
theorem ofVertex_level (H : SimpleGraph U) (r w : U) :
    (ofVertex H r w).level = H.dist r w := by rfl

/-- Every vertex belongs to `layerSet (ofVertex H r w)`. -/
theorem mem_layerSet_ofVertex (H : SimpleGraph U) (r w : U) :
    w ∈ (ofVertex H r w).layerSet :=
  ⟨rfl, le_rfl, rfl⟩

/-- The `layerSet`s of distinct `BFSLayerComponent`s are disjoint. -/
theorem eq_of_mem_layerSet {t₁ t₂ : BFSLayerComponent H r} {w : U}
    (h₁ : w ∈ t₁.layerSet) (h₂ : w ∈ t₂.layerSet) : t₁ = t₂ := by
  obtain ⟨hl₁, hw₁, hc₁⟩ := h₁
  obtain ⟨hl₂, hw₂, hc₂⟩ := h₂
  have hl : t₁.level = t₂.level := hl₁.symm.trans hl₂
  rcases t₁ with ⟨l₁, c₁⟩
  rcases t₂ with ⟨l₂, c₂⟩
  dsimp at hl hc₁ hc₂
  subst hl
  rw [← hc₁, ← hc₂]

/-- The parent component obtained by pushing `t.comp` into layer `t.level - 1`. -/
noncomputable def parent (t : BFSLayerComponent H r) : BFSLayerComponent H r :=
  ⟨t.level - 1,
    t.comp.map ⟨fun x ↦ ⟨x.1, (Nat.sub_le t.level 1).trans x.2⟩, fun h ↦ h⟩⟩

/-- Definitional expansion of `BFSLayerComponent.parent`. -/
theorem parent_def (t : BFSLayerComponent H r) :
    t.parent = ⟨t.level - 1,
      t.comp.map ⟨fun x ↦ ⟨x.1, (Nat.sub_le t.level 1).trans x.2⟩, fun h ↦ h⟩⟩ := by rfl

/-- The level of `t.parent` is `t.level - 1`. -/
@[simp, grind =]
theorem parent_level (t : BFSLayerComponent H r) : t.parent.level = t.level - 1 := by rfl

/-- The root component at level `0` containing `r`. -/
noncomputable def root (H : SimpleGraph U) (r : U) : BFSLayerComponent H r :=
  ⟨0, (H.induce {x : U | 0 ≤ H.dist r x}).connectedComponentMk ⟨r, Nat.zero_le _⟩⟩

/-- Definitional expansion of `BFSLayerComponent.root`. -/
theorem root_def (H : SimpleGraph U) (r : U) :
    root H r = ⟨0, (H.induce {x : U | 0 ≤
      H.dist r x}).connectedComponentMk ⟨r, Nat.zero_le _⟩⟩ := by
  rfl

/-- The level of `root H r` is `0`. -/
@[simp, grind =]
theorem root_level (H : SimpleGraph U) (r : U) : (root H r).level = 0 := by rfl

/-- In a connected graph `H`, every level-`0` component equals `root H r`. -/
theorem eq_root_of_level_eq_zero (hconn : H.Connected) {t : BFSLayerComponent H r}
    (ht : t.level = 0) : t = root H r := by
  rcases t with ⟨l, c⟩
  dsimp at ht
  subst ht
  have hconn0 : (H.induce {x : U | 0 ≤ H.dist r x}).Connected := by
    let iso : H.induce {x : U | 0 ≤ H.dist r x} ≃g H :=
      { toEquiv :=
          { toFun := fun x ↦ x.1
            invFun := fun x ↦ ⟨x, Nat.zero_le _⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact (Iso.connected_iff iso).mpr hconn
  have hsub : Subsingleton (H.induce {x : U | 0 ≤ H.dist r x}).ConnectedComponent :=
    ⟨fun a b ↦ ConnectedComponent.ind₂
      (fun _ _ ↦ ConnectedComponent.sound (hconn0.preconnected _ _)) a b⟩
  rw [root_def]
  congr 1
  exact Subsingleton.elim _ _

/-- In a connected graph `H`, `layerSet (root H r) = {r}`. -/
theorem layerSet_root (hconn : H.Connected) : (root H r).layerSet = {r} := by
  ext w
  simp only [mem_layerSet_iff, root_def, Set.mem_singleton_iff]
  refine ⟨fun ⟨hd, _⟩ ↦ hconn.dist_eq_zero_iff.mp hd |>.symm, ?_⟩
  rintro rfl
  exact ⟨H.dist_self, Nat.zero_le _, rfl⟩

/-- In a connected graph `H`, every `BFSLayerComponent` has nonempty `layerSet`. -/
theorem layerSet_nonempty (hconn : H.Connected) (t : BFSLayerComponent H r) :
    t.layerSet.Nonempty := by
  obtain ⟨⟨z, hz⟩, hzc⟩ := t.comp.exists_rep
  let p := hconn.geodesicWalk r z
  have hp : p.IsGeodesic := hconn.isGeodesic_geodesicWalk r z
  have hlen : t.level ≤ p.length := by simpa [p] using hz
  let w := p.getVert t.level
  have hdw : H.dist r w = t.level := by
    simpa [w, p] using hp.dist_getVert (Nat.zero_le t.level) hlen
  have hwalk : (H.induce {x : U | t.level ≤ H.dist r x}).Walk ⟨w, hdw.ge⟩ ⟨z, hz⟩ :=
    (p.drop t.level).induce {x : U | t.level ≤ H.dist r x} fun y hy ↦ by
      rw [Walk.mem_support_iff_exists_getVert] at hy
      obtain ⟨m, hmy, hm⟩ := hy
      rw [Walk.drop_getVert] at hmy
      rw [← hmy]
      have htm : t.level + m ≤ p.length := by
        rw [Walk.drop_length] at hm
        omega
      have hd_eq : H.dist r (p.getVert (t.level + m)) = t.level + m := by
        simpa [p] using hp.dist_getVert (Nat.zero_le _) htm
      change t.level ≤ H.dist r (p.getVert (t.level + m))
      omega
  have hreach : (H.induce {x : U | t.level ≤ H.dist r x}).Reachable ⟨w, hdw.ge⟩ ⟨z, hz⟩ :=
    ⟨hwalk⟩
  exact ⟨w, hdw, hdw.ge, (ConnectedComponent.eq.mpr hreach).trans hzc⟩

/-- If `u` at level `t.level - 1` is adjacent in `H` to some vertex `w ∈ t.layerSet`, then
`u ∈ t.parent.layerSet`. -/
theorem mem_parent_layerSet_of_adj {t : BFSLayerComponent H r} {u w : U}
    (hu : H.dist r u = t.level - 1) (hw : w ∈ t.layerSet) (hadj : H.Adj u w) :
    u ∈ t.parent.layerSet := by
  obtain ⟨_, hw_ge, hcw⟩ := hw
  refine ⟨hu, hu.ge, ?_⟩
  let ι : H.induce {x : U | t.level ≤ H.dist r x} →g
      H.induce {x : U | t.level - 1 ≤ H.dist r x} :=
    { toFun := fun x ↦ ⟨x.1, (Nat.sub_le t.level 1).trans x.2⟩, map_rel' := id }
  have hadj' : (H.induce {x : U | t.level - 1 ≤ H.dist r x}).Adj
      ⟨u, hu.ge⟩ ⟨w, (Nat.sub_le t.level 1).trans hw_ge⟩ := hadj
  have hreach : (H.induce {x : U | t.level - 1 ≤ H.dist r x}).connectedComponentMk
      ⟨u, hu.ge⟩ =
      (H.induce {x : U | t.level - 1 ≤ H.dist r x}).connectedComponentMk
        ⟨w, (Nat.sub_le t.level 1).trans hw_ge⟩ :=
    ConnectedComponent.eq.mpr hadj'.reachable
  have hmap : (H.induce {x : U | t.level - 1 ≤ H.dist r x}).connectedComponentMk
      ⟨w, (Nat.sub_le t.level 1).trans hw_ge⟩ =
      t.comp.map ι := by
    rw [← hcw, ConnectedComponent.map_mk ι ⟨w, hw_ge⟩]
    rfl
  exact hreach.trans hmap

end BFSLayerComponent

/-! ### 2. BFS Component Tree and Tree Decomposition -/

/-- Adjacency relation for the BFS component tree `bfsTree H r`: two layer components are
adjacent iff one is the parent of a positive-level component. -/
def bfsTreeAdj {U : Type u} (H : SimpleGraph U) (r : U)
    (t₁ t₂ : BFSLayerComponent H r) : Prop :=
  (t₁.level = t₂.level + 1 ∧ t₁.parent = t₂) ∨
    (t₂.level = t₁.level + 1 ∧ t₂.parent = t₁)

/-- Definitional expansion of `Papers.arxiv_2306_13282.bfsTreeAdj`. -/
theorem bfsTreeAdj_def {U : Type u} (H : SimpleGraph U) (r : U)
    (t₁ t₂ : BFSLayerComponent H r) :
    bfsTreeAdj H r t₁ t₂ =
      ((t₁.level = t₂.level + 1 ∧ t₁.parent = t₂) ∨
        (t₂.level = t₁.level + 1 ∧ t₂.parent = t₁)) := by rfl

/-- Characterization of `Papers.arxiv_2306_13282.bfsTreeAdj`. -/
@[simp, grind =]
theorem bfsTreeAdj_iff {U : Type u} {H : SimpleGraph U} {r : U}
    {t₁ t₂ : BFSLayerComponent H r} :
    bfsTreeAdj H r t₁ t₂ ↔
      (t₁.level = t₂.level + 1 ∧ t₁.parent = t₂) ∨
        (t₂.level = t₁.level + 1 ∧ t₂.parent = t₁) := Iff.rfl

/-- The BFS component tree `bfsTree H r` on `BFSLayerComponent H r`. -/
noncomputable def bfsTree {U : Type u} (H : SimpleGraph U) (r : U) :
    SimpleGraph (BFSLayerComponent H r) where
  Adj := bfsTreeAdj H r
  symm := ⟨fun _ _ h ↦ bfsTreeAdj_iff.mpr (bfsTreeAdj_iff.mp h).symm⟩
  loopless := ⟨fun t h ↦ by rcases h with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega⟩

/-- Definitional expansion of `Papers.arxiv_2306_13282.bfsTree`. -/
theorem bfsTree_def {U : Type u} (H : SimpleGraph U) (r : U) :
    bfsTree H r =
      { Adj := bfsTreeAdj H r
        symm := ⟨fun _ _ h ↦ bfsTreeAdj_iff.mpr (bfsTreeAdj_iff.mp h).symm⟩
        loopless := ⟨fun t h ↦ by rcases h with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega⟩ } := by rfl

/-- Adjacency characterization for `Papers.arxiv_2306_13282.bfsTree`. -/
@[simp, grind =]
theorem bfsTree_adj_iff {U : Type u} {H : SimpleGraph U} {r : U}
    {t₁ t₂ : BFSLayerComponent H r} :
    (bfsTree H r).Adj t₁ t₂ ↔
      (t₁.level = t₂.level + 1 ∧ t₁.parent = t₂) ∨
        (t₂.level = t₁.level + 1 ∧ t₂.parent = t₁) := Iff.rfl

/-- Refined BFS tree-decomposition bags $W'_t = A_t \cup \{u \in A_{\mathrm{parent}(t)} \mid
\exists w \in A_t,\, H.\mathrm{Adj}\, u\, w\}$ (empty cross-term when `t.level = 0`). -/
def bfsBag {U : Type u} (H : SimpleGraph U) (r : U)
    (t : BFSLayerComponent H r) : Set U :=
  t.layerSet ∪ {u : U | 0 < t.level ∧ u ∈ t.parent.layerSet ∧ ∃ w ∈ t.layerSet, H.Adj u w}

/-- Definitional expansion of `Papers.arxiv_2306_13282.bfsBag`. -/
theorem bfsBag_def {U : Type u} (H : SimpleGraph U) (r : U)
    (t : BFSLayerComponent H r) :
    bfsBag H r t =
      t.layerSet ∪ {u : U | 0 < t.level ∧ u ∈ t.parent.layerSet ∧ ∃ w ∈ t.layerSet, H.Adj u w} :=
  by rfl

/-- Membership characterization for `Papers.arxiv_2306_13282.bfsBag`. -/
@[simp, grind =]
theorem mem_bfsBag_iff {U : Type u} {H : SimpleGraph U} {r : U}
    {t : BFSLayerComponent H r} {u : U} :
    u ∈ bfsBag H r t ↔
      u ∈ t.layerSet ∨
        (0 < t.level ∧ u ∈ t.parent.layerSet ∧ ∃ w ∈ t.layerSet, H.Adj u w) := Iff.rfl

/-- When `H` is connected, `bfsTree H r` is a tree. -/
theorem isTree_bfsTree {U : Type u} {H : SimpleGraph U} (hconn : H.Connected) (r : U) :
    (bfsTree H r).IsTree := by
  refine ⟨?_, ?_⟩
  · have hreach : ∀ t : BFSLayerComponent H r,
        (bfsTree H r).Reachable (BFSLayerComponent.root H r) t := by
      intro t
      induction hn : t.level using Nat.strong_induction_on generalizing t with
      | _ n ih =>
        by_cases hn0 : n = 0
        · rw [BFSLayerComponent.eq_root_of_level_eq_zero hconn (hn.trans hn0)]
        · have hlt : t.parent.level < n := by
            rw [BFSLayerComponent.parent_level, hn]
            omega
          have hadj : (bfsTree H r).Adj t.parent t := by
            rw [bfsTree_adj_iff]
            exact Or.inr ⟨by rw [BFSLayerComponent.parent_level]; omega, rfl⟩
          exact (ih t.parent.level hlt t.parent rfl).trans hadj.reachable
    exact (connected_iff _).mpr ⟨fun t₁ t₂ ↦ (hreach t₁).symm.trans (hreach t₂),
      ⟨BFSLayerComponent.root H r⟩⟩
  · refine isAcyclic_of_forall_adj_le_eq (G := bfsTree H r) BFSLayerComponent.level ?_
    intro v u w hvu hvw hle_u hle_w
    rw [bfsTree_adj_iff] at hvu hvw
    rcases hvu with ⟨hl₁, hp₁⟩ | ⟨hl₁, _⟩
    · rcases hvw with ⟨_, hp₂⟩ | ⟨hl₂, _⟩
      · exact hp₁.symm.trans hp₂
      · omega
    · omega

/-- When `H` is connected, `(bfsTree H r, bfsBag H r)` is a tree decomposition of `H`. -/
theorem isTreeDecomposition_bfsBag {U : Type u} {H : SimpleGraph U}
    (hconn : H.Connected) (r : U) :
    H.IsTreeDecomposition (bfsTree H r) (bfsBag H r) := by
  refine ⟨isTree_bfsTree hconn r, ?_, ?_, ?_⟩
  · ext w
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨BFSLayerComponent.ofVertex H r w,
      Or.inl (BFSLayerComponent.mem_layerSet_ofVertex H r w)⟩
  · intro u v hadj
    rcases (Adj.diff_dist_adj hadj (u := r)) with heq | hsucc | hpred
    · set t := BFSLayerComponent.ofVertex H r u
      have hu : u ∈ t.layerSet := BFSLayerComponent.mem_layerSet_ofVertex H r u
      have hv : v ∈ t.layerSet := by
        refine ⟨heq, show t.level ≤ H.dist r v from heq.symm.le, ?_⟩
        have hadj' : (H.induce {x : U | H.dist r u ≤ H.dist r x}).Adj
            ⟨u, show H.dist r u ≤ H.dist r u from le_rfl⟩
            ⟨v, show H.dist r u ≤ H.dist r v from heq.symm.le⟩ := hadj
        exact (ConnectedComponent.eq.mpr hadj'.reachable).symm
      exact ⟨t, Or.inl hu, Or.inl hv⟩
    · set t := BFSLayerComponent.ofVertex H r v
      have ht_pos : 0 < t.level := by
        rw [BFSLayerComponent.ofVertex_level, hsucc]
        exact Nat.succ_pos _
      have hv : v ∈ t.layerSet := BFSLayerComponent.mem_layerSet_ofVertex H r v
      have hu_dist : H.dist r u = t.level - 1 := by
        rw [BFSLayerComponent.ofVertex_level]
        omega
      have hu : u ∈ t.parent.layerSet :=
        BFSLayerComponent.mem_parent_layerSet_of_adj hu_dist hv hadj
      exact ⟨t, Or.inr ⟨ht_pos, hu, v, hv, hadj⟩, Or.inl hv⟩
    · set t := BFSLayerComponent.ofVertex H r u
      have ht_pos : 0 < t.level := by
        rw [BFSLayerComponent.ofVertex_level]
        by_contra! h0
        have hu_zero : H.dist r u = 0 := Nat.le_zero.mp h0
        have hv_zero : H.dist r v = 0 := by rw [hpred, hu_zero]
        have hur : u = r := hconn.dist_eq_zero_iff.mp (H.dist_comm.trans hu_zero)
        have hvr : v = r := hconn.dist_eq_zero_iff.mp (H.dist_comm.trans hv_zero)
        exact hadj.ne (hur.trans hvr.symm)
      have hu : u ∈ t.layerSet := BFSLayerComponent.mem_layerSet_ofVertex H r u
      have hv_dist : H.dist r v = t.level - 1 := by
        rw [BFSLayerComponent.ofVertex_level]
        exact hpred
      have hv : v ∈ t.parent.layerSet :=
        BFSLayerComponent.mem_parent_layerSet_of_adj hv_dist hu hadj.symm
      exact ⟨t, Or.inl hu, Or.inr ⟨ht_pos, hv, u, hu, hadj.symm⟩⟩
  · intro w
    let t₀ := BFSLayerComponent.ofVertex H r w
    have hw₀ : w ∈ bfsBag H r t₀ := Or.inl (BFSLayerComponent.mem_layerSet_ofVertex H r w)
    have hreach : ∀ t : {s : BFSLayerComponent H r | w ∈ bfsBag H r s},
        ((bfsTree H r).induce {s | w ∈ bfsBag H r s}).Reachable t ⟨t₀, hw₀⟩ := by
      rintro ⟨t, ht⟩
      rcases mem_bfsBag_iff.mp ht with hlayer | ⟨ht_pos, hparent, _⟩
      · have hteq : t = t₀ :=
          BFSLayerComponent.eq_of_mem_layerSet hlayer
            (BFSLayerComponent.mem_layerSet_ofVertex H r w)
        subst hteq
        rfl
      · have hpeq : t.parent = t₀ :=
          BFSLayerComponent.eq_of_mem_layerSet hparent
            (BFSLayerComponent.mem_layerSet_ofVertex H r w)
        have hadj_tree : ((bfsTree H r).induce {s | w ∈ bfsBag H r s}).Adj
            ⟨t, ht⟩ ⟨t₀, hw₀⟩ := by
          change (bfsTree H r).Adj t t₀
          rw [bfsTree_adj_iff]
          exact Or.inl ⟨by rw [← hpeq, BFSLayerComponent.parent_level]; omega, hpeq⟩
        exact hadj_tree.reachable
    intro t₁ t₂
    exact (hreach t₁).trans (hreach t₂).symm

end BFSLayerComponents

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section BFSWitnesses

/-- Positive witness for `bfsBag` and `isTreeDecomposition_bfsBag`: on `pathGraph 3` rooted at
`0`, `(bfsTree (pathGraph 3) 0, bfsBag (pathGraph 3) 0)` is a tree decomposition, and the root `0`
lies in the root bag while `2` does not. -/
theorem bfsBag_witness_pathGraph_three :
    (pathGraph 3).IsTreeDecomposition (bfsTree (pathGraph 3) 0) (bfsBag (pathGraph 3) 0) ∧
      (0 : Fin 3) ∈ bfsBag (pathGraph 3) 0 (BFSLayerComponent.root (pathGraph 3) 0) ∧
      (2 : Fin 3) ∉ bfsBag (pathGraph 3) 0 (BFSLayerComponent.root (pathGraph 3) 0) := by
  have hconn : (pathGraph 3).Connected := (isTree_pathGraph.mpr (by omega)).connected
  have hroot : (BFSLayerComponent.root (pathGraph 3) (0 : Fin 3)).layerSet = {(0 : Fin 3)} :=
    BFSLayerComponent.layerSet_root hconn
  refine ⟨isTreeDecomposition_bfsBag hconn 0, ?_⟩
  simp only [mem_bfsBag_iff, hroot, BFSLayerComponent.root_level, Nat.lt_irrefl, false_and,
    or_false, Set.mem_singleton_iff]
  decide

/-- Negative witness for `isTree_bfsTree`: on the disconnected edgeless graph
`⊥ : SimpleGraph (Fin 2)`, `bfsTree (⊥ : SimpleGraph (Fin 2)) 0` is not connected. -/
theorem not_connected_bfsTree_bot_fin_two :
    ¬ (bfsTree (⊥ : SimpleGraph (Fin 2)) 0).Connected := by
  intro hconn
  have hlevel_zero : ∀ t : BFSLayerComponent (⊥ : SimpleGraph (Fin 2)) 0, t.level = 0 := by
    intro t
    obtain ⟨⟨z, hz⟩, _⟩ := t.comp.exists_rep
    have hz0 : (⊥ : SimpleGraph (Fin 2)).dist 0 z = 0 := by
      by_cases h0z : z = 0
      · subst h0z; simp
      · exact dist_eq_zero_of_not_reachable fun ⟨q⟩ ↦ by
          cases q with
          | nil => exact h0z rfl
          | cons hadj _ => exact hadj
    change t.level ≤ (⊥ : SimpleGraph (Fin 2)).dist 0 z at hz
    omega
  have hall_eq : ∀ {a b : BFSLayerComponent (⊥ : SimpleGraph (Fin 2)) 0},
      (bfsTree (⊥ : SimpleGraph (Fin 2)) 0).Walk a b → a = b := by
    intro a b w
    cases w with
    | nil => rfl
    | @cons _ next _ hadj _ =>
      rw [bfsTree_adj_iff] at hadj
      have ha0 := hlevel_zero a
      have hn0 := hlevel_zero next
      rcases hadj with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega
  let t₀ := BFSLayerComponent.ofVertex (⊥ : SimpleGraph (Fin 2)) 0 0
  let t₁ := BFSLayerComponent.ofVertex (⊥ : SimpleGraph (Fin 2)) 0 1
  obtain ⟨w⟩ := hconn t₀ t₁
  have heq : t₀ = t₁ := hall_eq w
  have h1 : (1 : Fin 2) ∈ t₀.layerSet :=
    heq ▸ BFSLayerComponent.mem_layerSet_ofVertex (⊥ : SimpleGraph (Fin 2)) 0 1
  obtain ⟨_, _, hcomp⟩ := BFSLayerComponent.mem_layerSet_iff.mp h1
  have h0 : (0 : Fin 2) ∈ t₀.layerSet :=
    BFSLayerComponent.mem_layerSet_ofVertex (⊥ : SimpleGraph (Fin 2)) 0 0
  obtain ⟨_, _, hcomp0⟩ := BFSLayerComponent.mem_layerSet_iff.mp h0
  obtain ⟨q⟩ := ConnectedComponent.exact (hcomp0.trans hcomp.symm)
  let q' := q.map (Embedding.induce _).toHom
  cases q' with
  | cons hadj _ => exact hadj

end BFSWitnesses

end Papers.arxiv_2306_13282
