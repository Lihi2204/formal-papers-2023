module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Hoppe, Michael T. Schaub,
   "Representing Edge Flows on Graphs via Sparse Cell Complexes", arXiv:2309.01632,
   https://arxiv.org/abs/2309.01632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Regular 2-Dimensional Cell Complexes and Boundary Operators

This module formalizes the combinatorial cell complex carriers, edge orientations, simple-cycle
2-cells, and boundary operators `B₁`, `B₂` from Section 2 (`sec:background`, `main.tex:141-190`)
and Appendix A (`fig:cc-illustration`, `main.tex:562-583`) of Josef Hoppe and Michael T. Schaub,
*Representing Edge Flows on Graphs via Sparse Cell Complexes* (`arXiv:2309.01632`).

## Main definitions

- `Papers.arxiv_2309_01632.EdgeOrientation`: a choice of reference dart for every undirected
  edge of a simple graph `G`.
- `Papers.arxiv_2309_01632.reorientFlow`: isometric change of edge reference orientation.
- `Papers.arxiv_2309_01632.OrientedSimpleCycle`: an oriented polygonal 2-cell represented by a
  duplicate-free cyclic list of at least 3 consecutively adjacent vertices in `G`.
- `Papers.arxiv_2309_01632.CellComplex2`: a finite regular 2-dimensional cell complex extending
  a simple graph `G` with pairwise-distinct polygonal 2-cells.
- `Papers.arxiv_2309_01632.boundaryMatrix1`, `Papers.arxiv_2309_01632.boundaryLin1`,
  `CellComplex2.boundaryMatrix2`, `CellComplex2.boundaryLin2`: 1- and 2-boundary operators.

## Main results

- `OrientedSimpleCycle.boundaryVec_reverse`, `OrientedSimpleCycle.boundaryVec_rotate`:
  orientation reversal negates and cyclic shifting preserves the boundary vector.
- `CellComplex2.boundaryMatrix1_mul_boundaryMatrix2`: chain-complex identity `B₁ B₂ = 0`.
- `appendixA_boundaryMatrix1_mul_boundaryMatrix2`, `appendixA_B1_mul_B2`: instantiation of
  `boundaryMatrix1` and `CellComplex2.boundaryMatrix2` on `appendixAGraph` and concrete
  verification of `B₁ B₂ = 0` for the 5-node, 6-edge, 2-cell complex of Appendix A
  (`fig:cc-illustration`, `main.tex:567-583`).
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators InnerProductSpace Matrix

section EdgeOrientations

variable {V : Type*}

/-- A reference orientation on a simple graph `G` selects one directed dart for each undirected
edge in `G.edgeSet`. -/
@[ext]
structure EdgeOrientation (G : SimpleGraph V) where
  /-- The chosen reference dart for each edge of `G`. -/
  dart : G.edgeSet → G.Dart
  /-- The reference dart projects back to the same undirected edge. -/
  dart_edge : ∀ e : G.edgeSet, (dart e).edge = e.1

/-- Flipping every reference dart of an edge orientation. -/
def EdgeOrientation.rev {G : SimpleGraph V} (O : EdgeOrientation G) : EdgeOrientation G where
  dart e := (O.dart e).symm
  dart_edge e := by
    rw [SimpleGraph.Dart.edge_symm]
    exact O.dart_edge e

/-- Every undirected edge of `G` has a representing dart. -/
theorem exists_dart_edge_eq {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ d : G.Dart, d.edge = e.1 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v => exact ⟨⟨(u, v), hs⟩, rfl⟩

/-- Any simple graph admits a reference orientation. -/
noncomputable def EdgeOrientation.arbitrary (G : SimpleGraph V) : EdgeOrientation G where
  dart e := (exists_dart_edge_eq e).choose
  dart_edge e := (exists_dart_edge_eq e).choose_spec

/-- Every dart either equals the reference dart of its edge or its reversal. -/
theorem EdgeOrientation.eq_or_eq_symm {G : SimpleGraph V} (O : EdgeOrientation G)
    (d : G.Dart) (e : G.edgeSet) (he : d.edge = e.1) :
    d = O.dart e ∨ d = (O.dart e).symm := by
  have h1 : d.edge = (O.dart e).edge := he.trans (O.dart_edge e).symm
  have h2 : s(d.fst, d.snd) = s((O.dart e).fst, (O.dart e).snd) := h1
  rcases Sym2.eq_iff.mp h2 with ⟨hf, hs⟩ | ⟨hf, hs⟩
  · left
    exact SimpleGraph.Dart.ext _ _ (Prod.ext hf hs)
  · right
    exact SimpleGraph.Dart.ext _ _ (Prod.ext hf hs)

/-- A dart cannot equal its own reversal in a simple graph. -/
theorem dart_ne_symm {G : SimpleGraph V} (d : G.Dart) : d ≠ d.symm := by
  intro h
  have hf : d.fst = d.snd := congrArg (fun x : G.Dart ↦ x.fst) h
  exact G.ne_of_adj d.adj hf

/-- The sign (`1` or `-1`) relating two reference orientations on each edge. -/
noncomputable def orientationSign {G : SimpleGraph V}
    (O₁ O₂ : EdgeOrientation G) (e : G.edgeSet) : ℝ := by
  classical
  exact if O₁.dart e = O₂.dart e then 1 else -1

/-- The orientation sign is `1` when two orientations agree on edge `e`. -/
theorem orientationSign_eq_one_of_eq {G : SimpleGraph V}
    {O₁ O₂ : EdgeOrientation G} {e : G.edgeSet} (h : O₁.dart e = O₂.dart e) :
    orientationSign O₁ O₂ e = 1 := by
  classical
  simp [orientationSign, h]

/-- The orientation sign is `-1` when two orientations disagree on edge `e`. -/
theorem orientationSign_eq_neg_one_of_ne {G : SimpleGraph V}
    {O₁ O₂ : EdgeOrientation G} {e : G.edgeSet} (h : O₁.dart e ≠ O₂.dart e) :
    orientationSign O₁ O₂ e = -1 := by
  classical
  simp [orientationSign, h]

/-- The orientation sign is always `1` or `-1`. -/
theorem orientationSign_eq_one_or_neg_one {G : SimpleGraph V}
    (O₁ O₂ : EdgeOrientation G) (e : G.edgeSet) :
    orientationSign O₁ O₂ e = 1 ∨ orientationSign O₁ O₂ e = -1 := by
  classical
  unfold orientationSign
  split_ifs <;> simp

/-- The square of an orientation sign is `1`. -/
@[simp]
theorem orientationSign_sq {G : SimpleGraph V} (O₁ O₂ : EdgeOrientation G) (e : G.edgeSet) :
    orientationSign O₁ O₂ e ^ 2 = 1 := by
  rcases orientationSign_eq_one_or_neg_one O₁ O₂ e with h | h <;> simp [h]

/-- Multiplying an orientation sign by itself gives `1`. -/
@[simp]
theorem orientationSign_mul_self {G : SimpleGraph V}
    (O₁ O₂ : EdgeOrientation G) (e : G.edgeSet) :
    orientationSign O₁ O₂ e * orientationSign O₁ O₂ e = 1 := by
  rcases orientationSign_eq_one_or_neg_one O₁ O₂ e with h | h <;> simp [h]

/-- Orientation sign is symmetric in the two orientations. -/
theorem orientationSign_symm {G : SimpleGraph V} (O₁ O₂ : EdgeOrientation G) (e : G.edgeSet) :
    orientationSign O₁ O₂ e = orientationSign O₂ O₁ e := by
  classical
  unfold orientationSign
  by_cases h : O₁.dart e = O₂.dart e
  · simp [h]
  · simp [h, Ne.symm h]

/-- Reorienting an edge flow from reference orientation `O₁` to `O₂` multiplies each edge entry
by `±1`, forming a linear isometry of `EuclideanSpace ℝ G.edgeSet`. -/
noncomputable def reorientFlow {G : SimpleGraph V} [Fintype G.edgeSet]
    (O₁ O₂ : EdgeOrientation G) :
    EuclideanSpace ℝ G.edgeSet ≃ₗᵢ[ℝ] EuclideanSpace ℝ G.edgeSet where
  toFun f := WithLp.toLp 2 fun e ↦ orientationSign O₁ O₂ e * f e
  map_add' f g := by
    ext e
    simp [mul_add]
  map_smul' c f := by
    ext e
    simp [mul_left_comm]
  invFun f := WithLp.toLp 2 fun e ↦ orientationSign O₁ O₂ e * f e
  left_inv f := by
    ext e
    change orientationSign O₁ O₂ e * (orientationSign O₁ O₂ e * f e) = f e
    rw [← mul_assoc, orientationSign_mul_self, one_mul]
  right_inv f := by
    ext e
    change orientationSign O₁ O₂ e * (orientationSign O₁ O₂ e * f e) = f e
    rw [← mul_assoc, orientationSign_mul_self, one_mul]
  norm_map' f := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change ‖orientationSign O₁ O₂ e * f e‖ ^ 2 = ‖f e‖ ^ 2
    rcases orientationSign_eq_one_or_neg_one O₁ O₂ e with h | h <;> simp [h]

/-- Pointwise evaluation of `reorientFlow`. -/
theorem reorientFlow_apply {G : SimpleGraph V} [Fintype G.edgeSet]
    (O₁ O₂ : EdgeOrientation G) (f : EuclideanSpace ℝ G.edgeSet) (e : G.edgeSet) :
    reorientFlow O₁ O₂ f e = orientationSign O₁ O₂ e * f e := by
  rfl

end EdgeOrientations

section SimpleCycles

variable {V : Type*}

/-- An oriented 2-cell (polygonal face) in a simple graph `G`, defined by a non-intersecting
closed path (simple cycle) of at least three vertices (`main.tex:150, 164-166`). -/
@[ext]
structure OrientedSimpleCycle (G : SimpleGraph V) where
  /-- Cyclic sequence of distinct vertices around the boundary of the 2-cell. -/
  verts : List V
  /-- Every simple cycle in a simple graph has length at least 3. -/
  length_ge_three : 3 ≤ verts.length
  /-- The cycle does not repeat any vertex. -/
  nodup : verts.Nodup
  /-- Consecutive vertices along the cycle (wrapping around) are adjacent in `G`. -/
  adj_cycle : ∀ i : Fin verts.length,
    G.Adj verts[i] (verts[(i.val + 1) % verts.length]'(Nat.mod_lt _ (by omega)))

namespace OrientedSimpleCycle

variable {G : SimpleGraph V}

/-- Every simple cycle has positive length. -/
theorem length_pos (c : OrientedSimpleCycle G) : 0 < c.verts.length := by
  have := c.length_ge_three
  omega

/-- The successor index modulo the cycle length. -/
@[expose] def nextIdx (c : OrientedSimpleCycle G) (i : Fin c.verts.length) : Fin c.verts.length :=
  ⟨(i.val + 1) % c.verts.length, Nat.mod_lt _ c.length_pos⟩

/-- Value of the successor index `c.nextIdx i`. -/
theorem val_nextIdx (c : OrientedSimpleCycle G) (i : Fin c.verts.length) :
    (c.nextIdx i).val = (i.val + 1) % c.verts.length := by rfl

/-- The `i`-th oriented dart traversed along the boundary of `c`. -/
def stepDart (c : OrientedSimpleCycle G) (i : Fin c.verts.length) : G.Dart :=
  ⟨(c.verts[i], c.verts[c.nextIdx i]), c.adj_cycle i⟩

/-- The source vertex of the `i`-th step dart. -/
theorem stepDart_fst (c : OrientedSimpleCycle G) (i : Fin c.verts.length) :
    (c.stepDart i).fst = c.verts[i] := by rfl

/-- The target vertex of the `i`-th step dart. -/
theorem stepDart_snd (c : OrientedSimpleCycle G) (i : Fin c.verts.length) :
    (c.stepDart i).snd = c.verts[c.nextIdx i] := by rfl

/-- The `i`-th undirected edge traversed along the boundary of `c`. -/
@[expose] def stepEdge (c : OrientedSimpleCycle G) (i : Fin c.verts.length) : G.edgeSet :=
  ⟨(c.stepDart i).edge, (c.stepDart i).edge_mem⟩

/-- The unoriented set of undirected edges forming the boundary of `c`. -/
def edgeSetOf (c : OrientedSimpleCycle G) : Set (Sym2 V) :=
  {e | ∃ i : Fin c.verts.length, (c.stepDart i).edge = e}

/-- Membership characterization for `OrientedSimpleCycle.edgeSetOf`. -/
theorem mem_edgeSetOf_iff (c : OrientedSimpleCycle G) (e : Sym2 V) :
    e ∈ c.edgeSetOf ↔ ∃ i : Fin c.verts.length, (c.stepDart i).edge = e := by rfl

/-- A simple cycle traverses each undirected edge at most once. -/
theorem stepEdge_injective (c : OrientedSimpleCycle G) :
    Function.Injective c.stepEdge := by
  intro i j hij
  have hsym : s(c.verts[i], c.verts[c.nextIdx i]) = s(c.verts[j], c.verts[c.nextIdx j]) :=
    congrArg Subtype.val hij
  have hinj := List.nodup_iff_injective_getElem.mp c.nodup
  have hlen : 3 ≤ c.verts.length := c.length_ge_three
  rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hinj h1
  · exfalso
    have hi : i = c.nextIdx j := hinj h1
    have hj : j = c.nextIdx i := hinj h2.symm
    have hiv : i.val = (j.val + 1) % c.verts.length := congrArg Fin.val hi
    have hjv : j.val = (i.val + 1) % c.verts.length := congrArg Fin.val hj
    have hiLt := i.isLt
    have hjLt := j.isLt
    by_cases h1' : i.val + 1 = c.verts.length
    · rw [h1', Nat.mod_self] at hjv
      rw [hjv, zero_add, Nat.mod_eq_of_lt (by omega)] at hiv
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hjv
      by_cases h2' : j.val + 1 = c.verts.length
      · rw [h2', Nat.mod_self] at hiv
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hiv
        omega

/-- Reversing the orientation of a simple cycle reverses its vertex list. -/
@[expose] def reverse (c : OrientedSimpleCycle G) : OrientedSimpleCycle G where
  verts := c.verts.reverse
  length_ge_three := by simpa using c.length_ge_three
  nodup := List.nodup_reverse.mpr c.nodup
  adj_cycle i := by
    have hm : 0 < c.verts.length := c.length_pos
    have hi : i.val < c.verts.length := by simpa using i.isLt
    simp only [List.getElem_reverse, List.length_reverse]
    by_cases hlast : i.val + 1 = c.verts.length
    · have hmod : (i.val + 1) % c.verts.length = 0 := by rw [hlast, Nat.mod_self]
      have hidx1 : c.verts.length - 1 - i.val = 0 := by omega
      have hidx2 : c.verts.length - 1 - (i.val + 1) % c.verts.length = c.verts.length - 1 := by
        rw [hmod]; omega
      have hadj := (c.adj_cycle ⟨c.verts.length - 1, by omega⟩).symm
      have hwrap : (c.verts.length - 1 + 1) % c.verts.length = 0 := by
        rw [Nat.sub_add_cancel hm, Nat.mod_self]
      simpa [hidx1, hidx2, hwrap] using hadj
    · have hmod : (i.val + 1) % c.verts.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hj : c.verts.length - 1 - (i.val + 1) < c.verts.length := by omega
      have hadj := (c.adj_cycle ⟨c.verts.length - 1 - (i.val + 1), hj⟩).symm
      have hstep : (c.verts.length - 1 - (i.val + 1) + 1) % c.verts.length =
          c.verts.length - 1 - i.val := by
        rw [show c.verts.length - 1 - (i.val + 1) + 1 = c.verts.length - 1 - i.val by omega]
        exact Nat.mod_eq_of_lt (by omega)
      simpa [hmod, hstep] using hadj

/-- Cyclically rotating the starting vertex of a simple cycle by `k` steps. -/
@[expose] def rotate (c : OrientedSimpleCycle G) (k : ℕ) : OrientedSimpleCycle G where
  verts := c.verts.rotate k
  length_ge_three := by simpa using c.length_ge_three
  nodup := List.nodup_rotate.mpr c.nodup
  adj_cycle i := by
    have hm : 0 < c.verts.length := c.length_pos
    have hi : i.val < c.verts.length := by simpa using i.isLt
    have hnext_lt : (i.val + 1) % c.verts.length < c.verts.length := Nat.mod_lt _ hm
    have h1 : (c.verts.rotate k)[i.val]'(by simpa using hi) =
        c.verts[(i.val + k) % c.verts.length]'(Nat.mod_lt _ hm) :=
      List.getElem_rotate c.verts k i.val (by simpa using hi)
    have h2 : (c.verts.rotate k)[(i.val + 1) % c.verts.length]'(by simpa using hnext_lt) =
        c.verts[((i.val + 1) % c.verts.length + k) % c.verts.length]'(Nat.mod_lt _ hm) :=
      List.getElem_rotate c.verts k ((i.val + 1) % c.verts.length) (by simpa using hnext_lt)
    have hmod : ((i.val + 1) % c.verts.length + k) % c.verts.length =
        ((i.val + k) % c.verts.length + 1) % c.verts.length := by
      simp only [Nat.mod_add_mod]
      rw [Nat.add_right_comm]
    change G.Adj ((c.verts.rotate k)[i.val]'(by simpa using hi))
      ((c.verts.rotate k)[(i.val + 1) % (c.verts.rotate k).length]'(Nat.mod_lt _ (by simp [hm])))
    simp only [List.length_rotate]
    rw [h1, h2]
    have hadj := c.adj_cycle ⟨(i.val + k) % c.verts.length, Nat.mod_lt _ hm⟩
    simp only [Fin.getElem_fin] at hadj
    simpa only [hmod] using hadj

/-- The boundary 1-chain `∂₂(c) ∈ ℝ^E` of an oriented simple cycle `c` with respect to reference
orientation `O` (`main.tex:185`). -/
noncomputable def boundaryVec (O : EdgeOrientation G)
    (c : OrientedSimpleCycle G) : EuclideanSpace ℝ G.edgeSet := by
  classical
  exact WithLp.toLp 2 fun e : G.edgeSet ↦
    ∑ i : Fin c.verts.length,
      if c.stepDart i = O.dart e then (1 : ℝ)
      else if c.stepDart i = (O.dart e).symm then (-1 : ℝ)
      else 0

/-- If `c` traverses edge `e` in its reference orientation, `∂₂(c)(e) = 1`. -/
theorem boundaryVec_apply_of_stepDart_eq (O : EdgeOrientation G)
    (c : OrientedSimpleCycle G) {i : Fin c.verts.length} {e : G.edgeSet}
    (h : c.stepDart i = O.dart e) : c.boundaryVec O e = 1 := by
  classical
  change (∑ j : Fin c.verts.length,
    if c.stepDart j = O.dart e then (1 : ℝ)
    else if c.stepDart j = (O.dart e).symm then (-1 : ℝ)
    else 0) = 1
  rw [Finset.sum_eq_single i]
  · simp [h]
  · intro j _ hj
    have hne_edge : c.stepEdge j ≠ c.stepEdge i := fun heq ↦ hj (c.stepEdge_injective heq)
    have hne1 : c.stepDart j ≠ O.dart e := by
      intro hd
      apply hne_edge
      ext
      simp [stepEdge, hd, h]
    have hne2 : c.stepDart j ≠ (O.dart e).symm := by
      intro hd
      apply hne_edge
      ext
      simp [stepEdge, hd, h]
    simp [hne1, hne2]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- If `c` traverses edge `e` opposite its reference orientation, `∂₂(c)(e) = -1`. -/
theorem boundaryVec_apply_of_stepDart_symm (O : EdgeOrientation G)
    (c : OrientedSimpleCycle G) {i : Fin c.verts.length} {e : G.edgeSet}
    (h : c.stepDart i = (O.dart e).symm) : c.boundaryVec O e = -1 := by
  classical
  change (∑ j : Fin c.verts.length,
    if c.stepDart j = O.dart e then (1 : ℝ)
    else if c.stepDart j = (O.dart e).symm then (-1 : ℝ)
    else 0) = -1
  rw [Finset.sum_eq_single i]
  · have hne : (O.dart e).symm ≠ O.dart e := (dart_ne_symm (O.dart e)).symm
    simp [h, hne]
  · intro j _ hj
    have hne_edge : c.stepEdge j ≠ c.stepEdge i := fun heq ↦ hj (c.stepEdge_injective heq)
    have hne1 : c.stepDart j ≠ O.dart e := by
      intro hd
      apply hne_edge
      ext
      simp [stepEdge, hd, h]
    have hne2 : c.stepDart j ≠ (O.dart e).symm := by
      intro hd
      apply hne_edge
      ext
      simp [stepEdge, hd, h]
    simp [hne1, hne2]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- If `c` does not traverse edge `e`, then `∂₂(c)(e) = 0`. -/
theorem boundaryVec_apply_of_not_mem (O : EdgeOrientation G)
    (c : OrientedSimpleCycle G) {e : G.edgeSet}
    (h : ∀ i : Fin c.verts.length, c.stepEdge i ≠ e) : c.boundaryVec O e = 0 := by
  classical
  change (∑ j : Fin c.verts.length,
    if c.stepDart j = O.dart e then (1 : ℝ)
    else if c.stepDart j = (O.dart e).symm then (-1 : ℝ)
    else 0) = 0
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne1 : c.stepDart j ≠ O.dart e := by
    intro hd
    apply h j
    ext
    simp [stepEdge, hd, O.dart_edge e]
  have hne2 : c.stepDart j ≠ (O.dart e).symm := by
    intro hd
    apply h j
    ext
    simp [stepEdge, hd, O.dart_edge e]
  simp [hne1, hne2]

/-- Every coordinate of a simple cycle boundary vector lies in `{-1, 0, 1}`. -/
theorem boundaryVec_apply_trichotomy (O : EdgeOrientation G)
    (c : OrientedSimpleCycle G) (e : G.edgeSet) :
    c.boundaryVec O e = 1 ∨ c.boundaryVec O e = -1 ∨ c.boundaryVec O e = 0 := by
  by_cases hex : ∃ i : Fin c.verts.length, c.stepEdge i = e
  · obtain ⟨i, hi⟩ := hex
    have hedge : (c.stepDart i).edge = e.1 := congrArg Subtype.val hi
    rcases O.eq_or_eq_symm (c.stepDart i) e hedge with hd | hd
    · exact Or.inl (c.boundaryVec_apply_of_stepDart_eq O hd)
    · exact Or.inr (Or.inl (c.boundaryVec_apply_of_stepDart_symm O hd))
  · push Not at hex
    exact Or.inr (Or.inr (c.boundaryVec_apply_of_not_mem O hex))

/-- Reorienting edges conjugates `boundaryVec` by `reorientFlow`. -/
theorem boundaryVec_reorient [Fintype G.edgeSet] (O₁ O₂ : EdgeOrientation G)
    (c : OrientedSimpleCycle G) :
    c.boundaryVec O₂ = reorientFlow O₁ O₂ (c.boundaryVec O₁) := by
  classical
  ext e
  rw [reorientFlow_apply]
  unfold orientationSign
  by_cases hEq : O₁.dart e = O₂.dart e
  · simp only [hEq, ↓reduceIte, one_mul]
    by_cases hex : ∃ i, c.stepEdge i = e
    · obtain ⟨i, hi⟩ := hex
      rcases O₂.eq_or_eq_symm (c.stepDart i) e (congrArg Subtype.val hi) with hd | hd
      · rw [c.boundaryVec_apply_of_stepDart_eq O₂ hd,
          c.boundaryVec_apply_of_stepDart_eq O₁ (hd.trans hEq.symm)]
      · rw [c.boundaryVec_apply_of_stepDart_symm O₂ hd,
          c.boundaryVec_apply_of_stepDart_symm O₁ (by rw [hEq]; exact hd)]
    · push Not at hex
      rw [c.boundaryVec_apply_of_not_mem O₂ hex, c.boundaryVec_apply_of_not_mem O₁ hex]
  · have hSymm : O₂.dart e = (O₁.dart e).symm := by
      rcases O₁.eq_or_eq_symm (O₂.dart e) e (O₂.dart_edge e) with h | h
      · exact absurd h.symm hEq
      · exact h
    simp only [hEq, ↓reduceIte, neg_one_mul]
    by_cases hex : ∃ i, c.stepEdge i = e
    · obtain ⟨i, hi⟩ := hex
      rcases O₁.eq_or_eq_symm (c.stepDart i) e (congrArg Subtype.val hi) with hd | hd
      · rw [c.boundaryVec_apply_of_stepDart_eq O₁ hd]
        have hd2 : c.stepDart i = (O₂.dart e).symm := by
          rw [hSymm, SimpleGraph.Dart.symm_symm]
          exact hd
        rw [c.boundaryVec_apply_of_stepDart_symm O₂ hd2]
      · rw [c.boundaryVec_apply_of_stepDart_symm O₁ hd]
        have hd2 : c.stepDart i = O₂.dart e := by
          rw [hSymm]
          exact hd
        rw [c.boundaryVec_apply_of_stepDart_eq O₂ hd2, neg_neg]
    · push Not at hex
      rw [c.boundaryVec_apply_of_not_mem O₂ hex, c.boundaryVec_apply_of_not_mem O₁ hex, neg_zero]

/-- Reversing a simple cycle negates its boundary vector (`main.tex:166, 172`). -/
theorem boundaryVec_reverse (O : EdgeOrientation G)
    (c : OrientedSimpleCycle G) :
    c.reverse.boundaryVec O = -c.boundaryVec O := by
  classical
  have hm : 0 < c.verts.length := c.length_pos
  let eIdx : Fin c.verts.length ≃ Fin c.reverse.verts.length :=
    { toFun := fun i ↦
        ⟨c.verts.length - 1 - (i.val + 1) % c.verts.length, by
          simp only [reverse, List.length_reverse]; omega⟩
      invFun := fun j ↦
        ⟨(c.verts.length - 1 - j.val + c.verts.length - 1) % c.verts.length, Nat.mod_lt _ hm⟩
      left_inv := fun i ↦ by
        ext
        dsimp only
        by_cases hlast : i.val + 1 = c.verts.length
        · have hmod : (i.val + 1) % c.verts.length = 0 := by rw [hlast, Nat.mod_self]
          simp only [hmod, Nat.sub_zero]
          have : c.verts.length - 1 - (c.verts.length - 1) + c.verts.length - 1 = i.val := by omega
          rw [this, Nat.mod_eq_of_lt i.isLt]
        · have hmod : (i.val + 1) % c.verts.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          have : c.verts.length - 1 - (c.verts.length - 1 - (i.val + 1)) + c.verts.length - 1 =
              i.val + c.verts.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun j ↦ by
        ext
        dsimp only
        have hj : j.val < c.verts.length := by simpa [reverse] using j.isLt
        by_cases hjlast : j.val + 1 = c.verts.length
        · have h1 : (c.verts.length - 1 - j.val + c.verts.length - 1) % c.verts.length =
              c.verts.length - 1 := by
            rw [show c.verts.length - 1 - j.val + c.verts.length - 1 = c.verts.length - 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          simp only [h1]
          rw [show (c.verts.length - 1 + 1) % c.verts.length = 0 by
            rw [Nat.sub_add_cancel hm, Nat.mod_self]]
          omega
        · have h1 : (c.verts.length - 1 - j.val + c.verts.length - 1) % c.verts.length =
              c.verts.length - 2 - j.val := by
            rw [show c.verts.length - 1 - j.val + c.verts.length - 1 =
              (c.verts.length - 2 - j.val) + c.verts.length by omega]
            rw [Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          simp only [h1]
          rw [show (c.verts.length - 2 - j.val + 1) % c.verts.length =
            c.verts.length - 1 - j.val by
            rw [show c.verts.length - 2 - j.val + 1 = c.verts.length - 1 - j.val by omega]
            exact Nat.mod_eq_of_lt (by omega)]
          omega }
  have hdart : ∀ i : Fin c.verts.length, c.reverse.stepDart (eIdx i) = (c.stepDart i).symm := by
    intro i
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · change (c.verts.reverse)[(eIdx i).val] = c.verts[c.nextIdx i]
      rw [List.getElem_reverse]
      congr 1
      dsimp only [eIdx, nextIdx, Equiv.coe_fn_mk]
      have hlt : (i.val + 1) % c.verts.length < c.verts.length := Nat.mod_lt _ hm
      omega
    · change (c.verts.reverse)[(c.reverse.nextIdx (eIdx i)).val] = c.verts[i.val]
      rw [List.getElem_reverse]
      congr 1
      have he : (eIdx i).val = c.verts.length - 1 - (i.val + 1) % c.verts.length := rfl
      have hnxt : (c.reverse.nextIdx (eIdx i)).val = ((eIdx i).val + 1) % c.verts.length := by
        simp [nextIdx, reverse]
      rw [hnxt, he]
      by_cases hlast : i.val + 1 = c.verts.length
      · have hmod : (i.val + 1) % c.verts.length = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod, Nat.sub_zero]
        have : (c.verts.length - 1 + 1) % c.verts.length = 0 := by
          rw [Nat.sub_add_cancel hm, Nat.mod_self]
        rw [this]
        omega
      · have hmod : (i.val + 1) % c.verts.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : (c.verts.length - 1 - (i.val + 1) + 1) % c.verts.length =
            c.verts.length - 1 - i.val := by
          rw [show c.verts.length - 1 - (i.val + 1) + 1 = c.verts.length - 1 - i.val by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rw [this]
        omega
  ext e
  change (∑ j : Fin c.reverse.verts.length,
    if c.reverse.stepDart j = O.dart e then (1 : ℝ)
    else if c.reverse.stepDart j = (O.dart e).symm then (-1 : ℝ)
    else 0) = -(∑ i : Fin c.verts.length,
    if c.stepDart i = O.dart e then (1 : ℝ)
    else if c.stepDart i = (O.dart e).symm then (-1 : ℝ)
    else 0)
  rw [← Equiv.sum_comp eIdx, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hdart i]
  have hne : (O.dart e).symm ≠ O.dart e := (dart_ne_symm (O.dart e)).symm
  by_cases h1 : c.stepDart i = O.dart e
  · simp [h1, hne]
  · by_cases h2 : c.stepDart i = (O.dart e).symm
    · simp [h2, hne]
    · have hs1 : (c.stepDart i).symm ≠ O.dart e := fun h ↦
        h2 (by rw [← h, SimpleGraph.Dart.symm_symm])
      have hs2 : (c.stepDart i).symm ≠ (O.dart e).symm := fun h ↦
        h1 (by simpa using congrArg SimpleGraph.Dart.symm h)
      simp [h1, h2, hs1, hs2]

/-- Cyclically rotating a simple cycle preserves its boundary vector (`main.tex:166`). -/
theorem boundaryVec_rotate (O : EdgeOrientation G)
    (c : OrientedSimpleCycle G) (k : ℕ) :
    (c.rotate k).boundaryVec O = c.boundaryVec O := by
  classical
  have hm : 0 < c.verts.length := c.length_pos
  let eIdx : Fin (c.rotate k).verts.length ≃ Fin c.verts.length :=
    { toFun := fun i ↦ ⟨(i.val + k) % c.verts.length, Nat.mod_lt _ hm⟩
      invFun := fun j ↦
        ⟨(j.val + (c.verts.length - k % c.verts.length)) % c.verts.length, by
          simp only [rotate, List.length_rotate]; exact Nat.mod_lt _ hm⟩
      left_inv := fun i ↦ by
        ext
        dsimp only
        have hi : i.val < c.verts.length := by simpa [rotate] using i.isLt
        have hk : k % c.verts.length ≤ c.verts.length := Nat.le_of_lt (Nat.mod_lt _ hm)
        have hzero : (k + (c.verts.length - k % c.verts.length)) % c.verts.length = 0 := by
          rw [← Nat.mod_add_mod, Nat.add_sub_cancel' hk, Nat.mod_self]
        calc ((i.val + k) % c.verts.length + (c.verts.length - k % c.verts.length)) %
              c.verts.length
            = (i.val + (k + (c.verts.length - k % c.verts.length))) % c.verts.length := by
              rw [Nat.mod_add_mod, Nat.add_assoc]
          _ = (i.val + (k + (c.verts.length - k % c.verts.length)) % c.verts.length) %
              c.verts.length := (Nat.add_mod_mod _ _ _).symm
          _ = i.val := by rw [hzero, add_zero, Nat.mod_eq_of_lt hi]
      right_inv := fun j ↦ by
        ext
        dsimp only
        have hk : k % c.verts.length ≤ c.verts.length := Nat.le_of_lt (Nat.mod_lt _ hm)
        have hzero : ((c.verts.length - k % c.verts.length) + k) % c.verts.length = 0 := by
          rw [← Nat.add_mod_mod, Nat.sub_add_cancel hk, Nat.mod_self]
        calc ((j.val + (c.verts.length - k % c.verts.length)) % c.verts.length + k) %
              c.verts.length
            = (j.val + ((c.verts.length - k % c.verts.length) + k)) % c.verts.length := by
              rw [Nat.mod_add_mod, Nat.add_assoc]
          _ = (j.val + ((c.verts.length - k % c.verts.length) + k) % c.verts.length) %
              c.verts.length := (Nat.add_mod_mod _ _ _).symm
          _ = j.val := by rw [hzero, add_zero, Nat.mod_eq_of_lt j.isLt] }
  have hdart : ∀ i : Fin (c.rotate k).verts.length,
      (c.rotate k).stepDart i = c.stepDart (eIdx i) := by
    intro i
    have hi : i.val < c.verts.length := by simpa [rotate] using i.isLt
    have hnext : (i.val + 1) % c.verts.length < c.verts.length := Nat.mod_lt _ hm
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · change (c.verts.rotate k)[i.val]'(by simpa using hi) =
        c.verts[(i.val + k) % c.verts.length]'(Nat.mod_lt _ hm)
      exact List.getElem_rotate c.verts k i.val (by simpa using hi)
    · change (c.verts.rotate k)[((c.rotate k).nextIdx i).val] =
        c.verts[(c.nextIdx (eIdx i)).val]
      have hidx : ((c.rotate k).nextIdx i).val = (i.val + 1) % c.verts.length := by
        simp [nextIdx, rotate]
      have h1 : (c.verts.rotate k)[((c.rotate k).nextIdx i).val] =
          c.verts[((i.val + 1) % c.verts.length + k) % c.verts.length]'(Nat.mod_lt _ hm) := by
        simpa only [hidx] using
          List.getElem_rotate c.verts k ((i.val + 1) % c.verts.length) (by simpa using hnext)
      rw [h1]
      congr 1
      dsimp only [nextIdx, eIdx, Equiv.coe_fn_mk]
      simp only [Nat.mod_add_mod]
      rw [Nat.add_right_comm]
  ext e
  change (∑ i : Fin (c.rotate k).verts.length,
    if (c.rotate k).stepDart i = O.dart e then (1 : ℝ)
    else if (c.rotate k).stepDart i = (O.dart e).symm then (-1 : ℝ)
    else 0) = (∑ j : Fin c.verts.length,
    if c.stepDart j = O.dart e then (1 : ℝ)
    else if c.stepDart j = (O.dart e).symm then (-1 : ℝ)
    else 0)
  rw [← Equiv.sum_comp eIdx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hdart i]

end OrientedSimpleCycle

end SimpleCycles

section CellComplexAndBoundaries

variable {V : Type*}

/-- The node-to-edge incidence (1-boundary) matrix `B₁ ∈ ℝ^{V × E}` of a simple graph `G` with
reference orientation `O`: for each reference edge `u → v`, entry `(u, e)` is `-1` and entry
`(v, e)` is `+1`, matching Figure `fig:cc-illustration` (`main.tex:568-573`). -/
noncomputable def boundaryMatrix1 {G : SimpleGraph V} (O : EdgeOrientation G) :
    Matrix V G.edgeSet ℝ := by
  classical
  exact Matrix.of fun v e ↦
    if (O.dart e).fst = v then -1 else if (O.dart e).snd = v then 1 else 0

/-- At the tail vertex of the reference dart of `e`, `B₁` has entry `-1`. -/
theorem boundaryMatrix1_apply_fst {G : SimpleGraph V} (O : EdgeOrientation G) (e : G.edgeSet) :
    boundaryMatrix1 O (O.dart e).fst e = -1 := by
  classical
  change (if (O.dart e).fst = (O.dart e).fst then (-1 : ℝ)
    else if (O.dart e).snd = (O.dart e).fst then 1 else 0) = -1
  simp

/-- At the head vertex of the reference dart of `e`, `B₁` has entry `1`. -/
theorem boundaryMatrix1_apply_snd {G : SimpleGraph V} (O : EdgeOrientation G) (e : G.edgeSet) :
    boundaryMatrix1 O (O.dart e).snd e = 1 := by
  classical
  have hne : (O.dart e).fst ≠ (O.dart e).snd := G.ne_of_adj (O.dart e).adj
  simp [boundaryMatrix1, hne]

/-- If `v` is not an endpoint of `e`, then `B₁(v, e) = 0`. -/
theorem boundaryMatrix1_apply_of_not_mem {G : SimpleGraph V} (O : EdgeOrientation G)
    {v : V} {e : G.edgeSet} (hv : v ∉ e.1) :
    boundaryMatrix1 O v e = 0 := by
  classical
  have hne1 : (O.dart e).fst ≠ v := fun h ↦ hv (by
    rw [← O.dart_edge e, ← h]; exact Sym2.mem_mk_left _ _)
  have hne2 : (O.dart e).snd ≠ v := fun h ↦ hv (by
    rw [← O.dart_edge e, ← h]; exact Sym2.mem_mk_right _ _)
  simp [boundaryMatrix1, hne1, hne2]

/-- The 1-boundary linear map `∂₁ : ℝ^E →ₗ[ℝ] ℝ^V` represented by `B₁`. -/
noncomputable def boundaryLin1 {G : SimpleGraph V} [Fintype G.edgeSet]
    (O : EdgeOrientation G) :
    EuclideanSpace ℝ G.edgeSet →ₗ[ℝ] EuclideanSpace ℝ V := by
  classical
  exact (boundaryMatrix1 O).toEuclideanLin

/-- `boundaryLin1 O` equals `(boundaryMatrix1 O).toEuclideanLin` for any `DecidableEq`. -/
theorem boundaryLin1_eq_toEuclideanLin {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableEq G.edgeSet] (O : EdgeOrientation G) :
    boundaryLin1 O = (boundaryMatrix1 O).toEuclideanLin := by
  ext f v
  change (boundaryMatrix1 O *ᵥ (f : G.edgeSet → ℝ)) v =
    (boundaryMatrix1 O *ᵥ (f : G.edgeSet → ℝ)) v
  rfl

/-- Pointwise coordinate evaluation of `boundaryLin1`. -/
theorem boundaryLin1_apply {G : SimpleGraph V} [Fintype G.edgeSet]
    (O : EdgeOrientation G) (f : EuclideanSpace ℝ G.edgeSet) (v : V) :
    boundaryLin1 O f v = ∑ e : G.edgeSet, boundaryMatrix1 O v e * f e := by
  classical
  change (boundaryMatrix1 O *ᵥ (f : G.edgeSet → ℝ)) v = _
  rfl

/-- The 0-th combinatorial Hodge Laplacian (graph Laplacian) `L₀ = B₁ B₁ᵀ` (`main.tex:196`). -/
noncomputable def hodgeLaplacian0 {G : SimpleGraph V} [Fintype G.edgeSet]
    (O : EdgeOrientation G) : Matrix V V ℝ :=
  boundaryMatrix1 O * (boundaryMatrix1 O)ᵀ

/-- A 2-dimensional regular cell complex `𝒞` extending a simple graph `G` (its 1-skeleton) by a
finite collection of pairwise-distinct polygonal 2-cells (`main.tex:155-166`). -/
@[ext]
structure CellComplex2 {V : Type*} (G : SimpleGraph V) (O : EdgeOrientation G) where
  /-- The oriented 2-cells (simple cycles) of the complex. -/
  cells : List (OrientedSimpleCycle G)
  /-- Distinct 2-cells have distinct unoriented boundary edge sets. -/
  distinct_cells : (cells.map OrientedSimpleCycle.edgeSetOf).Nodup

namespace CellComplex2

variable {G : SimpleGraph V} {O : EdgeOrientation G}

/-- The 1-skeleton complex with zero 2-cells (`𝒞^{(0)}`, `main.tex:270`). -/
@[expose] def skeleton (G : SimpleGraph V) (O : EdgeOrientation G) : CellComplex2 G O where
  cells := []
  distinct_cells := List.nodup_nil

/-- The 1-skeleton complex has an empty list of 2-cells. -/
theorem skeleton_cells (G : SimpleGraph V) (O : EdgeOrientation G) :
    (skeleton G O).cells = [] := rfl

/-- Reorienting the 1-skeleton of a cell complex preserves its 2-cells. -/
@[expose] def reorient (O₂ : EdgeOrientation G) (C : CellComplex2 G O) : CellComplex2 G O₂ where
  cells := C.cells
  distinct_cells := C.distinct_cells

/-- The edge-to-cell incidence (2-boundary) matrix `B₂ ∈ ℝ^{E × |𝒞₂|}` (`main.tex:185-186`). -/
noncomputable def boundaryMatrix2 (C : CellComplex2 G O) :
    Matrix G.edgeSet (Fin C.cells.length) ℝ :=
  Matrix.of fun e j ↦ (C.cells[j]).boundaryVec O e

/-- The 2-boundary linear map `∂₂ : ℝ^{|𝒞₂|} →ₗ[ℝ] ℝ^E` represented by `B₂`. -/
noncomputable def boundaryLin2 (C : CellComplex2 G O) :
    EuclideanSpace ℝ (Fin C.cells.length) →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet := by
  classical
  exact C.boundaryMatrix2.toEuclideanLin

/-- `boundaryLin2 C` equals `C.boundaryMatrix2.toEuclideanLin`. -/
theorem boundaryLin2_eq_toEuclideanLin (C : CellComplex2 G O) :
    C.boundaryLin2 = C.boundaryMatrix2.toEuclideanLin := by
  ext ξ e
  change (C.boundaryMatrix2 *ᵥ (ξ : Fin C.cells.length → ℝ)) e =
    (C.boundaryMatrix2 *ᵥ (ξ : Fin C.cells.length → ℝ)) e
  rfl

/-- Pointwise coordinate evaluation of `boundaryLin2`. -/
theorem boundaryLin2_apply (C : CellComplex2 G O)
    (ξ : EuclideanSpace ℝ (Fin C.cells.length)) (e : G.edgeSet) :
    C.boundaryLin2 ξ e = ∑ j : Fin C.cells.length, (C.cells[j]).boundaryVec O e * ξ j := by
  classical
  change (C.boundaryMatrix2 *ᵥ (ξ : Fin C.cells.length → ℝ)) e = _
  rfl

/-- Every simple cycle boundary is divergence-free: `B₁ · ∂₂(c) = 0`. -/
theorem boundaryMatrix1_mulVec_boundaryVec [Fintype G.edgeSet] (O : EdgeOrientation G)
    (c : OrientedSimpleCycle G) :
    boundaryMatrix1 O *ᵥ (c.boundaryVec O : G.edgeSet → ℝ) = 0 := by
  classical
  ext v
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hterm : ∀ e : G.edgeSet, boundaryMatrix1 O v e * c.boundaryVec O e =
      ∑ i : Fin c.verts.length,
        if c.stepEdge i = e then
          (if c.verts[(c.nextIdx i).val] = v then (1 : ℝ) else 0) -
            (if c.verts[i.val] = v then (1 : ℝ) else 0)
        else 0 := by
    intro e
    by_cases hex : ∃ i : Fin c.verts.length, c.stepEdge i = e
    · obtain ⟨i, hi⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp only [hi, ↓reduceIte]
        have hedge : (c.stepDart i).edge = e.1 := congrArg Subtype.val hi
        have hne_end : (O.dart e).fst ≠ (O.dart e).snd := G.ne_of_adj (O.dart e).adj
        rcases O.eq_or_eq_symm (c.stepDart i) e hedge with hd | hd
        · rw [c.boundaryVec_apply_of_stepDart_eq O hd, mul_one]
          have hfst : (O.dart e).fst = c.verts[i.val] := by
            simpa [OrientedSimpleCycle.stepDart] using congrArg (fun x : G.Dart ↦ x.fst) hd.symm
          have hsnd : (O.dart e).snd = c.verts[(c.nextIdx i).val] := by
            simpa [OrientedSimpleCycle.stepDart] using congrArg (fun x : G.Dart ↦ x.snd) hd.symm
          have hne_c : c.verts[i.val] ≠ c.verts[(c.nextIdx i).val] := by
            rw [← hfst, ← hsnd]; exact hne_end
          unfold boundaryMatrix1
          simp only [Matrix.of_apply, hfst, hsnd]
          by_cases hv1 : c.verts[i.val] = v
          · have hv2 : c.verts[(c.nextIdx i).val] ≠ v := by rw [← hv1]; exact hne_c.symm
            simp [hv1, hv2]
          · by_cases hv2 : c.verts[(c.nextIdx i).val] = v
            · simp [hv1, hv2]
            · simp [hv1, hv2]
        · rw [c.boundaryVec_apply_of_stepDart_symm O hd, mul_neg_one]
          have hfst : (O.dart e).snd = c.verts[i.val] := by
            simpa [OrientedSimpleCycle.stepDart] using congrArg (fun x : G.Dart ↦ x.fst) hd.symm
          have hsnd : (O.dart e).fst = c.verts[(c.nextIdx i).val] := by
            simpa [OrientedSimpleCycle.stepDart] using congrArg (fun x : G.Dart ↦ x.snd) hd.symm
          have hne_c : c.verts[(c.nextIdx i).val] ≠ c.verts[i.val] := by
            rw [← hfst, ← hsnd]; exact hne_end
          unfold boundaryMatrix1
          simp only [Matrix.of_apply, hfst, hsnd]
          by_cases hv1 : c.verts[(c.nextIdx i).val] = v
          · have hv2 : c.verts[i.val] ≠ v := by rw [← hv1]; exact hne_c.symm
            simp [hv1, hv2]
          · by_cases hv2 : c.verts[i.val] = v
            · simp [hv1, hv2]
            · simp [hv1, hv2]
      · intro j _ hj
        have hne : c.stepEdge j ≠ e := by
          intro heq
          exact hj (c.stepEdge_injective (heq.trans hi.symm))
        simp [hne]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    · push Not at hex
      rw [c.boundaryVec_apply_of_not_mem O hex, mul_zero]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hex i]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcollapse : ∀ i : Fin c.verts.length,
      (∑ e : G.edgeSet, if c.stepEdge i = e then
        (if c.verts[(c.nextIdx i).val] = v then (1 : ℝ) else 0) -
          (if c.verts[i.val] = v then (1 : ℝ) else 0)
        else 0) =
      (if c.verts[(c.nextIdx i).val] = v then (1 : ℝ) else 0) -
        (if c.verts[i.val] = v then (1 : ℝ) else 0) := by
    intro i
    rw [Finset.sum_eq_single (c.stepEdge i)]
    · simp
    · intro e _ he; simp [Ne.symm he]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse]
  rw [Finset.sum_sub_distrib]
  have hm : 0 < c.verts.length := c.length_pos
  let shift : Fin c.verts.length ≃ Fin c.verts.length :=
    { toFun := c.nextIdx
      invFun := fun i ↦ ⟨(i.val + c.verts.length - 1) % c.verts.length, Nat.mod_lt _ hm⟩
      left_inv := fun i ↦ by
        ext
        dsimp only [OrientedSimpleCycle.nextIdx]
        by_cases hlast : i.val + 1 = c.verts.length
        · have hmod : (i.val + 1) % c.verts.length = 0 := by rw [hlast, Nat.mod_self]
          rw [hmod, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hmod : (i.val + 1) % c.verts.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod, show i.val + 1 + c.verts.length - 1 = i.val + c.verts.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i ↦ by
        ext
        dsimp only [OrientedSimpleCycle.nextIdx]
        by_cases hzero : i.val = 0
        · have hmod : (0 + c.verts.length - 1) % c.verts.length = c.verts.length - 1 := by
            rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [hzero, hmod, Nat.sub_add_cancel hm, Nat.mod_self]
        · have hmod : (i.val + c.verts.length - 1) % c.verts.length = i.val - 1 := by
            rw [show i.val + c.verts.length - 1 = (i.val - 1) + c.verts.length by omega,
              Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt] }
  have hsum : (∑ i : Fin c.verts.length, if c.verts[(c.nextIdx i).val] = v then (1 : ℝ) else 0) =
      ∑ i : Fin c.verts.length, if c.verts[i.val] = v then (1 : ℝ) else 0 :=
    Equiv.sum_comp shift (fun i ↦ if c.verts[i.val] = v then (1 : ℝ) else 0)
  rw [hsum, sub_self]

/-- **Chain-complex identity (`main.tex:198`)**: the boundary of a boundary vanishes,
`B₁ B₂ = 0`. -/
theorem boundaryMatrix1_mul_boundaryMatrix2 [Fintype G.edgeSet] (C : CellComplex2 G O) :
    boundaryMatrix1 O * C.boundaryMatrix2 = 0 := by
  ext v j
  have hj := congrFun (boundaryMatrix1_mulVec_boundaryVec O C.cells[j]) v
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, boundaryMatrix2] using hj

/-- Operator form of `∂₁ ∘ ∂₂ = 0`. -/
theorem boundaryLin1_comp_boundaryLin2 [Fintype G.edgeSet] (C : CellComplex2 G O) :
    (boundaryLin1 O).comp C.boundaryLin2 = 0 := by
  classical
  change (boundaryMatrix1 O).toEuclideanLin.comp C.boundaryMatrix2.toEuclideanLin = 0
  rw [← Matrix.toLpLin_mul_same, C.boundaryMatrix1_mul_boundaryMatrix2, map_zero]

/-- Reorienting edges commutes with `boundaryLin1`. -/
theorem boundaryLin1_reorient [Fintype G.edgeSet] (O₁ O₂ : EdgeOrientation G)
    (f : EuclideanSpace ℝ G.edgeSet) :
    boundaryLin1 O₂ (reorientFlow O₁ O₂ f) = boundaryLin1 O₁ f := by
  classical
  ext v
  change (boundaryMatrix1 O₂ *ᵥ (reorientFlow O₁ O₂ f : G.edgeSet → ℝ)) v =
    (boundaryMatrix1 O₁ *ᵥ (f : G.edgeSet → ℝ)) v
  simp only [Matrix.mulVec, dotProduct, reorientFlow_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  unfold orientationSign boundaryMatrix1
  simp only [Matrix.of_apply]
  by_cases hEq : O₁.dart e = O₂.dart e
  · simp [hEq]
  · have hSymm : O₂.dart e = (O₁.dart e).symm := by
      rcases O₁.eq_or_eq_symm (O₂.dart e) e (O₂.dart_edge e) with h | h
      · exact absurd h.symm hEq
      · exact h
    have hne : (O₁.dart e).fst ≠ (O₁.dart e).snd := G.ne_of_adj (O₁.dart e).adj
    have hfst : (O₂.dart e).fst = (O₁.dart e).snd := by
      rw [hSymm]; rfl
    have hsnd : (O₂.dart e).snd = (O₁.dart e).fst := by
      rw [hSymm]; rfl
    simp only [hEq, ↓reduceIte, hfst, hsnd]
    by_cases hv1 : (O₁.dart e).fst = v
    · have hv2 : (O₁.dart e).snd ≠ v := by rw [← hv1]; exact hne.symm
      simp [hv1, hv2]
    · by_cases hv2 : (O₁.dart e).snd = v
      · simp [hv1, hv2]
      · simp [hv1, hv2]

/-- Reorienting edges conjugates `boundaryLin2`. -/
theorem boundaryLin2_reorient [Fintype G.edgeSet] (O₁ O₂ : EdgeOrientation G)
    (C : CellComplex2 G O₁) (ξ : EuclideanSpace ℝ (Fin C.cells.length)) :
    (C.reorient O₂).boundaryLin2 ξ = reorientFlow O₁ O₂ (C.boundaryLin2 ξ) := by
  classical
  ext e
  change ((C.reorient O₂).boundaryMatrix2 *ᵥ (ξ : Fin C.cells.length → ℝ)) e =
    orientationSign O₁ O₂ e * (C.boundaryMatrix2 *ᵥ (ξ : Fin C.cells.length → ℝ)) e
  simp only [Matrix.mulVec, dotProduct, boundaryMatrix2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (C.cells[j]).boundaryVec O₂ e * ξ j =
    orientationSign O₁ O₂ e * ((C.cells[j]).boundaryVec O₁ e * ξ j)
  rw [OrientedSimpleCycle.boundaryVec_reorient O₁ O₂ C.cells[j], reorientFlow_apply, mul_assoc]

end CellComplex2

end CellComplexAndBoundaries

section AppendixAExample

/-- The 5-node, 6-edge simple graph of Appendix A (`fig:cc-illustration`, `main.tex:567-583`),
with edges `{1,2}, {1,4}, {1,5}, {2,3}, {3,4}, {4,5}` (0-indexed as `0..4`). -/
@[expose] def appendixAGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(0, 3), s(0, 4), s(1, 2), s(2, 3), s(3, 4)}

instance instDecidableRelAppendixAGraphAdj : DecidableRel appendixAGraph.Adj := by
  unfold appendixAGraph
  infer_instance

private theorem appendixAGraph_adj_iff (u v : Fin 5) :
    appendixAGraph.Adj u v ↔
      u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨
        s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4)) := by
  simp [appendixAGraph, SimpleGraph.fromEdgeSet_adj, and_comm]

private def appendixAEdgeFun (k : Fin 6) : appendixAGraph.edgeSet :=
  match k with
  | 0 => ⟨s(0, 1), by rw [SimpleGraph.mem_edgeSet, appendixAGraph_adj_iff]; decide⟩
  | 1 => ⟨s(0, 3), by rw [SimpleGraph.mem_edgeSet, appendixAGraph_adj_iff]; decide⟩
  | 2 => ⟨s(0, 4), by rw [SimpleGraph.mem_edgeSet, appendixAGraph_adj_iff]; decide⟩
  | 3 => ⟨s(1, 2), by rw [SimpleGraph.mem_edgeSet, appendixAGraph_adj_iff]; decide⟩
  | 4 => ⟨s(2, 3), by rw [SimpleGraph.mem_edgeSet, appendixAGraph_adj_iff]; decide⟩
  | 5 => ⟨s(3, 4), by rw [SimpleGraph.mem_edgeSet, appendixAGraph_adj_iff]; decide⟩

private def appendixAEdgeInv (e : appendixAGraph.edgeSet) : Fin 6 :=
  if e.1 = s(0, 1) then 0
  else if e.1 = s(0, 3) then 1
  else if e.1 = s(0, 4) then 2
  else if e.1 = s(1, 2) then 3
  else if e.1 = s(2, 3) then 4
  else 5

/-- Canonical indexing `Fin 6 ≃ appendixAGraph.edgeSet` matching the column order
`1→2, 1→4, 1→5, 2→3, 3→4, 4→5` of Appendix A (`fig:cc-illustration`, `main.tex:568-580`). -/
def appendixAEdgeEquiv : Fin 6 ≃ appendixAGraph.edgeSet where
  toFun := appendixAEdgeFun
  invFun := appendixAEdgeInv
  left_inv k := by fin_cases k <;> simp [appendixAEdgeFun, appendixAEdgeInv]
  right_inv e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, appendixAGraph_adj_iff] at hs
      rcases hs with ⟨hne, h⟩
      rcases h with h | h | h | h | h | h <;>
        simp [appendixAEdgeFun, appendixAEdgeInv, h]

private def appendixADartPair (e : Sym2 (Fin 5)) : Fin 5 × Fin 5 :=
  if e = s(0, 1) then (0, 1)
  else if e = s(0, 3) then (0, 3)
  else if e = s(0, 4) then (0, 4)
  else if e = s(1, 2) then (1, 2)
  else if e = s(2, 3) then (2, 3)
  else (3, 4)

/-- Reference edge orientation on `appendixAGraph` matching Figure `fig:cc-illustration`
(`main.tex:568-580`): `1→2, 1→4, 1→5, 2→3, 3→4, 4→5` (0-indexed). -/
def appendixAOrientation : EdgeOrientation appendixAGraph where
  dart e := ⟨appendixADartPair e.1, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, appendixAGraph_adj_iff] at hs
      rcases hs with ⟨_, h⟩
      rcases h with h | h | h | h | h | h <;>
        simp [appendixADartPair, h, appendixAGraph_adj_iff]⟩
  dart_edge e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, appendixAGraph_adj_iff] at hs
      rcases hs with ⟨_, h⟩
      rcases h with h | h | h | h | h | h <;>
        simp [appendixADartPair, h]

/-- The orange 3-cell `(1, 4, 5)` (0-indexed `[0, 3, 4]`) of Appendix A
(`fig:cc-illustration`, `main.tex:574-580`). -/
@[expose] def appendixACellOrange : OrientedSimpleCycle appendixAGraph where
  verts := [0, 3, 4]
  length_ge_three := by decide
  nodup := by decide
  adj_cycle i := by
    fin_cases i <;> simp [appendixAGraph_adj_iff]

/-- The green 4-cell `(1, 2, 3, 4)` (0-indexed `[0, 1, 2, 3]`) of Appendix A
(`fig:cc-illustration`, `main.tex:574-580`). -/
@[expose] def appendixACellGreen : OrientedSimpleCycle appendixAGraph where
  verts := [0, 1, 2, 3]
  length_ge_three := by decide
  nodup := by decide
  adj_cycle i := by
    fin_cases i <;> simp [appendixAGraph_adj_iff]

/-- The regular 2-dimensional cell complex of Appendix A (`fig:cc-illustration`,
`main.tex:567-583`) built from `appendixAGraph`, `appendixAOrientation`, and its two 2-cells. -/
@[expose] def appendixAComplex : CellComplex2 appendixAGraph appendixAOrientation where
  cells := [appendixACellOrange, appendixACellGreen]
  distinct_cells := by
    rw [List.map_cons, List.map_cons, List.map_nil, List.nodup_cons]
    refine ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_singleton]
    intro h
    have hmem : s((0 : Fin 5), (4 : Fin 5)) ∈ appendixACellOrange.edgeSetOf :=
      ⟨⟨2, by decide⟩, by
        simp [OrientedSimpleCycle.stepDart, appendixACellOrange, OrientedSimpleCycle.nextIdx,
          Sym2.eq_swap]⟩
    rw [h] at hmem
    obtain ⟨i, hi⟩ := hmem
    fin_cases i <;> simp [OrientedSimpleCycle.stepDart, appendixACellGreen,
      OrientedSimpleCycle.nextIdx] at hi

/-- The 1-boundary matrix `B₁` from Appendix A (`fig:cc-illustration`, `main.tex:568-573`). -/
def appendixAB1 : Matrix (Fin 5) (Fin 6) ℝ :=
  Matrix.of ![
    ![-1, -1, -1,  0,  0,  0],
    ![ 1,  0,  0, -1,  0,  0],
    ![ 0,  0,  0,  1, -1,  0],
    ![ 0,  1,  0,  0,  1, -1],
    ![ 0,  0,  1,  0,  0,  1]
  ]

/-- The 2-boundary matrix `B₂` from Appendix A (`fig:cc-illustration`, `main.tex:574-580`),
with orange 3-cell `(1,4,5)` and green 4-cell `(1,2,3,4)`. -/
def appendixAB2 : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of ![
    ![ 0,  1],
    ![ 1, -1],
    ![-1,  0],
    ![ 0,  1],
    ![ 0,  1],
    ![ 1,  0]
  ]

/-- `appendixAB1` agrees entrywise with `boundaryMatrix1 appendixAOrientation` under the edge
indexing `appendixAEdgeEquiv`. -/
theorem appendixAB1_eq_boundaryMatrix1 :
    appendixAB1 = (boundaryMatrix1 appendixAOrientation).submatrix id appendixAEdgeEquiv := by
  ext v k
  simp only [Matrix.submatrix_apply, id_eq, boundaryMatrix1, Matrix.of_apply]
  fin_cases k <;> fin_cases v <;>
    simp [appendixAB1, appendixAEdgeEquiv, appendixAEdgeFun, appendixAOrientation,
      appendixADartPair]

/-- `appendixAB2` agrees entrywise with `appendixAComplex.boundaryMatrix2` under the edge
indexing `appendixAEdgeEquiv`. -/
theorem appendixAB2_eq_boundaryMatrix2 :
    appendixAB2 = appendixAComplex.boundaryMatrix2.submatrix appendixAEdgeEquiv
      (Fin.cast (show (2 : ℕ) = appendixAComplex.cells.length from rfl)) := by
  ext k j
  rw [Matrix.submatrix_apply]
  fin_cases j <;> fin_cases k
  · change appendixAB2 0 0 =
      appendixACellOrange.boundaryVec appendixAOrientation (appendixAEdgeEquiv 0)
    rw [appendixACellOrange.boundaryVec_apply_of_not_mem appendixAOrientation
      (by intro i; fin_cases i <;>
        simp [OrientedSimpleCycle.stepEdge, OrientedSimpleCycle.stepDart,
          appendixACellOrange, OrientedSimpleCycle.nextIdx, appendixAEdgeEquiv,
          appendixAEdgeFun])]; rfl
  · change appendixAB2 1 0 =
      appendixACellOrange.boundaryVec appendixAOrientation (appendixAEdgeEquiv 1)
    rw [appendixACellOrange.boundaryVec_apply_of_stepDart_eq appendixAOrientation
      (i := ⟨0, by decide⟩)
      (by ext <;> simp [OrientedSimpleCycle.stepDart, appendixACellOrange,
        OrientedSimpleCycle.nextIdx, appendixAOrientation, appendixAEdgeEquiv,
        appendixAEdgeFun, appendixADartPair])]; rfl
  · change appendixAB2 2 0 =
      appendixACellOrange.boundaryVec appendixAOrientation (appendixAEdgeEquiv 2)
    rw [appendixACellOrange.boundaryVec_apply_of_stepDart_symm appendixAOrientation
      (i := ⟨2, by decide⟩)
      (by ext <;> simp [OrientedSimpleCycle.stepDart, appendixACellOrange,
        OrientedSimpleCycle.nextIdx, appendixAOrientation, appendixAEdgeEquiv,
        appendixAEdgeFun, appendixADartPair])]; rfl
  · change appendixAB2 3 0 =
      appendixACellOrange.boundaryVec appendixAOrientation (appendixAEdgeEquiv 3)
    rw [appendixACellOrange.boundaryVec_apply_of_not_mem appendixAOrientation
      (by intro i; fin_cases i <;>
        simp [OrientedSimpleCycle.stepEdge, OrientedSimpleCycle.stepDart,
          appendixACellOrange, OrientedSimpleCycle.nextIdx, appendixAEdgeEquiv,
          appendixAEdgeFun])]; rfl
  · change appendixAB2 4 0 =
      appendixACellOrange.boundaryVec appendixAOrientation (appendixAEdgeEquiv 4)
    rw [appendixACellOrange.boundaryVec_apply_of_not_mem appendixAOrientation
      (by intro i; fin_cases i <;>
        simp [OrientedSimpleCycle.stepEdge, OrientedSimpleCycle.stepDart,
          appendixACellOrange, OrientedSimpleCycle.nextIdx, appendixAEdgeEquiv,
          appendixAEdgeFun])]; rfl
  · change appendixAB2 5 0 =
      appendixACellOrange.boundaryVec appendixAOrientation (appendixAEdgeEquiv 5)
    rw [appendixACellOrange.boundaryVec_apply_of_stepDart_eq appendixAOrientation
      (i := ⟨1, by decide⟩)
      (by ext <;> simp [OrientedSimpleCycle.stepDart, appendixACellOrange,
        OrientedSimpleCycle.nextIdx, appendixAOrientation, appendixAEdgeEquiv,
        appendixAEdgeFun, appendixADartPair])]; rfl
  · change appendixAB2 0 1 =
      appendixACellGreen.boundaryVec appendixAOrientation (appendixAEdgeEquiv 0)
    rw [appendixACellGreen.boundaryVec_apply_of_stepDart_eq appendixAOrientation
      (i := ⟨0, by decide⟩)
      (by ext <;> simp [OrientedSimpleCycle.stepDart, appendixACellGreen,
        OrientedSimpleCycle.nextIdx, appendixAOrientation, appendixAEdgeEquiv,
        appendixAEdgeFun, appendixADartPair])]; rfl
  · change appendixAB2 1 1 =
      appendixACellGreen.boundaryVec appendixAOrientation (appendixAEdgeEquiv 1)
    rw [appendixACellGreen.boundaryVec_apply_of_stepDart_symm appendixAOrientation
      (i := ⟨3, by decide⟩)
      (by ext <;> simp [OrientedSimpleCycle.stepDart, appendixACellGreen,
        OrientedSimpleCycle.nextIdx, appendixAOrientation, appendixAEdgeEquiv,
        appendixAEdgeFun, appendixADartPair])]; rfl
  · change appendixAB2 2 1 =
      appendixACellGreen.boundaryVec appendixAOrientation (appendixAEdgeEquiv 2)
    rw [appendixACellGreen.boundaryVec_apply_of_not_mem appendixAOrientation
      (by intro i; fin_cases i <;>
        simp [OrientedSimpleCycle.stepEdge, OrientedSimpleCycle.stepDart,
          appendixACellGreen, OrientedSimpleCycle.nextIdx, appendixAEdgeEquiv,
          appendixAEdgeFun])]; rfl
  · change appendixAB2 3 1 =
      appendixACellGreen.boundaryVec appendixAOrientation (appendixAEdgeEquiv 3)
    rw [appendixACellGreen.boundaryVec_apply_of_stepDart_eq appendixAOrientation
      (i := ⟨1, by decide⟩)
      (by ext <;> simp [OrientedSimpleCycle.stepDart, appendixACellGreen,
        OrientedSimpleCycle.nextIdx, appendixAOrientation, appendixAEdgeEquiv,
        appendixAEdgeFun, appendixADartPair])]; rfl
  · change appendixAB2 4 1 =
      appendixACellGreen.boundaryVec appendixAOrientation (appendixAEdgeEquiv 4)
    rw [appendixACellGreen.boundaryVec_apply_of_stepDart_eq appendixAOrientation
      (i := ⟨2, by decide⟩)
      (by ext <;> simp [OrientedSimpleCycle.stepDart, appendixACellGreen,
        OrientedSimpleCycle.nextIdx, appendixAOrientation, appendixAEdgeEquiv,
        appendixAEdgeFun, appendixADartPair])]; rfl
  · change appendixAB2 5 1 =
      appendixACellGreen.boundaryVec appendixAOrientation (appendixAEdgeEquiv 5)
    rw [appendixACellGreen.boundaryVec_apply_of_not_mem appendixAOrientation
      (by intro i; fin_cases i <;>
        simp [OrientedSimpleCycle.stepEdge, OrientedSimpleCycle.stepDart,
          appendixACellGreen, OrientedSimpleCycle.nextIdx, appendixAEdgeEquiv,
          appendixAEdgeFun])]; rfl

/-- Instantiated chain-complex identity `B₁ B₂ = 0` on `appendixAGraph` and `appendixAComplex`
(`fig:cc-illustration`, `main.tex:567-583`). -/
theorem appendixA_boundaryMatrix1_mul_boundaryMatrix2 :
    boundaryMatrix1 appendixAOrientation * appendixAComplex.boundaryMatrix2 = 0 :=
  appendixAComplex.boundaryMatrix1_mul_boundaryMatrix2

/-- Concrete verification of `B₁ B₂ = 0` for the 5-node, 6-edge, 2-cell complex of Appendix A
(`fig:cc-illustration`, `main.tex:567-583`), derived directly from the instantiated matrices
`boundaryMatrix1 appendixAOrientation` and `appendixAComplex.boundaryMatrix2`. -/
theorem appendixA_B1_mul_B2 : appendixAB1 * appendixAB2 = 0 := by
  rw [appendixAB1_eq_boundaryMatrix1, appendixAB2_eq_boundaryMatrix2]
  ext v j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.zero_apply]
  rw [Fintype.sum_equiv appendixAEdgeEquiv _ (fun e ↦
    boundaryMatrix1 appendixAOrientation v e *
      appendixAComplex.boundaryMatrix2 e
        (Fin.cast (show (2 : ℕ) = appendixAComplex.cells.length from rfl) j))
    (fun _ ↦ rfl)]
  simpa [Matrix.mul_apply] using
    congrFun (congrFun appendixA_boundaryMatrix1_mul_boundaryMatrix2 v)
      (Fin.cast (show (2 : ℕ) = appendixAComplex.cells.length from rfl) j)

end AppendixAExample

end Papers.arxiv_2309_01632
