module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Coloring lines and Delaunay
   graphs with respect to boxes", arXiv:2301.10129, https://arxiv.org/abs/2301.10129, DOI:
   https://doi.org/10.1002/rsa.21193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PointPlaneIncidence.KleinProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Geometric Intersection, Incidence, Separation Dimension, and Box-Delaunay Foundations

This module develops the geometric and combinatorial objects underlying István Tomon's
*Coloring lines and Delaunay graphs with respect to boxes*
(`main.tex`):

1. **Affine and projective line intersection graphs**:
   `lineIntersectionGraph`, `induceLineIntersectionGraph`, `lineIntersectionGraphEmbedding`,
   `projLinePointSet`, and `projLineIntersectionGraph`.
2. **Closed axis-parallel boxes in $\mathbb{R}^d$**:
   `AxisBox`, its `SetLike` instance on `EuclideanSpace ℝ (Fin d)`, spanned boxes `AxisBox.span`,
   and box intersection graphs `boxIntersectionGraph`.
3. **Point–set / point–box incidence graphs and average degree**:
   `pointSetIncidenceGraph`, `boxIncidenceGraph`, the $K_{2,2}$-freeness criterion
   `free_completeBipartiteGraph_two_pointSetIncidenceGraph_iff`, and `avgDegree`.
4. **Separation dimension of graphs**:
   `HasBoxSeparatingEmbedding`, `separationDimension`, monotonicity, isomorphism invariance,
   finite realizability `exists_hasBoxSeparatingEmbedding_of_fintype`, positivity
   `separationDimension_pos`, and threshold lemma `separationDimension_le_iff`.
5. **Delaunay graphs and conflict-free colorings**:
   `delaunayGraph`, `boxDelaunayGraph`, `IsConflictFreeColoring`,
   `isIndepSet_colorClass_of_isConflictFreeColoring`, and
   `IsConflictFreeColoring.toDelaunayColoring`.

## Main declarations

- `lineIntersectionGraph`, `induceLineIntersectionGraph`, `lineIntersectionGraphEmbedding`,
  `projLinePointSet`, `projLineIntersectionGraph`, `projLineIntersectionGraph_adj_iff_meets`.
- `AxisBox`, `mem_axisBox_iff`, `AxisBox.span`, `boxIntersectionGraph`.
- `pointSetIncidenceGraph`, `boxIncidenceGraph`,
  `free_completeBipartiteGraph_two_pointSetIncidenceGraph_iff`, `avgDegree`,
  `avgDegree_eq_sum_degree_div`, `avgDegree_nonneg`, `avgDegree_congr`, `avgDegree_le_maxDegree`.
- `HasBoxSeparatingEmbedding`, `separationDimension`,
  `HasBoxSeparatingEmbedding.mono`, `HasBoxSeparatingEmbedding.congr`,
  `hasBoxSeparatingEmbedding_congr`, `HasBoxSeparatingEmbedding.of_copy`,
  `exists_hasBoxSeparatingEmbedding_of_fintype`, `separationDimension_pos`,
  `separationDimension_le_iff`, `separationDimension_congr`.
- `delaunayGraph`, `boxDelaunayGraph`, `boxDelaunayGraph_adj_iff_span`,
  `IsConflictFreeColoring`, `isIndepSet_colorClass_of_isConflictFreeColoring`,
  `IsConflictFreeColoring.toDelaunayColoring`.

## Source correspondence

- `main.tex` (`arXiv:2301.10129`), Section 1.1:
  `lineIntersectionGraph`, `induceLineIntersectionGraph`, `lineIntersectionGraphEmbedding`.
- `main.tex` (`arXiv:2301.10129`), Section 1.2: `AxisBox`, `AxisBox.span`,
  `pointSetIncidenceGraph`, `boxIncidenceGraph`,
  `free_completeBipartiteGraph_two_pointSetIncidenceGraph_iff`, `avgDegree`,
  `HasBoxSeparatingEmbedding`, `separationDimension`.
- `main.tex` (`arXiv:2301.10129`), Section 1.3: `delaunayGraph`, `boxDelaunayGraph`,
  `IsConflictFreeColoring`, `isIndepSet_colorClass_of_isConflictFreeColoring`,
  `IsConflictFreeColoring.toDelaunayColoring`.
- `main.tex` (`arXiv:2301.10129`), Section 5.1–5.2:
  `projLinePointSet`, `projLineIntersectionGraph`, `boxIntersectionGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

/-- The intersection graph of a family of sets `f : V → Set α`: two distinct vertices are adjacent
iff their assigned sets have nonempty intersection. -/
def intersectionGraph {V α : Type*} (f : V → Set α) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (f u ∩ f v).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `SimpleGraph.intersectionGraph`. -/
@[simp, grind =]
theorem intersectionGraph_adj {V α : Type*} (f : V → Set α) (u v : V) :
    (intersectionGraph f).Adj u v ↔ u ≠ v ∧ (f u ∩ f v).Nonempty := Iff.rfl

end SimpleGraph

namespace Papers.arxiv_2301_10129

open Finset
open scoped SimpleGraph

/-! ### 1. Affine and Projective Line Intersection Graphs -/

/-- The intersection graph of a finite family `ℒ` of affine subspaces in `ℝ³`
(`EuclideanSpace ℝ (Fin 3)`): two distinct subspaces are adjacent iff they have nonempty
intersection. -/
noncomputable def lineIntersectionGraph
    (ℒ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))) : SimpleGraph ℒ :=
  SimpleGraph.intersectionGraph fun ℓ : ℒ ↦ (ℓ.1 : Set (EuclideanSpace ℝ (Fin 3)))

/-- Definitional expansion of `lineIntersectionGraph`. -/
theorem lineIntersectionGraph_def
    (ℒ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))) :
    lineIntersectionGraph ℒ =
      SimpleGraph.intersectionGraph fun ℓ : ℒ ↦ (ℓ.1 : Set (EuclideanSpace ℝ (Fin 3))) := rfl

@[simp, grind =]
theorem lineIntersectionGraph_adj
    {ℒ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))} (ℓ₁ ℓ₂ : ℒ) :
    (lineIntersectionGraph ℒ).Adj ℓ₁ ℓ₂ ↔
      ℓ₁ ≠ ℓ₂ ∧ ((ℓ₁.1 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        (ℓ₂.1 : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := Iff.rfl

/-- Given `h : ℒ' ⊆ ℒ`, the subgraph of `lineIntersectionGraph ℒ` induced on `{ℓ : ℒ | ℓ.1 ∈ ℒ'}`
is canonically isomorphic to `lineIntersectionGraph ℒ'`. -/
noncomputable def induceLineIntersectionGraph
    {ℒ' ℒ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))} (h : ℒ' ⊆ ℒ) :
    (lineIntersectionGraph ℒ).induce {ℓ : ℒ | ℓ.1 ∈ ℒ'} ≃g lineIntersectionGraph ℒ' where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, h y.2⟩, y.2⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_rel_iff' := by
    rintro ⟨⟨a, ha⟩, ha'⟩ ⟨⟨b, hb⟩, hb'⟩
    rw [Equiv.coe_fn_mk, lineIntersectionGraph_adj, SimpleGraph.induce_adj,
      lineIntersectionGraph_adj]
    refine and_congr_left' ⟨?_, ?_⟩ <;>
      · intro hne hxy
        dsimp at hne hxy
        cases hxy
        exact hne rfl

@[simp, grind =]
theorem induceLineIntersectionGraph_apply
    {ℒ' ℒ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))} (h : ℒ' ⊆ ℒ)
    (x : {ℓ : ℒ | ℓ.1 ∈ ℒ'}) :
    induceLineIntersectionGraph h x = ⟨x.1.1, x.2⟩ := rfl

@[simp, grind =]
theorem induceLineIntersectionGraph_symm_apply
    {ℒ' ℒ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))} (h : ℒ' ⊆ ℒ) (y : ℒ') :
    (induceLineIntersectionGraph h).symm y = ⟨⟨y.1, h y.2⟩, y.2⟩ := rfl

/-- An inclusion `h : ℒ' ⊆ ℒ` of finite families of affine subspaces in `ℝ³` induces a graph
embedding `lineIntersectionGraph ℒ' ↪g lineIntersectionGraph ℒ`. -/
noncomputable def lineIntersectionGraphEmbedding
    {ℒ' ℒ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))} (h : ℒ' ⊆ ℒ) :
    lineIntersectionGraph ℒ' ↪g lineIntersectionGraph ℒ where
  toFun ℓ := ⟨ℓ.1, h ℓ.2⟩
  inj' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hℓ
    dsimp at hℓ
    cases hℓ
    rfl
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Function.Embedding.coeFn_mk, lineIntersectionGraph_adj, lineIntersectionGraph_adj]
    refine and_congr_left' ⟨?_, ?_⟩ <;>
      · intro hne hxy
        dsimp at hne hxy
        cases hxy
        exact hne rfl

@[simp, grind =]
theorem lineIntersectionGraphEmbedding_apply
    {ℒ' ℒ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))} (h : ℒ' ⊆ ℒ) (ℓ : ℒ') :
    lineIntersectionGraphEmbedding h ℓ = ⟨ℓ.1, h ℓ.2⟩ := rfl

/-- The set of projective points in `ℙ³(ℝ)` (`Projectivization ℝ (Fin 4 → ℝ)`) incident to a
projective line `ℓ : Projectivization.ProjLine ℝ`. -/
def projLinePointSet (ℓ : Projectivization.ProjLine ℝ) :
    Set (Projectivization ℝ (Fin 4 → ℝ)) :=
  {p | p.submodule ≤ ℓ.1}

/-- Definitional expansion of `projLinePointSet`. -/
theorem projLinePointSet_def (ℓ : Projectivization.ProjLine ℝ) :
    projLinePointSet ℓ = {p | p.submodule ≤ ℓ.1} := rfl

@[simp, grind =]
theorem mem_projLinePointSet_iff {ℓ : Projectivization.ProjLine ℝ}
    {p : Projectivization ℝ (Fin 4 → ℝ)} :
    p ∈ projLinePointSet ℓ ↔ p.submodule ≤ ℓ.1 := Iff.rfl

/-- The intersection graph of a finite family `ℒ` of projective lines in `ℙ³(ℝ)`: two distinct
lines are adjacent iff their projective point sets intersect. -/
def projLineIntersectionGraph (ℒ : Finset (Projectivization.ProjLine ℝ)) : SimpleGraph ℒ :=
  SimpleGraph.intersectionGraph fun ℓ : ℒ ↦ projLinePointSet ℓ.1

/-- Definitional expansion of `projLineIntersectionGraph`. -/
theorem projLineIntersectionGraph_def (ℒ : Finset (Projectivization.ProjLine ℝ)) :
    projLineIntersectionGraph ℒ =
      SimpleGraph.intersectionGraph fun ℓ : ℒ ↦ projLinePointSet ℓ.1 := rfl

/-- Two projective lines in `ℒ` are adjacent in `projLineIntersectionGraph ℒ` iff they are distinct
and their underlying `2`-dimensional subspaces of `Fin 4 → ℝ` meet nontrivially. -/
@[simp, grind =]
theorem projLineIntersectionGraph_adj_iff_meets
    {ℒ : Finset (Projectivization.ProjLine ℝ)} (ℓ₁ ℓ₂ : ℒ) :
    (projLineIntersectionGraph ℒ).Adj ℓ₁ ℓ₂ ↔ ℓ₁ ≠ ℓ₂ ∧ ℓ₁.1.Meets ℓ₂.1 := by
  rw [projLineIntersectionGraph_def, SimpleGraph.intersectionGraph_adj,
    Projectivization.ProjLine.meets_iff_exists_ne_zero]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨p, hp₁, hp₂⟩
    rw [mem_projLinePointSet_iff, p.submodule_eq, Submodule.span_singleton_le_iff_mem] at hp₁ hp₂
    exact ⟨p.rep, p.rep_ne_zero, hp₁, hp₂⟩
  · rintro ⟨v, hv0, hv₁, hv₂⟩
    refine ⟨Projectivization.mk ℝ v hv0, ?_, ?_⟩ <;>
      simpa [Submodule.span_singleton_le_iff_mem]

/-! ### 2. Closed Axis-Parallel Boxes in `ℝᵈ` -/

/-- A closed axis-parallel box `∏ᵢ [lower i, upper i]` in `ℝᵈ` (`EuclideanSpace ℝ (Fin d)`). -/
@[ext]
structure AxisBox (d : ℕ) where
  /-- Lower coordinate vector of the box. -/
  lower : Fin d → ℝ
  /-- Upper coordinate vector of the box. -/
  upper : Fin d → ℝ
  /-- Coordinatewise validity condition `lower i ≤ upper i`. -/
  lower_le_upper : ∀ i : Fin d, lower i ≤ upper i

/-- Closed axis-parallel boxes in `ℝᵈ` coerce injectively to subsets of
`EuclideanSpace ℝ (Fin d)`. -/
instance instSetLikeAxisBox {d : ℕ} : SetLike (AxisBox d) (EuclideanSpace ℝ (Fin d)) where
  coe B := {x | ∀ i : Fin d, B.lower i ≤ x i ∧ x i ≤ B.upper i}
  coe_injective B₁ B₂ h := by
    have hmem : ∀ x : EuclideanSpace ℝ (Fin d),
        (∀ i : Fin d, B₁.lower i ≤ x i ∧ x i ≤ B₁.upper i) ↔
          (∀ i : Fin d, B₂.lower i ≤ x i ∧ x i ≤ B₂.upper i) := fun x ↦
      Set.ext_iff.mp h x
    have hl₁ : ∀ i : Fin d, B₁.lower i ≤ (WithLp.toLp 2 B₁.lower : EuclideanSpace ℝ (Fin d)) i ∧
        (WithLp.toLp 2 B₁.lower : EuclideanSpace ℝ (Fin d)) i ≤ B₁.upper i :=
      fun i ↦ ⟨le_rfl, B₁.lower_le_upper i⟩
    have hl₂ : ∀ i : Fin d, B₂.lower i ≤ (WithLp.toLp 2 B₂.lower : EuclideanSpace ℝ (Fin d)) i ∧
        (WithLp.toLp 2 B₂.lower : EuclideanSpace ℝ (Fin d)) i ≤ B₂.upper i :=
      fun i ↦ ⟨le_rfl, B₂.lower_le_upper i⟩
    have hu₁ : ∀ i : Fin d, B₁.lower i ≤ (WithLp.toLp 2 B₁.upper : EuclideanSpace ℝ (Fin d)) i ∧
        (WithLp.toLp 2 B₁.upper : EuclideanSpace ℝ (Fin d)) i ≤ B₁.upper i :=
      fun i ↦ ⟨B₁.lower_le_upper i, le_rfl⟩
    have hu₂ : ∀ i : Fin d, B₂.lower i ≤ (WithLp.toLp 2 B₂.upper : EuclideanSpace ℝ (Fin d)) i ∧
        (WithLp.toLp 2 B₂.upper : EuclideanSpace ℝ (Fin d)) i ≤ B₂.upper i :=
      fun i ↦ ⟨B₂.lower_le_upper i, le_rfl⟩
    ext i
    · exact le_antisymm ((hmem _).mpr hl₂ i).1 ((hmem _).mp hl₁ i).1
    · exact le_antisymm ((hmem _).mp hu₁ i).2 ((hmem _).mpr hu₂ i).2

@[simp, grind =]
theorem mem_axisBox_iff {d : ℕ} {B : AxisBox d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ B ↔ ∀ i : Fin d, B.lower i ≤ x i ∧ x i ≤ B.upper i := Iff.rfl

namespace AxisBox

/-- The closed axis-parallel box spanned by two points `x, y ∈ ℝᵈ`, with coordinate intervals
`[min (x i) (y i), max (x i) (y i)]`. -/
def span {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : AxisBox d where
  lower i := min (x i) (y i)
  upper i := max (x i) (y i)
  lower_le_upper _ := min_le_max

/-- Definitional expansion of `AxisBox.span`. -/
theorem span_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    span x y = ⟨fun i ↦ min (x i) (y i), fun i ↦ max (x i) (y i), fun _ ↦ min_le_max⟩ := rfl

@[simp, grind =]
theorem lower_span {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (span x y).lower i = min (x i) (y i) := rfl

@[simp, grind =]
theorem upper_span {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (span x y).upper i = max (x i) (y i) := rfl

/-- Coordinatewise membership characterization for `AxisBox.span x y`. -/
theorem mem_span_iff {d : ℕ} {x y z : EuclideanSpace ℝ (Fin d)} :
    z ∈ span x y ↔ ∀ i : Fin d, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i) := Iff.rfl

/-- The first endpoint `x` belongs to `AxisBox.span x y`. -/
theorem left_mem_span {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : x ∈ span x y :=
  fun i ↦ ⟨min_le_left (x i) (y i), le_max_left (x i) (y i)⟩

/-- The second endpoint `y` belongs to `AxisBox.span x y`. -/
theorem right_mem_span {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : y ∈ span x y :=
  fun i ↦ ⟨min_le_right (x i) (y i), le_max_right (x i) (y i)⟩

/-- `AxisBox.span` is symmetric in its two endpoints. -/
theorem span_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : span x y = span y x := by
  ext i
  · exact min_comm (x i) (y i)
  · exact max_comm (x i) (y i)

/-- If both `x` and `y` belong to a closed box `B`, then `AxisBox.span x y` is contained in `B`. -/
theorem span_subset {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {B : AxisBox d}
    (hx : x ∈ B) (hy : y ∈ B) :
    (span x y : Set (EuclideanSpace ℝ (Fin d))) ⊆ (B : Set (EuclideanSpace ℝ (Fin d))) := by
  intro z hz
  rw [SetLike.mem_coe, mem_axisBox_iff] at hz ⊢
  intro i
  exact ⟨le_min (hx i).1 (hy i).1 |>.trans (hz i).1,
    (hz i).2.trans <| max_le (hx i).2 (hy i).2⟩

end AxisBox

/-- The intersection graph of a finite family `ℬ` of closed axis-parallel boxes in `ℝᵈ`. -/
def boxIntersectionGraph {d : ℕ} (ℬ : Finset (AxisBox d)) : SimpleGraph ℬ :=
  SimpleGraph.intersectionGraph fun B : ℬ ↦ (B.1 : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional expansion of `boxIntersectionGraph`. -/
theorem boxIntersectionGraph_def {d : ℕ} (ℬ : Finset (AxisBox d)) :
    boxIntersectionGraph ℬ =
      SimpleGraph.intersectionGraph fun B : ℬ ↦ (B.1 : Set (EuclideanSpace ℝ (Fin d))) := rfl

@[simp, grind =]
theorem boxIntersectionGraph_adj {d : ℕ} {ℬ : Finset (AxisBox d)} (B₁ B₂ : ℬ) :
    (boxIntersectionGraph ℬ).Adj B₁ B₂ ↔
      B₁ ≠ B₂ ∧ ((B₁.1 : Set (EuclideanSpace ℝ (Fin d))) ∩
        (B₂.1 : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := Iff.rfl

/-! ### 3. Point–Set / Point–Box Incidence Graph and Average Degree -/

/-- The bipartite incidence graph of a finite point set `P : Finset X` and a finite family `ℱ` of
sets (`[SetLike S X]`), on vertex set `P ⊕ ℱ`, joining `Sum.inl p` and `Sum.inr F` iff
`(p : X) ∈ (F : S)`. -/
def pointSetIncidenceGraph {X S : Type*} [SetLike S X] (P : Finset X) (ℱ : Finset S) :
    SimpleGraph (P ⊕ ℱ) where
  Adj u v := match u, v with
    | .inl p, .inr F => (p : X) ∈ (F : S)
    | .inr F, .inl p => (p : X) ∈ (F : S)
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

/-- Definitional expansion of `pointSetIncidenceGraph`. -/
theorem pointSetIncidenceGraph_def {X S : Type*} [SetLike S X] (P : Finset X) (ℱ : Finset S) :
    pointSetIncidenceGraph P ℱ =
      ⟨fun u v ↦ match u, v with
        | .inl p, .inr F => (p : X) ∈ (F : S)
        | .inr F, .inl p => (p : X) ∈ (F : S)
        | _, _ => False,
        ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩,
        ⟨by rintro (_ | _) h <;> exact h⟩⟩ := rfl

@[simp, grind =]
theorem pointSetIncidenceGraph_adj_inl_inr {X S : Type*} [SetLike S X]
    {P : Finset X} {ℱ : Finset S} (p : P) (F : ℱ) :
    (pointSetIncidenceGraph P ℱ).Adj (.inl p) (.inr F) ↔ (p : X) ∈ (F : S) := Iff.rfl

@[simp, grind =]
theorem pointSetIncidenceGraph_adj_inr_inl {X S : Type*} [SetLike S X]
    {P : Finset X} {ℱ : Finset S} (F : ℱ) (p : P) :
    (pointSetIncidenceGraph P ℱ).Adj (.inr F) (.inl p) ↔ (p : X) ∈ (F : S) := Iff.rfl

@[simp]
theorem pointSetIncidenceGraph_not_adj_inl_inl {X S : Type*} [SetLike S X]
    {P : Finset X} {ℱ : Finset S} (p₁ p₂ : P) :
    ¬ (pointSetIncidenceGraph P ℱ).Adj (.inl p₁) (.inl p₂) := not_false

@[simp]
theorem pointSetIncidenceGraph_not_adj_inr_inr {X S : Type*} [SetLike S X]
    {P : Finset X} {ℱ : Finset S} (F₁ F₂ : ℱ) :
    ¬ (pointSetIncidenceGraph P ℱ).Adj (.inr F₁) (.inr F₂) := not_false

/-- Bipartite incidence graph of a finite point set `P` and a finite family `ℬ` of closed
axis-parallel boxes in `ℝᵈ`. -/
abbrev boxIncidenceGraph {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (ℬ : Finset (AxisBox d)) : SimpleGraph (P ⊕ ℬ) :=
  pointSetIncidenceGraph P ℬ

/-- `pointSetIncidenceGraph P ℱ` is `K_{2,2}`-free if and only if no two distinct points of `P`
simultaneously belong to two distinct sets of `ℱ`. -/
theorem free_completeBipartiteGraph_two_pointSetIncidenceGraph_iff
    {X S : Type*} [SetLike S X] {P : Finset X} {ℱ : Finset S} :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free (pointSetIncidenceGraph P ℱ) ↔
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ →
        ¬ (p₁ ∈ F₁ ∧ p₁ ∈ F₂ ∧ p₂ ∈ F₁ ∧ p₂ ∈ F₂) := by
  constructor
  · intro hfree p₁ hp₁ p₂ hp₂ hp F₁ hF₁ F₂ hF₂ hF ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    let f : Fin 2 ⊕ Fin 2 → P ⊕ ℱ
      | .inl 0 => .inl ⟨p₁, hp₁⟩
      | .inl 1 => .inl ⟨p₂, hp₂⟩
      | .inr 0 => .inr ⟨F₁, hF₁⟩
      | .inr 1 => .inr ⟨F₂, hF₂⟩
    have hinj : Function.Injective f := by
      rintro (i | i) (i' | i') heq <;> fin_cases i <;> fin_cases i' <;>
        simp [f, hp, hp.symm, hF, hF.symm] at heq ⊢
    let hhom : completeBipartiteGraph (Fin 2) (Fin 2) →g pointSetIncidenceGraph P ℱ :=
      { toFun := f
        map_rel' := by
          rintro (i | i) (i' | i') hadj
          · simp at hadj
          · fin_cases i <;> fin_cases i' <;> simpa [f]
          · fin_cases i <;> fin_cases i' <;> simpa [f]
          · simp at hadj }
    exact hfree ⟨hhom.toCopy hinj⟩
  · rintro hno ⟨c⟩
    have hadj00 : (pointSetIncidenceGraph P ℱ).Adj (c (.inl 0)) (c (.inr 0)) :=
      c.toHom.map_rel (by simp)
    have hadj01 : (pointSetIncidenceGraph P ℱ).Adj (c (.inl 0)) (c (.inr 1)) :=
      c.toHom.map_rel (by simp)
    have hadj10 : (pointSetIncidenceGraph P ℱ).Adj (c (.inl 1)) (c (.inr 0)) :=
      c.toHom.map_rel (by simp)
    have hadj11 : (pointSetIncidenceGraph P ℱ).Adj (c (.inl 1)) (c (.inr 1)) :=
      c.toHom.map_rel (by simp)
    have hneL : c (.inl 0) ≠ c (.inl 1) := fun h ↦ by
      have := c.injective h; simp at this
    have hneR : c (.inr 0) ≠ c (.inr 1) := fun h ↦ by
      have := c.injective h; simp at this
    rcases h0 : c (.inl 0) with q₀ | G₀
    · rw [h0] at hadj00 hadj01 hneL
      rcases hr0 : c (.inr 0) with q' | G₀
      · rw [hr0] at hadj00; exact pointSetIncidenceGraph_not_adj_inl_inl _ _ hadj00
      rcases hr1 : c (.inr 1) with q' | G₁
      · rw [hr1] at hadj01; exact pointSetIncidenceGraph_not_adj_inl_inl _ _ hadj01
      rw [hr0] at hadj00 hadj10 hneR
      rw [hr1] at hadj01 hadj11 hneR
      rcases hl1 : c (.inl 1) with q₁ | G'
      · rw [hl1] at hadj10 hadj11 hneL
        have hq : (q₀ : X) ≠ q₁ := fun h ↦ hneL (congr_arg Sum.inl (Subtype.ext h))
        have hG : (G₀ : S) ≠ G₁ := fun h ↦ hneR (congr_arg Sum.inr (Subtype.ext h))
        exact hno q₀.1 q₀.2 q₁.1 q₁.2 hq G₀.1 G₀.2 G₁.1 G₁.2 hG
          ⟨hadj00, hadj01, hadj10, hadj11⟩
      · rw [hl1] at hadj10; exact pointSetIncidenceGraph_not_adj_inr_inr _ _ hadj10
    · rw [h0] at hadj00 hadj01 hneL
      rcases hr0 : c (.inr 0) with q₀ | G'
      · rcases hr1 : c (.inr 1) with q₁ | G'
        · rw [hr0] at hadj00 hadj10 hneR
          rw [hr1] at hadj01 hadj11 hneR
          rcases hl1 : c (.inl 1) with q' | G₁
          · rw [hl1] at hadj10; exact pointSetIncidenceGraph_not_adj_inl_inl _ _ hadj10
          · rw [hl1] at hadj10 hadj11 hneL
            have hq : (q₀ : X) ≠ q₁ := fun h ↦ hneR (congr_arg Sum.inl (Subtype.ext h))
            have hG : (G₀ : S) ≠ G₁ := fun h ↦ hneL (congr_arg Sum.inr (Subtype.ext h))
            exact hno q₀.1 q₀.2 q₁.1 q₁.2 hq G₀.1 G₀.2 G₁.1 G₁.2 hG
              ⟨hadj00, hadj10, hadj01, hadj11⟩
        · rw [hr1] at hadj01; exact pointSetIncidenceGraph_not_adj_inr_inr _ _ hadj01
      · rw [hr0] at hadj00; exact pointSetIncidenceGraph_not_adj_inr_inr _ _ hadj00

/-- The average vertex degree `2 |E(G)| / |V|` of a finite simple graph `G : SimpleGraph V`.
Evaluates to `0` when `V` is empty. -/
noncomputable def avgDegree {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical exact (2 * G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

/-- Expansion of `avgDegree` in terms of `G.edgeFinset.card`. -/
theorem avgDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    avgDegree G = (2 * G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  unfold avgDegree
  congr!

/-- Handshaking identity expressing `avgDegree G` as `(∑ v, G.degree v) / |V|`. -/
theorem avgDegree_eq_sum_degree_div {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    avgDegree G = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  rw [avgDegree_def]
  congr 1
  exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm

/-- The average degree of any finite simple graph is nonnegative. -/
theorem avgDegree_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) : 0 ≤ avgDegree G := by
  classical
  rw [avgDegree_def]
  positivity

/-- Graph isomorphisms preserve `avgDegree`. -/
theorem avgDegree_congr {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : avgDegree G = avgDegree H := by
  classical
  rw [avgDegree_def, avgDegree_def, e.card_edgeFinset_eq, Fintype.card_congr e.toEquiv]

/-- On a nonempty finite vertex set, the average degree is at most the maximum degree. -/
theorem avgDegree_le_maxDegree {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : avgDegree G ≤ (G.maxDegree : ℝ) := by
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [avgDegree_eq_sum_degree_div, div_le_iff₀ hV]
  calc ∑ v : V, (G.degree v : ℝ)
      ≤ ∑ _v : V, (G.maxDegree : ℝ) := by
        gcongr with v
        exact G.degree_le_maxDegree v
    _ = (G.maxDegree : ℝ) * Fintype.card V := by
        simp [mul_comm]

/-! ### 4. Separation Dimension -/

/-- A graph `G` has a box-separating embedding in `ℝᵈ` if there exists an injective map
`φ : V ↪ EuclideanSpace ℝ (Fin d)` such that the closed boxes spanned by the images of any two
vertex-disjoint edges of `G` are disjoint. -/
def HasBoxSeparatingEmbedding {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ φ : V ↪ EuclideanSpace ℝ (Fin d),
    ∀ ⦃x y x' y' : V⦄, G.Adj x y → G.Adj x' y' →
      Disjoint ({x, y} : Set V) {x', y'} →
      Disjoint (AxisBox.span (φ x) (φ y) : Set (EuclideanSpace ℝ (Fin d)))
        (AxisBox.span (φ x') (φ y'))

/-- Definitional expansion of `HasBoxSeparatingEmbedding`. -/
theorem hasBoxSeparatingEmbedding_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    HasBoxSeparatingEmbedding G d ↔
      ∃ φ : V ↪ EuclideanSpace ℝ (Fin d),
        ∀ ⦃x y x' y' : V⦄, G.Adj x y → G.Adj x' y' →
          Disjoint ({x, y} : Set V) {x', y'} →
          Disjoint (AxisBox.span (φ x) (φ y) : Set (EuclideanSpace ℝ (Fin d)))
            (AxisBox.span (φ x') (φ y')) := Iff.rfl

/-- The separation dimension of `G` is the smallest positive integer `d ≥ 1` for which `G` admits
a box-separating embedding into `ℝᵈ`. -/
noncomputable def separationDimension {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | 1 ≤ d ∧ HasBoxSeparatingEmbedding G d}

/-- Definitional expansion of `separationDimension`. -/
theorem separationDimension_def {V : Type*} (G : SimpleGraph V) :
    separationDimension G = sInf {d : ℕ | 1 ≤ d ∧ HasBoxSeparatingEmbedding G d} := rfl

/-- Monotonicity of `HasBoxSeparatingEmbedding` in the ambient dimension `d ≤ d'`. -/
theorem HasBoxSeparatingEmbedding.mono {V : Type*} {G : SimpleGraph V} {d d' : ℕ}
    (h : HasBoxSeparatingEmbedding G d) (hd : d ≤ d') : HasBoxSeparatingEmbedding G d' := by
  rcases h with ⟨φ, hφ⟩
  let ψ : V ↪ EuclideanSpace ℝ (Fin d') :=
    { toFun v := WithLp.toLp 2 fun i : Fin d' ↦ if hi : i.val < d then φ v ⟨i.val, hi⟩ else 0
      inj' u v huv := φ.injective <| by
        ext j
        have hj := congr_arg (fun z : EuclideanSpace ℝ (Fin d') ↦ z (Fin.castLE hd j)) huv
        simpa [j.isLt] using hj }
  refine ⟨ψ, fun x y x' y' hxy hx'y' hdisj ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
  let z₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ z (Fin.castLE hd j)
  have hz₀₁ : z₀ ∈ AxisBox.span (φ x) (φ y) := by
    intro j
    have hj := hz₁ (Fin.castLE hd j)
    simpa [ψ, z₀, j.isLt] using hj
  have hz₀₂ : z₀ ∈ AxisBox.span (φ x') (φ y') := by
    intro j
    have hj := hz₂ (Fin.castLE hd j)
    simpa [ψ, z₀, j.isLt] using hj
  exact Set.disjoint_left.mp (hφ hxy hx'y' hdisj) hz₀₁ hz₀₂

/-- `HasBoxSeparatingEmbedding` pulls back along any graph copy `Copy H G`. -/
theorem HasBoxSeparatingEmbedding.of_copy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {d : ℕ} (h : HasBoxSeparatingEmbedding G d) (f : SimpleGraph.Copy H G) :
    HasBoxSeparatingEmbedding H d := by
  rcases h with ⟨φ, hφ⟩
  have hf : Function.Injective f := f.injective
  refine ⟨f.toEmbedding.trans φ, fun x y x' y' hxy hx'y' hdisj ↦ ?_⟩
  have hdisj' : Disjoint ({f x, f y} : Set V) {f x', f y'} := by
    rw [Set.disjoint_left] at hdisj ⊢
    rintro _ (rfl | rfl) (hfx | hfy)
    · exact hdisj (Or.inl rfl) (Or.inl (hf hfx))
    · exact hdisj (Or.inl rfl) (Or.inr (hf hfy))
    · exact hdisj (Or.inr rfl) (Or.inl (hf hfx))
    · exact hdisj (Or.inr rfl) (Or.inr (hf hfy))
  exact hφ (f.toHom.map_rel hxy) (f.toHom.map_rel hx'y') hdisj'

/-- Transfer of `HasBoxSeparatingEmbedding` across a graph isomorphism `G ≃g H`. -/
theorem HasBoxSeparatingEmbedding.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {d : ℕ} (h : HasBoxSeparatingEmbedding G d) (e : G ≃g H) :
    HasBoxSeparatingEmbedding H d :=
  h.of_copy e.symm.toCopy

/-- Isomorphic graphs have box-separating embeddings in the same ambient dimensions. -/
theorem hasBoxSeparatingEmbedding_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {d : ℕ} (e : G ≃g H) :
    HasBoxSeparatingEmbedding G d ↔ HasBoxSeparatingEmbedding H d :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- Every finite simple graph admits a box-separating embedding in some positive dimension `d ≥ 1`,
constructed using one injective vertex-index coordinate together with `{0, 1}` pair-indicator
coordinates. -/
theorem exists_hasBoxSeparatingEmbedding_of_fintype {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ d : ℕ, 1 ≤ d ∧ HasBoxSeparatingEmbedding G d := by
  cases nonempty_fintype V
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eP : V × V ≃ Fin (Fintype.card (V × V)) := Fintype.equivFin (V × V)
  let d : ℕ := 1 + Fintype.card (V × V)
  let φFun : V → Fin d → ℝ := fun w i ↦
    match finSumFinEquiv.symm i with
    | .inl _ => (eV w : ℝ)
    | .inr k =>
      let ab := eP.symm k
      if w = ab.1 ∨ w = ab.2 then 1 else 0
  let φ : V ↪ EuclideanSpace ℝ (Fin d) :=
    { toFun w := WithLp.toLp 2 (φFun w)
      inj' u v huv := by
        let i₀ : Fin d := finSumFinEquiv (.inl 0)
        have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i₀) huv
        simp only [φFun, i₀, Equiv.symm_apply_apply, Nat.cast_inj] at h0
        exact eV.injective (Fin.ext h0) }
  refine ⟨d, Nat.le_add_right 1 _, φ, fun x y x' y' _ _ hdisj ↦ ?_⟩
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  let i : Fin d := finSumFinEquiv (.inr (eP (x, y)))
  have hx' : ¬ (x' = x ∨ x' = y) := fun h ↦
    Set.disjoint_left.mp hdisj h (Or.inl rfl)
  have hy' : ¬ (y' = x ∨ y' = y) := fun h ↦
    Set.disjoint_left.mp hdisj h (Or.inr rfl)
  have hφx : φ x i = 1 := by
    change φFun x i = 1
    simp [φFun, i]
  have hφy : φ y i = 1 := by
    change φFun y i = 1
    simp [φFun, i]
  have hφx' : φ x' i = 0 := by
    change φFun x' i = 0
    simp [φFun, i, hx']
  have hφy' : φ y' i = 0 := by
    change φFun y' i = 0
    simp [φFun, i, hy']
  have h1 := (hz₁ i).1
  have h2 := (hz₂ i).2
  rw [AxisBox.lower_span, hφx, hφy, min_self] at h1
  rw [AxisBox.upper_span, hφx', hφy', max_self] at h2
  linarith

/-- The separation dimension of any finite simple graph is strictly positive (`1 ≤ d`). -/
theorem separationDimension_pos {V : Type*} [Finite V] (G : SimpleGraph V) :
    0 < separationDimension G := by
  have hne : {d : ℕ | 1 ≤ d ∧ HasBoxSeparatingEmbedding G d}.Nonempty :=
    exists_hasBoxSeparatingEmbedding_of_fintype G
  exact (Nat.sInf_mem hne).1

/-- For any finite simple graph `G` and `1 ≤ d`, `separationDimension G ≤ d` iff `G` admits a
box-separating embedding into `ℝᵈ`. -/
theorem separationDimension_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hd : 1 ≤ d) :
    separationDimension G ≤ d ↔ HasBoxSeparatingEmbedding G d := by
  have hne : {k : ℕ | 1 ≤ k ∧ HasBoxSeparatingEmbedding G k}.Nonempty :=
    exists_hasBoxSeparatingEmbedding_of_fintype G
  exact ⟨fun hle ↦ (Nat.sInf_mem hne).2.mono hle, fun h ↦ Nat.sInf_le ⟨hd, h⟩⟩

/-- Graph isomorphisms preserve `separationDimension`. -/
theorem separationDimension_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : separationDimension G = separationDimension H := by
  simp only [separationDimension, hasBoxSeparatingEmbedding_congr e]

/-! ### 5. Delaunay Graphs and Conflict-Free Colorings -/

/-- The Delaunay graph `D_𝒞(P)` of a finite point set `P : Finset X` with respect to a set system
`𝒞 : Set (Set X)`: distinct vertices `x, y : P` are adjacent iff `C ∩ P = {x, y}` for some
`C ∈ 𝒞`. -/
def delaunayGraph {X : Type*} (𝒞 : Set (Set X)) (P : Finset X) : SimpleGraph P where
  Adj x y := x ≠ y ∧ ∃ C ∈ 𝒞, C ∩ (P : Set X) = {(x : X), (y : X)}
  symm := ⟨by
    rintro x y ⟨hne, C, hC, hCP⟩
    exact ⟨hne.symm, C, hC, hCP.trans (Set.pair_comm _ _)⟩⟩
  loopless := ⟨by rintro x ⟨hne, _⟩; exact hne rfl⟩

/-- Definitional expansion of `delaunayGraph`. -/
theorem delaunayGraph_def {X : Type*} (𝒞 : Set (Set X)) (P : Finset X) :
    delaunayGraph 𝒞 P =
      ⟨fun x y ↦ x ≠ y ∧ ∃ C ∈ 𝒞, C ∩ (P : Set X) = {(x : X), (y : X)},
        ⟨by
          rintro x y ⟨hne, C, hC, hCP⟩
          exact ⟨hne.symm, C, hC, hCP.trans (Set.pair_comm _ _)⟩⟩,
        ⟨by rintro x ⟨hne, _⟩; exact hne rfl⟩⟩ := rfl

@[simp, grind =]
theorem delaunayGraph_adj {X : Type*} {𝒞 : Set (Set X)} {P : Finset X} (x y : P) :
    (delaunayGraph 𝒞 P).Adj x y ↔
      x ≠ y ∧ ∃ C ∈ 𝒞, C ∩ (P : Set X) = {(x : X), (y : X)} := Iff.rfl

/-- The Delaunay graph of a finite point set `P` in `ℝᵈ` with respect to all closed axis-parallel
boxes (`AxisBox d`). -/
def boxDelaunayGraph {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) : SimpleGraph P :=
  delaunayGraph (Set.range fun B : AxisBox d ↦ (B : Set (EuclideanSpace ℝ (Fin d)))) P

/-- Definitional expansion of `boxDelaunayGraph`. -/
theorem boxDelaunayGraph_def {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    boxDelaunayGraph P =
      delaunayGraph (Set.range fun B : AxisBox d ↦ (B : Set (EuclideanSpace ℝ (Fin d)))) P := rfl

@[simp, grind =]
theorem boxDelaunayGraph_adj {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))} (x y : P) :
    (boxDelaunayGraph P).Adj x y ↔
      x ≠ y ∧ ∃ B : AxisBox d,
        (B : Set (EuclideanSpace ℝ (Fin d))) ∩ (P : Set (EuclideanSpace ℝ (Fin d))) =
          {(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))} := by
  simp [boxDelaunayGraph]

/-- Two points `x, y : P` are adjacent in `boxDelaunayGraph P` iff `x ≠ y` and the minimal spanned
box `AxisBox.span x y` contains no point of `P` other than `x` and `y`. -/
theorem boxDelaunayGraph_adj_iff_span {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))} (x y : P) :
    (boxDelaunayGraph P).Adj x y ↔
      x ≠ y ∧
        (AxisBox.span (x : EuclideanSpace ℝ (Fin d)) y : Set (EuclideanSpace ℝ (Fin d))) ∩
            (P : Set (EuclideanSpace ℝ (Fin d))) =
          {(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))} := by
  rw [boxDelaunayGraph_adj]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨AxisBox.span x y, h⟩⟩
  rintro ⟨B, hB⟩
  apply Set.Subset.antisymm
  · have hxB : (x : EuclideanSpace ℝ (Fin d)) ∈ B := by
      have hx : (x : EuclideanSpace ℝ (Fin d)) ∈ (B : Set _) ∩ (P : Set _) := by
        rw [hB]; exact Or.inl rfl
      exact hx.1
    have hyB : (y : EuclideanSpace ℝ (Fin d)) ∈ B := by
      have hy : (y : EuclideanSpace ℝ (Fin d)) ∈ (B : Set _) ∩ (P : Set _) := by
        rw [hB]; exact Or.inr rfl
      exact hy.1
    calc (AxisBox.span (x : EuclideanSpace ℝ (Fin d)) y : Set _) ∩ (P : Set _)
        ⊆ (B : Set _) ∩ (P : Set _) := Set.inter_subset_inter_left _ (AxisBox.span_subset hxB hyB)
      _ = {(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))} := hB
  · rintro z (rfl | rfl)
    · exact ⟨SetLike.mem_coe.mpr (AxisBox.left_mem_span _ _), x.2⟩
    · exact ⟨SetLike.mem_coe.mpr (AxisBox.right_mem_span _ _), y.2⟩

/-- A coloring `χ : P → α` of a finite point set `P : Finset X` is conflict-free with respect to a
set system `𝒞 : Set (Set X)` if every `C ∈ 𝒞` having nonempty intersection with `P` contains a
unique point of `P` of some color `c : α`. -/
def IsConflictFreeColoring {X α : Type*} (𝒞 : Set (Set X)) (P : Finset X) (χ : P → α) : Prop :=
  ∀ C ∈ 𝒞, (C ∩ (P : Set X)).Nonempty → ∃ c : α, ∃! p : P, (p : X) ∈ C ∧ χ p = c

/-- Definitional expansion of `IsConflictFreeColoring`. -/
theorem isConflictFreeColoring_def {X α : Type*} (𝒞 : Set (Set X)) (P : Finset X) (χ : P → α) :
    IsConflictFreeColoring 𝒞 P χ ↔
      ∀ C ∈ 𝒞, (C ∩ (P : Set X)).Nonempty → ∃ c : α, ∃! p : P, (p : X) ∈ C ∧ χ p = c := Iff.rfl

/-- Every color class `{p : P | χ p = c}` of a conflict-free coloring `χ` of `P` with respect to
`𝒞` is an independent set in `delaunayGraph 𝒞 P`. -/
theorem isIndepSet_colorClass_of_isConflictFreeColoring {X α : Type*}
    {𝒞 : Set (Set X)} {P : Finset X} {χ : P → α}
    (hcf : IsConflictFreeColoring 𝒞 P χ) (c : α) :
    (delaunayGraph 𝒞 P).IsIndepSet {p : P | χ p = c} := by
  rintro x hx y hy hne ⟨_, C, hC, hCP⟩
  have hnonempty : (C ∩ (P : Set X)).Nonempty :=
    ⟨x, by rw [hCP]; exact Or.inl rfl⟩
  obtain ⟨c₀, p, ⟨hpC, hpcol⟩, huniq⟩ := hcf C hC hnonempty
  have hp_mem : (p : X) ∈ ({(x : X), (y : X)} : Set X) := by
    rw [← hCP]; exact ⟨hpC, p.2⟩
  have hxC : (x : X) ∈ C := by
    have : (x : X) ∈ C ∩ (P : Set X) := by rw [hCP]; exact Or.inl rfl
    exact this.1
  have hyC : (y : X) ∈ C := by
    have : (y : X) ∈ C ∩ (P : Set X) := by rw [hCP]; exact Or.inr rfl
    exact this.1
  rcases hp_mem with hpx | hpy
  · have hp_eq : p = x := Subtype.ext hpx
    subst hp_eq
    have hc₀ : c = c₀ := hx.symm.trans hpcol
    exact hne (huniq y ⟨hyC, hy.trans hc₀⟩).symm
  · have hp_eq : p = y := Subtype.ext hpy
    subst hp_eq
    have hc₀ : c = c₀ := hy.symm.trans hpcol
    exact hne (huniq x ⟨hxC, hx.trans hc₀⟩)

/-- A conflict-free coloring `χ : P → α` with respect to `𝒞` induces a proper graph coloring of
`delaunayGraph 𝒞 P`. -/
def IsConflictFreeColoring.toDelaunayColoring {X α : Type*}
    {𝒞 : Set (Set X)} {P : Finset X} {χ : P → α}
    (hcf : IsConflictFreeColoring 𝒞 P χ) : (delaunayGraph 𝒞 P).Coloring α :=
  SimpleGraph.Coloring.mk χ fun {x y} hadj hcol ↦
    isIndepSet_colorClass_of_isConflictFreeColoring hcf (χ x)
      (show x ∈ {p : P | χ p = χ x} from rfl)
      (show y ∈ {p : P | χ p = χ x} from hcol.symm) hadj.1 hadj

@[simp, grind =]
theorem IsConflictFreeColoring.toDelaunayColoring_apply {X α : Type*}
    {𝒞 : Set (Set X)} {P : Finset X} {χ : P → α}
    (hcf : IsConflictFreeColoring 𝒞 P χ) (p : P) :
    hcf.toDelaunayColoring p = χ p := rfl

end Papers.arxiv_2301_10129
