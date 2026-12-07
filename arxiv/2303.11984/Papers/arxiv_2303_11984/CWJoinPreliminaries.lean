module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kengo Okura, "On the Homotopy Type of the
   Polyhedral Join over the Independence Complex of a Forest", arXiv:2303.11984,
   https://arxiv.org/abs/2303.11984. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.CWComplex.Join
public import PaperLib.Topology.CWComplex.JoinSphere
public import PaperLib.Topology.CWComplex.JoinCW
public import PaperLib.Topology.Homotopy.JoinGluing
public import PaperLib.Topology.Homotopy.WedgeSum

import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.CWComplex.Classical.Image
import TauCeti.Topology.CWComplex.Classical.Sigma
import TauCeti.Topology.CWComplex.Classical.WedgeCircles

/-!
# CW Joins, Wedge Sums, and Homotopy Preliminaries

Formalization of Section 2 (topological wedge, join, and unreduced suspension preliminaries) of
Kengo Okura, *On the Homotopy Type of the Polyhedral Join over the Independence Complex of a
Forest* (`arXiv:2303.11984v1`).

## Main declarations

- `Papers.arxiv_2303_11984.TopWedge`, `Papers.arxiv_2303_11984.nCopyWedge`,
  `Papers.arxiv_2303_11984.wedgeThreeFamily`, `Papers.arxiv_2303_11984.wedgeThreePt`:
  binary, `n`-copy, and three-fold pointed wedge sums, with `0`/`1`-copy and `S⁰` wedge
  identifications and CW basepoint-independence up to homotopy equivalence.
- `Papers.arxiv_2303_11984.prop_2_1_subcomplex`,
  `Papers.arxiv_2303_11984.prop_2_1_union_left`,
  `Papers.arxiv_2303_11984.prop_2_1_union_right`,
  `Papers.arxiv_2303_11984.prop_2_1_inter`: subcomplex closure and distributivity of joins over
  unions and intersections of CW subcomplexes.
- `Papers.arxiv_2303_11984.lemma22Part1At`, `Papers.arxiv_2303_11984.lemma_2_2_part1`,
  `Papers.arxiv_2303_11984.lemma22Part2At`, `Papers.arxiv_2303_11984.lemma_2_2_part2`,
  `Papers.arxiv_2303_11984.lemma_2_2_part2_counterexample`: CW subcomplex gluing along a
  null-homotopic intersection, the repaired wedge decomposition requiring nonempty intersection,
  and a counterexample on `Circle ⊕ Circle` showing Part 2 fails when `X₁ ⊓ X₂ = ⊥`.
- `Papers.arxiv_2303_11984.prop_2_3_disjoint_join`,
  `Papers.arxiv_2303_11984.prop_2_3_disjoint_suspension_ulift`,
  `Papers.arxiv_2303_11984.prop_2_3_disjoint_suspension`: join and suspension of a disjoint
  union of finite nonempty CW complexes.
- `Papers.arxiv_2303_11984.prop_2_4_wedge_join`,
  `Papers.arxiv_2303_11984.prop_2_4_wedge_suspension`: join and suspension of a wedge sum of
  finite nonempty CW complexes.

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`, Section 2, `L208-317`):
  - `L213-230`: `TopWedge`, `nCopyWedge`, `nCopyWedgeZero`, `nCopyWedgeOne`,
    `nCopyWedgeSphereZero`, `topWedgeNCopyWedgeSphereZero`, `wedgeSum_basepoint_homotopyEquiv`.
  - Proposition 2.1 (`L235-246`): `prop_2_1_subcomplex`, `prop_2_1_union_left`,
    `prop_2_1_union_right`, `prop_2_1_inter`.
  - Lemma 2.2 (`L253-279`): `lemma22Part1At`, `lemma_2_2_part1`,
    `lemma22Part2At`, `lemma_2_2_part2`, `lemma_2_2_part2_counterexample`.
  - Proposition 2.3 (`L281-298`): `prop_2_3_disjoint_join`,
    `prop_2_3_disjoint_suspension_ulift`, `prop_2_3_disjoint_suspension`.
  - Proposition 2.4 (`L300-317`): `prop_2_4_wedge_join`, `prop_2_4_wedge_suspension`.

## Formalization notes

- Lemma 2.2 (Part 2, `L259-262`) omits the nonemptiness hypothesis
  `X₁ ∩ X₂ ≠ ∅`: when `X₁ ∩ X₂ = ⊥` (witnessed by `Circle ⊕ Circle` in
  `lemma_2_2_part2_counterexample`), `Σ(X₁ ∩ X₂) ≅ S⁰` is disconnected and the three-fold wedge
  sum acquires an isolated singleton component with trivial fundamental group, so it is not
  homotopy equivalent to `Circle ⊕ Circle`.
- Inside the proof of Lemma 2.2 (`L276`), `\Sigma (X_1 \cup X_2)` is a typographical slip for
  `\Sigma (X_1 \cap X_2)`.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex unitInterval
open scoped ContinuousMap

namespace Papers.arxiv_2303_11984

universe u v

/-! ### 1. Wedge Sum Conventions, `n`-Fold Wedges, and Basepoint Independence -/

section WedgeConventions

/-- Binary pointed wedge sum `(X, x₀) ∨ (Y, y₀)`. -/
abbrev TopWedge {X Y : Type u} (x₀ : X) (y₀ : Y) : Type u :=
  TauCeti.WedgeSum (TauCeti.WedgeSum.pairPt x₀ y₀)

/-- Definitional formula for `TopWedge`. -/
theorem topWedge_def {X Y : Type u} (x₀ : X) (y₀ : Y) :
    TopWedge x₀ y₀ = TauCeti.WedgeSum (TauCeti.WedgeSum.pairPt x₀ y₀) := rfl

/-- The `n`-fold pointed wedge sum `⋁_n (X, x₀)` of `n` copies of `(X, x₀)`. -/
abbrev nCopyWedge {X : Type u} (n : ℕ) (x₀ : X) : Type u :=
  TauCeti.WedgeSum (fun _ : Fin n ↦ x₀)

/-- Definitional formula for `nCopyWedge`. -/
theorem nCopyWedge_def {X : Type u} (n : ℕ) (x₀ : X) :
    nCopyWedge n x₀ = TauCeti.WedgeSum (fun _ : Fin n ↦ x₀) := rfl

/-- Three-summand family `Fin 3 → Type u` for ternary wedge sums. -/
abbrev wedgeThreeFamily (X₀ X₁ X₂ : Type u) : Fin 3 → Type u
  | ⟨0, _⟩ => X₀
  | ⟨1, _⟩ => X₁
  | ⟨2, _⟩ => X₂

/-- Product-wise topological space instances on `wedgeThreeFamily`. -/
@[instance_reducible]
scoped instance instTopologicalSpaceWedgeThreeFamily (X₀ X₁ X₂ : Type u)
    [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace X₂] :
    ∀ i, TopologicalSpace (wedgeThreeFamily X₀ X₁ X₂ i)
  | ⟨0, _⟩ => inferInstanceAs (TopologicalSpace X₀)
  | ⟨1, _⟩ => inferInstanceAs (TopologicalSpace X₁)
  | ⟨2, _⟩ => inferInstanceAs (TopologicalSpace X₂)

/-- Basepoint tuple `(x₀, x₁, x₂)` for `wedgeThreeFamily X₀ X₁ X₂`. -/
@[expose]
def wedgeThreePt {X₀ X₁ X₂ : Type u} (x₀ : X₀) (x₁ : X₁) (x₂ : X₂) :
    ∀ i, wedgeThreeFamily X₀ X₁ X₂ i
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂

/-- The `0`-fold wedge sum of `(X, x₀)` is homeomorphic to a one-point space. -/
def nCopyWedgeZero {X : Type u} [TopologicalSpace X] (x₀ : X) :
    nCopyWedge 0 x₀ ≃ₜ PUnit.{u + 1} :=
  TauCeti.WedgeSum.isEmptyHomeomorphPUnit (fun _ : Fin 0 ↦ x₀)

/-- The `1`-fold wedge sum of `(X, x₀)` is homeomorphic to `X`. -/
def nCopyWedgeOne {X : Type u} [TopologicalSpace X] (x₀ : X) :
    nCopyWedge 1 x₀ ≃ₜ X :=
  TauCeti.WedgeSum.uniqueHomeomorph (fun _ : Fin 1 ↦ x₀)

/-- Basepoint of the Euclidean `0`-sphere `sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`. -/
@[expose]
def sphereZeroBase : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨TauCeti.spherePole (ι := Fin 1) (n := 0) (by simp),
    TauCeti.spherePole_mem_sphere (ι := Fin 1) (n := 0) (by simp)⟩

/-- The `n`-fold wedge sum of the `0`-sphere `S⁰` is homeomorphic to `Fin (n + 1)`. -/
def nCopyWedgeSphereZero (n : ℕ) :
    nCopyWedge n sphereZeroBase ≃ₜ Fin (n + 1) :=
  TauCeti.WedgeSum.constSphereZeroHomeomorphFin n

/-- Basepoint `⟨1, _⟩` of the `0`-sphere `sphere (0 : ℝ) 1` in `ℝ`. -/
@[expose]
def realSphereZeroBase : sphere (0 : ℝ) 1 :=
  ⟨1, mem_sphere_zero_iff_norm.2 norm_one⟩

private lemma realSphereZero_eq_or_neg (v : sphere (0 : ℝ) 1) :
    v = realSphereZeroBase ∨ v = -realSphereZeroBase := by
  have hv : |v.1| = 1 := Real.norm_eq_abs v.1 ▸ mem_sphere_zero_iff_norm.1 v.2
  rcases abs_eq zero_le_one |>.1 hv with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h

private def realSphereZeroHomeomorphBool : sphere (0 : ℝ) 1 ≃ₜ Bool := by
  classical
  have hne : -realSphereZeroBase ≠ realSphereZeroBase := by
    intro h; have h1 : (-1 : ℝ) = 1 := congrArg Subtype.val h; norm_num at h1
  let f : sphere (0 : ℝ) 1 → Bool := fun v ↦ decide (v = realSphereZeroBase)
  have : Finite (sphere (0 : ℝ) 1) := Finite.of_injective f fun v w hvw ↦ by
    rcases realSphereZero_eq_or_neg v with hv | hv <;>
      rcases realSphereZero_eq_or_neg w with hw | hw <;> simp_all [f]
  let _ : DiscreteTopology (sphere (0 : ℝ) 1) := Finite.instDiscreteTopology
  exact
    { toFun := f
      invFun := fun b ↦ if b then realSphereZeroBase else -realSphereZeroBase
      left_inv := fun v ↦ by rcases realSphereZero_eq_or_neg v with hv | hv <;> simp [f, hv, hne]
      right_inv := fun b ↦ by cases b <;> simp [f, hne]
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- The `n`-fold wedge sum of `sphere (0 : ℝ) 1` at `1` is homeomorphic to `Fin (n + 1)`. -/
def nCopyWedgeRealSphereZero (n : ℕ) :
    nCopyWedge n realSphereZeroBase ≃ₜ Fin (n + 1) :=
  (TauCeti.WedgeSum.congrHomeomorph (fun _ : Fin n ↦ realSphereZeroHomeomorphBool)
    (fun _ ↦ by simp [realSphereZeroHomeomorphBool])).trans
    (TauCeti.WedgeSum.constBoolHomeomorphFin n)

/-- Universe-lifted identification `X ∨ ⋁_n S⁰ ≃ₜ X ⊕ Fin n`. -/
def topWedgeNCopyWedgeSphereZero {X : Type u} [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    TopWedge x₀ (ULift.up.{u} (TauCeti.WedgeSum.base (fun _ : Fin n ↦ sphereZeroBase))) ≃ₜ
      X ⊕ Fin n :=
  let eS := Homeomorph.ulift.trans ((nCopyWedgeSphereZero n).trans
    (TauCeti.WedgeSum.constBoolHomeomorphFin n).symm)
  let eB : TauCeti.WedgeSum (fun _ : Fin n ↦ true) ≃ₜ
      TauCeti.WedgeSum (fun _ : Fin n ↦ ULift.up.{u} true) :=
    TauCeti.WedgeSum.congrHomeomorph (fun _ ↦ Homeomorph.ulift.symm) (fun _ ↦ rfl)
  let eR : ULift.{u} (nCopyWedge n sphereZeroBase) ≃ₜ
      TauCeti.WedgeSum (fun _ : Fin n ↦ ULift.up.{u} true) := eS.trans eB
  have h0 : (TauCeti.WedgeSum.constBoolHomeomorphFin n).symm 0 =
      TauCeti.WedgeSum.base (fun _ : Fin n ↦ true) :=
    (TauCeti.WedgeSum.constBoolHomeomorphFin n).symm_apply_eq.2
      (TauCeti.WedgeSum.constBoolHomeomorphFin_base n).symm
  have heR : eR (ULift.up.{u} (TauCeti.WedgeSum.base (fun _ : Fin n ↦ sphereZeroBase))) =
      TauCeti.WedgeSum.base (fun _ : Fin n ↦ ULift.up.{u} true) := by
    change eB ((TauCeti.WedgeSum.constBoolHomeomorphFin n).symm
      (TauCeti.WedgeSum.constSphereZeroHomeomorphFin n
        (TauCeti.WedgeSum.base (fun _ : Fin n ↦ sphereZeroBase)))) = _
    simp only [sphereZeroBase, TauCeti.WedgeSum.constSphereZeroHomeomorphFin_base, h0]
    exact TauCeti.WedgeSum.congrHomeomorph_base (fun _ ↦ Homeomorph.ulift.symm) (fun _ ↦ rfl)
  (TauCeti.WedgeSum.congrHomeomorph
    (Bool.rec (Homeomorph.refl X) eR) (fun b ↦ by cases b <;> simp [heR])).trans
    (TauCeti.WedgeSum.pairConstULiftBoolHomeomorphSum x₀ n)

/-- Basepoint homotopy extension property for a binary wedge sum `TopWedge x₀ y₀`. -/
theorem topWedge_hasHomotopyExtensionProperty_base {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (hxcl : IsClosed ({x₀} : Set X)) (hycl : IsClosed ({y₀} : Set Y))
    (hx : TauCeti.HasHomotopyExtensionProperty ({x₀} : Set X))
    (hy : TauCeti.HasHomotopyExtensionProperty ({y₀} : Set Y)) :
    TauCeti.HasHomotopyExtensionProperty
      ({TauCeti.WedgeSum.base (TauCeti.WedgeSum.pairPt x₀ y₀)} : Set (TopWedge x₀ y₀)) :=
  TauCeti.WedgeSum.hasHomotopyExtensionProperty_base (TauCeti.WedgeSum.pairPt x₀ y₀)
    (fun b ↦ match b with | false => hxcl | true => hycl)
    (fun b ↦ match b with | false => hx | true => hy)

private theorem pairFamilyT2 (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] :
    ∀ b, T2Space (TauCeti.WedgeSum.pairFamily X Y b) :=
  fun b ↦ Bool.rec ‹T2Space X› ‹T2Space Y› b

@[instance_reducible]
private def pairFamilyCW (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)] :
    ∀ b, CWComplex (univ : Set (TauCeti.WedgeSum.pairFamily X Y b)) :=
  fun b ↦ Bool.rec ‹CWComplex (univ : Set X)› ‹CWComplex (univ : Set Y)› b

private theorem pairFamilyFinite (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [hX : CWComplex (univ : Set X)] [hY : CWComplex (univ : Set Y)]
    [hFinX : RelCWComplex.Finite (univ : Set X)] [hFinY : RelCWComplex.Finite (univ : Set Y)] :
    let _ := pairFamilyCW X Y
    ∀ b, RelCWComplex.Finite (univ : Set (TauCeti.WedgeSum.pairFamily X Y b)) :=
  let _ := pairFamilyCW X Y
  fun b ↦ Bool.rec hFinX hFinY b

/-- Finite CW complex structure on `TopWedge x₀ y₀` when `x₀` and `y₀` are `0`-cells. -/
@[instance_reducible]
def topWedgeCWComplexUniv {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] {x₀ : X} {y₀ : Y}
    (hx₀ : x₀ ∈ skeletonLT (univ : Set X) 1) (hy₀ : y₀ ∈ skeletonLT (univ : Set Y) 1) :
    CWComplex (univ : Set (TopWedge x₀ y₀)) :=
  let _ := pairFamilyT2 X Y
  let _ := pairFamilyCW X Y
  let _ := pairFamilyFinite X Y
  TauCeti.WedgeSum.cwComplexUniv (TauCeti.WedgeSum.pairPt x₀ y₀) (fun b ↦ Bool.rec hx₀ hy₀ b)

/-- The CW structure `topWedgeCWComplexUniv` is finite whenever `X` and `Y` are finite CW
complexes. -/
theorem topWedge_finite_cwComplexUniv {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] {x₀ : X} {y₀ : Y}
    (hx₀ : x₀ ∈ skeletonLT (univ : Set X) 1) (hy₀ : y₀ ∈ skeletonLT (univ : Set Y) 1) :
    let _ := topWedgeCWComplexUniv hx₀ hy₀
    RelCWComplex.Finite (univ : Set (TopWedge x₀ y₀)) :=
  let _ := pairFamilyT2 X Y
  let _ := pairFamilyCW X Y
  let _ := pairFamilyFinite X Y
  TauCeti.WedgeSum.finite_cwComplexUniv (TauCeti.WedgeSum.pairPt x₀ y₀)
    (fun b ↦ Bool.rec hx₀ hy₀ b)

/-- Any point in the `0`-skeleton of a whole-space Hausdorff CW complex has the homotopy extension
property as a singleton subset. -/
theorem hasHomotopyExtensionProperty_of_mem_skeletonLT_one {X : Type u} [TopologicalSpace X]
    [T2Space X] [CWComplex (univ : Set X)] {x : X} (hx : x ∈ skeletonLT (univ : Set X) 1) :
    TauCeti.HasHomotopyExtensionProperty ({x} : Set X) := by
  have hsub : TauCeti.HasHomotopyExtensionProperty
      ({(⟨x, mem_univ x⟩ : (univ : Set X))} : Set (univ : Set X)) :=
    Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
      (C := (univ : Set X)) (x := ⟨x, mem_univ x⟩) hx
  simpa using TauCeti.HasHomotopyExtensionProperty.of_homeomorph_singleton
    isClosed_singleton hsub (Homeomorph.Set.univ X)

private theorem pathConnectedSpace_of_connected_cw {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [ConnectedSpace X] : PathConnectedSpace X := by
  have hpc : IsPathConnected (univ : Set X) :=
    (Topology.CWComplex.isConnected_iff_isPathConnected (C := (univ : Set X))).1
      isConnected_univ
  exact pathConnectedSpace_iff_univ.2 hpc

/-- Replacing `0`-cell basepoints in a wedge sum of connected Hausdorff CW complexes preserves the
pointed homotopy type. -/
theorem wedgeSum_basepoint_pointedHomotopyEquiv {ι : Type u} {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, CWComplex (univ : Set (X i))]
    [∀ i, ConnectedSpace (X i)] {x y : ∀ i, X i}
    (hx : ∀ i, x i ∈ skeletonLT (univ : Set (X i)) 1)
    (hy : ∀ i, y i ∈ skeletonLT (univ : Set (X i)) 1) :
    Nonempty (TauCeti.PointedHomotopyEquiv (TauCeti.WedgeSum x) (TauCeti.WedgeSum.base x)
      (TauCeti.WedgeSum y) (TauCeti.WedgeSum.base y)) := by
  have : ∀ i, PathConnectedSpace (X i) := fun _ ↦ pathConnectedSpace_of_connected_cw
  exact TauCeti.WedgeSum.pointedHomotopyEquivCongr_of_hep
    (fun _ ↦ isClosed_singleton)
    (fun i ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hx i))
    (fun _ ↦ isClosed_singleton)
    (fun i ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hy i))
    (fun i ↦ ContinuousMap.HomotopyEquiv.refl (X i)) (fun i ↦ PathConnectedSpace.joined _ _)

/-- Replacing `0`-cell basepoints in a wedge sum of connected Hausdorff CW complexes preserves the
homotopy type. -/
theorem wedgeSum_basepoint_homotopyEquiv {ι : Type u} {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] [∀ i, CWComplex (univ : Set (X i))]
    [∀ i, ConnectedSpace (X i)] {x y : ∀ i, X i}
    (hx : ∀ i, x i ∈ skeletonLT (univ : Set (X i)) 1)
    (hy : ∀ i, y i ∈ skeletonLT (univ : Set (X i)) 1) :
    Nonempty (TauCeti.WedgeSum x ≃ₕ TauCeti.WedgeSum y) := by
  have : ∀ i, PathConnectedSpace (X i) := fun _ ↦ pathConnectedSpace_of_connected_cw
  exact TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    (fun _ ↦ isClosed_singleton)
    (fun i ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hx i))
    (fun _ ↦ isClosed_singleton)
    (fun i ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one (hy i))
    (fun i ↦ ContinuousMap.HomotopyEquiv.refl (X i))

/-- Binary specialization of `wedgeSum_basepoint_homotopyEquiv`: replacing `0`-cell basepoints in
`TopWedge` preserves the homotopy type when `X` and `Y` are connected Hausdorff CW complexes. -/
theorem topWedge_basepoint_homotopyEquiv {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [ConnectedSpace X] [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set Y)] [ConnectedSpace Y] {x₀ x₁ : X} {y₀ y₁ : Y}
    (hx₀ : x₀ ∈ skeletonLT (univ : Set X) 1) (hx₁ : x₁ ∈ skeletonLT (univ : Set X) 1)
    (hy₀ : y₀ ∈ skeletonLT (univ : Set Y) 1) (hy₁ : y₁ ∈ skeletonLT (univ : Set Y) 1) :
    Nonempty (TopWedge x₀ y₀ ≃ₕ TopWedge x₁ y₁) :=
  let _ := pairFamilyT2 X Y
  let _ := pairFamilyCW X Y
  let _ : ∀ b, ConnectedSpace (TauCeti.WedgeSum.pairFamily X Y b) :=
    fun b ↦ Bool.rec ‹ConnectedSpace X› ‹ConnectedSpace Y› b
  wedgeSum_basepoint_homotopyEquiv
    (fun b ↦ Bool.rec hx₀ hy₀ b)
    (fun b ↦ Bool.rec hx₁ hy₁ b)

end WedgeConventions

/-! ### 2. Proposition 2.1: Subcomplexes and Distributivity of Joins -/

section Proposition21

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [hX : CWComplex (univ : Set X)]
  [hFinX : RelCWComplex.Finite (univ : Set X)] [TopologicalSpace Y] [T2Space Y]
  [hY : CWComplex (univ : Set Y)] [hFinY : RelCWComplex.Finite (univ : Set Y)]

/-- Subcomplex closure of topological joins: `E₁ * F₁` is realized by the subcomplex
`TopJoin.subjoinSubcomplex E₁ F₁` of `TopJoin X Y`, canonically homeomorphic to `TopJoin E₁ F₁`.
-/
def prop21SubcomplexHomeomorph (E₁ : Subcomplex (univ : Set X)) (F₁ : Subcomplex (univ : Set Y)) :
    TopJoin E₁ F₁ ≃ₜ (TopJoin.subjoinSubcomplex E₁ F₁ : Set (TopJoin X Y)) :=
  TopJoin.subjoinSubcomplexHomeomorph E₁ F₁

/-- Proposition 2.1 (subcomplex closure): `TopJoin E₁ F₁ ≃ₜ TopJoin.subjoinSubcomplex E₁ F₁`. -/
theorem prop_2_1_subcomplex (E₁ : Subcomplex (univ : Set X)) (F₁ : Subcomplex (univ : Set Y)) :
    Nonempty (TopJoin E₁ F₁ ≃ₜ (TopJoin.subjoinSubcomplex E₁ F₁ : Set (TopJoin X Y))) :=
  ⟨prop21SubcomplexHomeomorph E₁ F₁⟩

/-- Distributivity of topological joins over binary unions on the left:
`(E₁ ∪ E₂) * F ≃ₜ (E₁ * F) ∪ (E₂ * F)` inside `TopJoin X Y`. -/
def prop21UnionLeftHomeomorph (E₁ E₂ : Subcomplex (univ : Set X)) (F : Subcomplex (univ : Set Y)) :
    TopJoin ↥(E₁ ⊔ E₂) F ≃ₜ
      ↥(TopJoin.subjoinSubcomplex E₁ F ⊔ TopJoin.subjoinSubcomplex E₂ F) :=
  (TopJoin.subjoinSubcomplexHomeomorph (E₁ ⊔ E₂) F).trans
    (Homeomorph.setCongr (congrArg SetLike.coe (TopJoin.subjoinSubcomplex_sup_left E₁ E₂ F)))

/-- Proposition 2.1 (left union distributivity):
`(E₁ ∪ E₂) * F ≃ₜ (E₁ * F) ∪ (E₂ * F)` inside `TopJoin X Y`. -/
theorem prop_2_1_union_left (E₁ E₂ : Subcomplex (univ : Set X)) (F : Subcomplex (univ : Set Y)) :
    Nonempty (TopJoin ↥(E₁ ⊔ E₂) F ≃ₜ
      ↥(TopJoin.subjoinSubcomplex E₁ F ⊔ TopJoin.subjoinSubcomplex E₂ F)) :=
  ⟨prop21UnionLeftHomeomorph E₁ E₂ F⟩

/-- Distributivity of topological joins over binary unions on the right:
`E * (F₁ ∪ F₂) ≃ₜ (E * F₁) ∪ (E * F₂)` inside `TopJoin X Y`. -/
def prop21UnionRightHomeomorph (E : Subcomplex (univ : Set X)) (F₁ F₂ : Subcomplex (univ : Set Y)) :
    TopJoin E ↥(F₁ ⊔ F₂) ≃ₜ
      ↥(TopJoin.subjoinSubcomplex E F₁ ⊔ TopJoin.subjoinSubcomplex E F₂) :=
  (TopJoin.subjoinSubcomplexHomeomorph E (F₁ ⊔ F₂)).trans
    (Homeomorph.setCongr (congrArg SetLike.coe (TopJoin.subjoinSubcomplex_sup_right E F₁ F₂)))

/-- Proposition 2.1 (right union distributivity):
`E * (F₁ ∪ F₂) ≃ₜ (E * F₁) ∪ (E * F₂)` inside `TopJoin X Y`. -/
theorem prop_2_1_union_right (E : Subcomplex (univ : Set X)) (F₁ F₂ : Subcomplex (univ : Set Y)) :
    Nonempty (TopJoin E ↥(F₁ ⊔ F₂) ≃ₜ
      ↥(TopJoin.subjoinSubcomplex E F₁ ⊔ TopJoin.subjoinSubcomplex E F₂)) :=
  ⟨prop21UnionRightHomeomorph E F₁ F₂⟩

/-- Distributivity of topological joins over binary intersections:
`(E₁ ∩ E₂) * (F₁ ∩ F₂) ≃ₜ (E₁ * F₁) ∩ (E₂ * F₂)` inside `TopJoin X Y`. -/
def prop21InterHomeomorph (E₁ E₂ : Subcomplex (univ : Set X)) (F₁ F₂ : Subcomplex (univ : Set Y)) :
    TopJoin ↥(E₁ ⊓ E₂) ↥(F₁ ⊓ F₂) ≃ₜ
      ↥(TopJoin.subjoinSubcomplex E₁ F₁ ⊓ TopJoin.subjoinSubcomplex E₂ F₂) :=
  (TopJoin.subjoinSubcomplexHomeomorph (E₁ ⊓ E₂) (F₁ ⊓ F₂)).trans
    (Homeomorph.setCongr (congrArg SetLike.coe (TopJoin.subjoinSubcomplex_inf E₁ E₂ F₁ F₂)))

/-- Proposition 2.1 (intersection distributivity):
`(E₁ ∩ E₂) * (F₁ ∩ F₂) ≃ₜ (E₁ * F₁) ∩ (E₂ * F₂)` inside `TopJoin X Y`. -/
theorem prop_2_1_inter (E₁ E₂ : Subcomplex (univ : Set X)) (F₁ F₂ : Subcomplex (univ : Set Y)) :
    Nonempty (TopJoin ↥(E₁ ⊓ E₂) ↥(F₁ ⊓ F₂) ≃ₜ
      ↥(TopJoin.subjoinSubcomplex E₁ F₁ ⊓ TopJoin.subjoinSubcomplex E₂ F₂)) :=
  ⟨prop21InterHomeomorph E₁ E₂ F₁ F₂⟩

end Proposition21

/-! ### 3. Lemma 2.2: Two-Point Gluing, Repaired Wedge Splitting, and Counterexample -/

section Lemma22

/-- Explicit-basepoint form of Lemma 2.2 Part 1 for a Hausdorff CW complex `C`: if `X₁ ⊔ X₂ = ⊤`
and the inclusions `X₁ ⊓ X₂ → X₁` and `X₁ ⊓ X₂ → X₂` are homotopic to constant maps at `u₀` and
`v₀`, then `C ≃ₕ TwoPointGluing u₀ v₀ ↥(X₁ ⊓ X₂)`. -/
def lemma22Part1At {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    {X₁ X₂ : Subcomplex C} (hsup : X₁ ⊔ X₂ = ⊤) {u₀ : X₁} {v₀ : X₂}
    (hi₁ : (ContinuousMap.inclusion
      (SetLike.coe_subset_coe.2 (inf_le_left : X₁ ⊓ X₂ ≤ X₁))).Homotopic
      (ContinuousMap.const ↥(X₁ ⊓ X₂) u₀))
    (hi₂ : (ContinuousMap.inclusion
      (SetLike.coe_subset_coe.2 (inf_le_right : X₁ ⊓ X₂ ≤ X₂))).Homotopic
      (ContinuousMap.const ↥(X₁ ⊓ X₂) v₀)) :
    C ≃ₕ Topology.Homotopy.TwoPointGluing u₀ v₀ ↥(X₁ ⊓ X₂) :=
  let eTop : C ≃ₜ ↥(X₁ ⊔ X₂) :=
    Homeomorph.setCongr ((congrArg SetLike.coe hsup).trans Subcomplex.coe_top).symm
  eTop.toHomotopyEquiv.trans
    (Topology.CWComplex.homotopyEquivTwoPointGluingOfNullhomotopic hi₁ hi₂)

/-- Lemma 2.2 Part 1: if `X₁ ⊔ X₂ = ⊤` and the inclusions from `X₁ ⊓ X₂` into `X₁` and `X₂` are
null-homotopic, then `C` is homotopy equivalent to `TwoPointGluing u₀ v₀ ↥(X₁ ⊓ X₂)` for the
witnessing constant points `u₀ : X₁` and `v₀ : X₂`. -/
theorem lemma_2_2_part1 {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    {X₁ X₂ : Subcomplex C} (hsup : X₁ ⊔ X₂ = ⊤)
    (hi₁ : (ContinuousMap.inclusion
      (SetLike.coe_subset_coe.2 (inf_le_left : X₁ ⊓ X₂ ≤ X₁))).Nullhomotopic)
    (hi₂ : (ContinuousMap.inclusion
      (SetLike.coe_subset_coe.2 (inf_le_right : X₁ ⊓ X₂ ≤ X₂))).Nullhomotopic) :
    ∃ (u₀ : X₁) (v₀ : X₂), Nonempty (C ≃ₕ Topology.Homotopy.TwoPointGluing u₀ v₀ ↥(X₁ ⊓ X₂)) :=
  ⟨hi₁.choose, hi₂.choose, ⟨lemma22Part1At hsup hi₁.choose_spec hi₂.choose_spec⟩⟩

/-- Explicit-`0`-cell form of Lemma 2.2 Part 2 (repaired with `[Nonempty ↥(X₁ ⊓ X₂)]`): when `X₁`
and `X₂` are connected, `X₁ ⊓ X₂` is nonempty, and both inclusions from `X₁ ⊓ X₂` are
null-homotopic, `C` is homotopy equivalent to `X₁ ∨ X₂ ∨ Σ(X₁ ⊓ X₂)` at any `0`-cells `u₀ ∈ X₁`
and `v₀ ∈ X₂`. -/
def lemma22Part2At {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    {X₁ X₂ : Subcomplex C} (hsup : X₁ ⊔ X₂ = ⊤) [ConnectedSpace X₁] [ConnectedSpace X₂]
    [Nonempty ↥(X₁ ⊓ X₂)]
    (hi₁ : (ContinuousMap.inclusion
      (SetLike.coe_subset_coe.2 (inf_le_left : X₁ ⊓ X₂ ≤ X₁))).Nullhomotopic)
    (hi₂ : (ContinuousMap.inclusion
      (SetLike.coe_subset_coe.2 (inf_le_right : X₁ ⊓ X₂ ≤ X₂))).Nullhomotopic)
    {u₀ : X₁} {v₀ : X₂}
    (hu₀ : (u₀ : X) ∈ skeletonLT (X₁ : Set X) 1) (hv₀ : (v₀ : X) ∈ skeletonLT (X₂ : Set X) 1) :
    C ≃ₕ TauCeti.WedgeSum
      (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(X₁ ⊓ X₂)) u₀ v₀) :=
  let eTop : C ≃ₜ ↥(X₁ ⊔ X₂) :=
    Homeomorph.setCongr ((congrArg SetLike.coe hsup).trans Subcomplex.coe_top).symm
  eTop.toHomotopyEquiv.trans
    (Topology.CWComplex.homotopyEquivWedgeSumOfNullhomotopicOfConnected hi₁ hi₂ hu₀ hv₀)

/-- Repaired Lemma 2.2 Part 2 (existence form with `[Nonempty ↥(X₁ ⊓ X₂)]`). -/
theorem lemma_2_2_part2 {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    {X₁ X₂ : Subcomplex C} (hsup : X₁ ⊔ X₂ = ⊤) [ConnectedSpace X₁] [ConnectedSpace X₂]
    [Nonempty ↥(X₁ ⊓ X₂)]
    (hi₁ : (ContinuousMap.inclusion
      (SetLike.coe_subset_coe.2 (inf_le_left : X₁ ⊓ X₂ ≤ X₁))).Nullhomotopic)
    (hi₂ : (ContinuousMap.inclusion
      (SetLike.coe_subset_coe.2 (inf_le_right : X₁ ⊓ X₂ ≤ X₂))).Nullhomotopic) :
    ∃ (u₀ : X₁) (v₀ : X₂), Nonempty (C ≃ₕ TauCeti.WedgeSum
      (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(X₁ ⊓ X₂)) u₀ v₀)) := by
  obtain ⟨u₀, v₀, ⟨e⟩⟩ :=
    Topology.CWComplex.exists_homotopyEquiv_wedgeSum_of_nullhomotopic_of_connected hi₁ hi₂
  let eTop : C ≃ₜ ↥(X₁ ⊔ X₂) :=
    Homeomorph.setCongr ((congrArg SetLike.coe hsup).trans Subcomplex.coe_top).symm
  exact ⟨u₀, v₀, ⟨eTop.toHomotopyEquiv.trans e⟩⟩

/-! #### Finite CW Structure Helpers for Coproducts and Homeomorphic Images -/

@[instance_reducible]
private def homeomorphFiniteCWComplex {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [CWComplex (univ : Set A)] (e : A ≃ₜ B) :
    CWComplex (univ : Set B) :=
  let hC : e '' (univ : Set A) = (univ : Set B) := image_univ.trans e.surjective.range_eq
  let _ : RelCWComplex (univ : Set B) ∅ := e.isClosedEmbedding.relCWComplex hC (image_empty _)
  RelCWComplex.toCWComplex (univ : Set B)

private theorem homeomorphFiniteCWComplex_finite {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [hA : CWComplex (univ : Set A)]
    [hFinA : RelCWComplex.Finite (univ : Set A)] (e : A ≃ₜ B) :
    let _ := homeomorphFiniteCWComplex e
    RelCWComplex.Finite (univ : Set B) :=
  let _ := homeomorphFiniteCWComplex e
  let hC : e '' (univ : Set A) = (univ : Set B) := image_univ.trans e.surjective.range_eq
  let heq (n : ℕ) := e.isClosedEmbedding.relCWComplexCellEquiv
    (C := (univ : Set A)) (D := ∅) hC (image_empty _) n
  { eventually_isEmpty_cell :=
      (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
        (C := (univ : Set A)) (D := ∅)).mono fun n h ↦ let _ := h; (heq n).isEmpty
    finite_cell := fun n ↦ by
      have : Finite (cell (univ : Set A) n) :=
        RelCWComplex.FiniteType.finite_cell (C := (univ : Set A)) (D := ∅) n
      exact Finite.of_equiv _ (heq n).symm }

private def sumCellMap {X Y : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
    [TopologicalSpace Y] [CWComplex (univ : Set Y)] (n : ℕ) :
    cell (univ : Set X) n ⊕ cell (univ : Set Y) n → PartialEquiv (Fin n → ℝ) (X ⊕ Y)
  | .inl i =>
      let _ := IsClosedEmbedding.inl.relCWComplex
        (C := (univ : Set X)) (D := (∅ : Set X)) (Y := X ⊕ Y) image_univ (image_empty _)
      @map (X ⊕ Y) _ (range (Sum.inl : X → X ⊕ Y)) ∅ _ n
        ((IsClosedEmbedding.inl.relCWComplexCellEquiv
          (C := (univ : Set X)) (D := ∅) image_univ (image_empty _) n).symm i)
  | .inr j =>
      let _ := IsClosedEmbedding.inr.relCWComplex
        (C := (univ : Set Y)) (D := (∅ : Set Y)) (Y := X ⊕ Y) image_univ (image_empty _)
      @map (X ⊕ Y) _ (range (Sum.inr : Y → X ⊕ Y)) ∅ _ n
        ((IsClosedEmbedding.inr.relCWComplexCellEquiv
          (C := (univ : Set Y)) (D := ∅) image_univ (image_empty _) n).symm j)

private lemma sumCellMap_inl_image {X Y : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
    [TopologicalSpace Y] [CWComplex (univ : Set Y)] (n : ℕ) (i : cell (univ : Set X) n)
    (S : Set (Fin n → ℝ)) :
    sumCellMap (X := X) (Y := Y) n (.inl i) '' S =
      Sum.inl '' (map (C := (univ : Set X)) n i '' S) := by
  have hcoe := IsClosedEmbedding.inl.coe_map_relCWComplex
    (C := (univ : Set X)) (D := ∅) (Y := X ⊕ Y) image_univ (image_empty _) n
    ((IsClosedEmbedding.inl.relCWComplexCellEquiv
      (C := (univ : Set X)) (D := ∅) image_univ (image_empty _) n).symm i)
  rw [Equiv.apply_symm_apply] at hcoe
  change (⇑(sumCellMap (X := X) (Y := Y) n (.inl i))) '' S = _
  rw [show (⇑(sumCellMap (X := X) (Y := Y) n (.inl i))) = Sum.inl ∘ map n i from hcoe,
    image_comp]

private lemma sumCellMap_inr_image {X Y : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
    [TopologicalSpace Y] [CWComplex (univ : Set Y)] (n : ℕ) (j : cell (univ : Set Y) n)
    (S : Set (Fin n → ℝ)) :
    sumCellMap (X := X) (Y := Y) n (.inr j) '' S =
      Sum.inr '' (map (C := (univ : Set Y)) n j '' S) := by
  have hcoe := IsClosedEmbedding.inr.coe_map_relCWComplex
    (C := (univ : Set Y)) (D := ∅) (Y := X ⊕ Y) image_univ (image_empty _) n
    ((IsClosedEmbedding.inr.relCWComplexCellEquiv
      (C := (univ : Set Y)) (D := ∅) image_univ (image_empty _) n).symm j)
  rw [Equiv.apply_symm_apply] at hcoe
  change (⇑(sumCellMap (X := X) (Y := Y) n (.inr j))) '' S = _
  rw [show (⇑(sumCellMap (X := X) (Y := Y) n (.inr j))) = Sum.inr ∘ map n j from hcoe,
    image_comp]

@[instance_reducible]
private def sumCWComplex {X Y : Type u} [TopologicalSpace X] [hX : CWComplex (univ : Set X)]
    [hFinX : RelCWComplex.Finite (univ : Set X)] [TopologicalSpace Y]
    [hY : CWComplex (univ : Set Y)] [hFinY : RelCWComplex.Finite (univ : Set Y)] :
    CWComplex (univ : Set (X ⊕ Y)) :=
  CWComplex.mkFinite (univ : Set (X ⊕ Y))
    (fun n ↦ cell (univ : Set X) n ⊕ cell (univ : Set Y) n) sumCellMap
    (by
      have hX := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
        (C := (univ : Set X)) (D := ∅)
      have hY := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
        (C := (univ : Set Y)) (D := ∅)
      exact (hX.and hY).mono fun n ⟨hx, hy⟩ ↦ inferInstanceAs (IsEmpty (_ ⊕ _)))
    (fun n ↦ by
      have : Finite (cell (univ : Set X) n) :=
        RelCWComplex.FiniteType.finite_cell (C := (univ : Set X)) (D := ∅) n
      have : Finite (cell (univ : Set Y) n) :=
        RelCWComplex.FiniteType.finite_cell (C := (univ : Set Y)) (D := ∅) n
      exact inferInstanceAs (Finite (_ ⊕ _)))
    (fun n c ↦ by
      rcases c with i | j
      · exact @source_eq _ _ _ _ (IsClosedEmbedding.inl.relCWComplex
          (C := (univ : Set X)) (D := ∅) (Y := X ⊕ Y) image_univ (image_empty _)) n _
      · exact @source_eq _ _ _ _ (IsClosedEmbedding.inr.relCWComplex
          (C := (univ : Set Y)) (D := ∅) (Y := X ⊕ Y) image_univ (image_empty _)) n _)
    (fun n c ↦ by
      rcases c with i | j
      · exact @continuousOn _ _ _ _ (IsClosedEmbedding.inl.relCWComplex
          (C := (univ : Set X)) (D := ∅) (Y := X ⊕ Y) image_univ (image_empty _)) n _
      · exact @continuousOn _ _ _ _ (IsClosedEmbedding.inr.relCWComplex
          (C := (univ : Set Y)) (D := ∅) (Y := X ⊕ Y) image_univ (image_empty _)) n _)
    (fun n c ↦ by
      rcases c with i | j
      · exact @continuousOn_symm _ _ _ _ (IsClosedEmbedding.inl.relCWComplex
          (C := (univ : Set X)) (D := ∅) (Y := X ⊕ Y) image_univ (image_empty _)) n _
      · exact @continuousOn_symm _ _ _ _ (IsClosedEmbedding.inr.relCWComplex
          (C := (univ : Set Y)) (D := ∅) (Y := X ⊕ Y) image_univ (image_empty _)) n _)
    (by
      rintro ⟨n, c⟩ - ⟨m, d⟩ - hne
      dsimp [Function.onFun]
      rcases c with i | i <;> rcases d with j | j
      · rw [sumCellMap_inl_image, sumCellMap_inl_image, disjoint_image_iff Sum.inl_injective]
        exact RelCWComplex.disjoint_openCell_of_ne fun h ↦ hne (by cases h; rfl)
      · rw [sumCellMap_inl_image, sumCellMap_inr_image, disjoint_left]
        rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
      · rw [sumCellMap_inr_image, sumCellMap_inl_image, disjoint_left]
        rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
      · rw [sumCellMap_inr_image, sumCellMap_inr_image, disjoint_image_iff Sum.inr_injective]
        exact RelCWComplex.disjoint_openCell_of_ne fun h ↦ hne (by cases h; rfl))
    (fun n c z hz ↦ by
      rcases c with i | j
      · obtain ⟨J, hJ⟩ := Topology.CWComplex.mapsTo (C := (univ : Set X)) n i
        have hmem := hJ hz
        simp only [mem_iUnion, exists_prop] at hmem
        obtain ⟨m, hm, i', _, hmem⟩ := hmem
        refine mem_iUnion₂.2 ⟨m, hm, mem_iUnion.2 ⟨.inl i', ?_⟩⟩
        rw [sumCellMap_inl_image]
        have hcoe := IsClosedEmbedding.inl.coe_map_relCWComplex
          (C := (univ : Set X)) (D := ∅) (Y := X ⊕ Y) image_univ (image_empty _) n
          ((IsClosedEmbedding.inl.relCWComplexCellEquiv
            (C := (univ : Set X)) (D := ∅) image_univ (image_empty _) n).symm i)
        rw [Equiv.apply_symm_apply] at hcoe
        change (⇑(sumCellMap (X := X) (Y := Y) n (.inl i))) z ∈ _
        rw [show (⇑(sumCellMap (X := X) (Y := Y) n (.inl i))) = Sum.inl ∘ map n i from hcoe]
        exact mem_image_of_mem Sum.inl hmem
      · obtain ⟨J, hJ⟩ := Topology.CWComplex.mapsTo (C := (univ : Set Y)) n j
        have hmem := hJ hz
        simp only [mem_iUnion, exists_prop] at hmem
        obtain ⟨m, hm, j', _, hmem⟩ := hmem
        refine mem_iUnion₂.2 ⟨m, hm, mem_iUnion.2 ⟨.inr j', ?_⟩⟩
        rw [sumCellMap_inr_image]
        have hcoe := IsClosedEmbedding.inr.coe_map_relCWComplex
          (C := (univ : Set Y)) (D := ∅) (Y := X ⊕ Y) image_univ (image_empty _) n
          ((IsClosedEmbedding.inr.relCWComplexCellEquiv
            (C := (univ : Set Y)) (D := ∅) image_univ (image_empty _) n).symm j)
        rw [Equiv.apply_symm_apply] at hcoe
        change (⇑(sumCellMap (X := X) (Y := Y) n (.inr j))) z ∈ _
        rw [show (⇑(sumCellMap (X := X) (Y := Y) n (.inr j))) = Sum.inr ∘ map n j from hcoe]
        exact mem_image_of_mem Sum.inr hmem)
    (by
      refine eq_univ_of_forall fun p ↦ ?_
      rcases p with x | y
      · have hx := (Topology.CWComplex.union (C := (univ : Set X))).symm ▸ mem_univ x
        obtain ⟨n, i, hxi⟩ := mem_iUnion₂.1 hx
        refine mem_iUnion₂.2 ⟨n, .inl i, ?_⟩
        rw [sumCellMap_inl_image]
        exact ⟨x, hxi, rfl⟩
      · have hy := (Topology.CWComplex.union (C := (univ : Set Y))).symm ▸ mem_univ y
        obtain ⟨n, j, hyj⟩ := mem_iUnion₂.1 hy
        refine mem_iUnion₂.2 ⟨n, .inr j, ?_⟩
        rw [sumCellMap_inr_image]
        exact ⟨y, hyj, rfl⟩)

private theorem sumCWComplex_finite {X Y : Type u} [TopologicalSpace X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] :
    let _ := sumCWComplex (X := X) (Y := Y)
    RelCWComplex.Finite (univ : Set (X ⊕ Y)) :=
  CWComplex.finite_mkFinite (univ : Set (X ⊕ Y))
    (fun n ↦ cell (univ : Set X) n ⊕ cell (univ : Set Y) n) sumCellMap _ _ _ _ _ _ _ _

private def sumLeftSubcomplex {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] :
    let _ := sumCWComplex (X := X) (Y := Y)
    Subcomplex (univ : Set (X ⊕ Y)) :=
  let _ := sumCWComplex (X := X) (Y := Y)
  let cellSet (n : ℕ) : Set (cell (univ : Set X) n ⊕ cell (univ : Set Y) n) :=
    range Sum.inl
  have hclosed_sub (n : ℕ) (c : cellSet n) :
      closedCell (C := (univ : Set (X ⊕ Y))) n c.1 ⊆ range (Sum.inl : X → X ⊕ Y) := by
    obtain ⟨i, hi⟩ := c.2
    rw [← hi]
    change sumCellMap (X := X) (Y := Y) n (.inl i) '' closedBall 0 1 ⊆ _
    rw [sumCellMap_inl_image]
    exact image_subset_range Sum.inl _
  CWComplex.Subcomplex.mk' (univ : Set (X ⊕ Y)) (range Sum.inl) cellSet hclosed_sub (by
    refine subset_antisymm (iUnion₂_subset fun n c ↦ (openCell_subset_closedCell n c.1).trans
      (hclosed_sub n c)) ?_
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ ⋃ (n : ℕ) (i : cell (univ : Set X) n), openCell (C := (univ : Set X)) n i := by
      rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ x
    obtain ⟨n, i, hxi⟩ := mem_iUnion₂.1 hx
    refine mem_iUnion₂.2 ⟨n, ⟨.inl i, mem_range_self i⟩, ?_⟩
    change Sum.inl x ∈ sumCellMap (X := X) (Y := Y) n (.inl i) '' ball 0 1
    rw [sumCellMap_inl_image]
    exact ⟨x, hxi, rfl⟩)

private def sumRightSubcomplex {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] :
    let _ := sumCWComplex (X := X) (Y := Y)
    Subcomplex (univ : Set (X ⊕ Y)) :=
  let _ := sumCWComplex (X := X) (Y := Y)
  let cellSet (n : ℕ) : Set (cell (univ : Set X) n ⊕ cell (univ : Set Y) n) :=
    range Sum.inr
  have hclosed_sub (n : ℕ) (c : cellSet n) :
      closedCell (C := (univ : Set (X ⊕ Y))) n c.1 ⊆ range (Sum.inr : Y → X ⊕ Y) := by
    obtain ⟨j, hj⟩ := c.2
    rw [← hj]
    change sumCellMap (X := X) (Y := Y) n (.inr j) '' closedBall 0 1 ⊆ _
    rw [sumCellMap_inr_image]
    exact image_subset_range Sum.inr _
  CWComplex.Subcomplex.mk' (univ : Set (X ⊕ Y)) (range Sum.inr) cellSet hclosed_sub (by
    refine subset_antisymm (iUnion₂_subset fun n c ↦ (openCell_subset_closedCell n c.1).trans
      (hclosed_sub n c)) ?_
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ ⋃ (n : ℕ) (j : cell (univ : Set Y) n), openCell (C := (univ : Set Y)) n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ y
    obtain ⟨n, j, hyj⟩ := mem_iUnion₂.1 hy
    refine mem_iUnion₂.2 ⟨n, ⟨.inr j, mem_range_self j⟩, ?_⟩
    change Sum.inr y ∈ sumCellMap (X := X) (Y := Y) n (.inr j) '' ball 0 1
    rw [sumCellMap_inr_image]
    exact ⟨y, hyj, rfl⟩)

private lemma coe_sumLeftSubcomplex {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] :
    let _ := sumCWComplex (X := X) (Y := Y)
    ((sumLeftSubcomplex (X := X) (Y := Y) : Subcomplex (univ : Set (X ⊕ Y))) : Set (X ⊕ Y)) =
      range Sum.inl := rfl

private lemma coe_sumRightSubcomplex {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] :
    let _ := sumCWComplex (X := X) (Y := Y)
    ((sumRightSubcomplex (X := X) (Y := Y) : Subcomplex (univ : Set (X ⊕ Y))) : Set (X ⊕ Y)) =
      range Sum.inr := rfl

private def homeomorphSumLeftSubcomplex {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] :
    let _ := sumCWComplex (X := X) (Y := Y)
    X ≃ₜ ↥(sumLeftSubcomplex (X := X) (Y := Y)) :=
  IsClosedEmbedding.inl.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr coe_sumLeftSubcomplex.symm)

private def homeomorphSumRightSubcomplex {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] :
    let _ := sumCWComplex (X := X) (Y := Y)
    Y ≃ₜ ↥(sumRightSubcomplex (X := X) (Y := Y)) :=
  IsClosedEmbedding.inr.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr coe_sumRightSubcomplex.symm)

@[instance_reducible]
private def circleCWComplex : CWComplex (univ : Set Circle) :=
  homeomorphFiniteCWComplex (TauCeti.WedgeSum.uniqueHomeomorph (fun _ : PUnit ↦ (1 : Circle)))

private theorem circleCWComplex_finite :
    let _ := circleCWComplex
    RelCWComplex.Finite (univ : Set Circle) :=
  homeomorphFiniteCWComplex_finite
    (TauCeti.WedgeSum.uniqueHomeomorph (fun _ : PUnit ↦ (1 : Circle)))

private lemma nontrivial_fundamentalGroup_circleSum (p : Circle ⊕ Circle) :
    Nontrivial (FundamentalGroup (Circle ⊕ Circle) p) := by
  rcases p with z | z
  · have : Nontrivial (FundamentalGroup Circle z) := Circle.nontrivial_fundamentalGroup z
    let i : C(Circle, Circle ⊕ Circle) := ⟨Sum.inl, continuous_inl⟩
    let r : C(Circle ⊕ Circle, Circle) :=
      ⟨Sum.elim id (fun _ ↦ z), continuous_id.sumElim continuous_const⟩
    have hri : r.comp i = ContinuousMap.id Circle := by ext x; rfl
    have hinj : Function.Injective (FundamentalGroup.mapOfEq i (rfl : i z = Sum.inl z)) := by
      intro a b hab
      have h1 := congrArg (FundamentalGroup.mapOfEq r (rfl : r (Sum.inl z) = z)) hab
      have ha := FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id r i (rfl : i z = Sum.inl z)
        (rfl : r (Sum.inl z) = z) hri a
      have hb := FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id r i (rfl : i z = Sum.inl z)
        (rfl : r (Sum.inl z) = z) hri b
      exact ha.symm.trans (h1.trans hb)
    exact hinj.nontrivial
  · have : Nontrivial (FundamentalGroup Circle z) := Circle.nontrivial_fundamentalGroup z
    let i : C(Circle, Circle ⊕ Circle) := ⟨Sum.inr, continuous_inr⟩
    let r : C(Circle ⊕ Circle, Circle) :=
      ⟨Sum.elim (fun _ ↦ z) id, continuous_const.sumElim continuous_id⟩
    have hri : r.comp i = ContinuousMap.id Circle := by ext x; rfl
    have hinj : Function.Injective (FundamentalGroup.mapOfEq i (rfl : i z = Sum.inr z)) := by
      intro a b hab
      have h1 := congrArg (FundamentalGroup.mapOfEq r (rfl : r (Sum.inr z) = z)) hab
      have ha := FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id r i (rfl : i z = Sum.inr z)
        (rfl : r (Sum.inr z) = z) hri a
      have hb := FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id r i (rfl : i z = Sum.inr z)
        (rfl : r (Sum.inr z) = z) hri b
      exact ha.symm.trans (h1.trans hb)
    exact hinj.nontrivial

private lemma subsingleton_fundamentalGroup_wedge_south
    {X₁ X₂ A : Type u} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace A]
    [IsEmpty A] (u₀ : X₁) (v₀ : X₂) :
    let pt := Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := A) u₀ v₀
    let w₀ : TauCeti.WedgeSum pt :=
      TauCeti.WedgeSum.incl pt 2
        (TauCeti.UnreducedSuspension.south : TauCeti.UnreducedSuspension A)
    Subsingleton (FundamentalGroup (TauCeti.WedgeSum pt) w₀) := by
  intro pt w₀
  have hpre_ne (i : Fin 3) (hi : i ≠ 2) :
      TauCeti.WedgeSum.incl pt i ⁻¹' ({w₀} : Set (TauCeti.WedgeSum pt)) = ∅ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    intro h
    rcases TauCeti.WedgeSum.incl_eq_incl_iff.1 h with ⟨_, hs⟩ | hsig
    · exact TauCeti.UnreducedSuspension.south_ne_north hs
    · exact hi (congrArg Sigma.fst hsig)
  have hpre_two :
      TauCeti.WedgeSum.incl pt 2 ⁻¹' ({w₀} : Set (TauCeti.WedgeSum pt)) =
        {TauCeti.UnreducedSuspension.south} := by
    ext x
    exact TauCeti.WedgeSum.incl_inj
  have hclop : IsClopen ({w₀} : Set (TauCeti.WedgeSum pt)) := by
    have hopen : IsOpen ({w₀} : Set (TauCeti.WedgeSum pt)) := by
      rw [TauCeti.WedgeSum.isOpen_iff]
      intro i
      by_cases hi : i = 2
      · subst hi; rw [hpre_two]
        exact @isOpen_discrete _ _ TauCeti.UnreducedSuspension.instDiscreteTopology _
      · rw [hpre_ne i hi]; exact isOpen_empty
    have hclosed : IsClosed ({w₀} : Set (TauCeti.WedgeSum pt)) := by
      rw [TauCeti.WedgeSum.isClosed_iff]
      intro i
      by_cases hi : i = 2
      · subst hi; rw [hpre_two]
        exact @isClosed_discrete _ _ TauCeti.UnreducedSuspension.instDiscreteTopology _
      · rw [hpre_ne i hi]; exact isClosed_empty
    exact ⟨hclosed, hopen⟩
  rw [TauCeti.subsingleton_fundamentalGroup_iff]
  intro γ
  have hpre : γ ⁻¹' ({w₀} : Set (TauCeti.WedgeSum pt)) = univ :=
    (isClopen_iff.1 (hclop.preimage γ.continuous)).resolve_left <|
      nonempty_iff_ne_empty.1 ⟨0, by simp [γ.source]⟩
  have hconst : γ = Path.refl w₀ := by
    ext t
    exact mem_singleton_iff.1
      (show t ∈ γ ⁻¹' ({w₀} : Set (TauCeti.WedgeSum pt)) from hpre.symm ▸ mem_univ t)
  rw [hconst]

private lemma connectedSpace_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [ConnectedSpace A] (e : A ≃ₜ B) : ConnectedSpace B :=
  connectedSpace_iff_univ.2 <| by
    simpa [e.surjective.range_eq] using isConnected_univ.image e e.continuous.continuousOn

/-- Genuine-carrier counterexample to the unguarded statement of Lemma 2.2 Part 2 when
`X₁ ⊓ X₂ = ⊥`: on `Circle ⊕ Circle` (a finite Hausdorff CW complex), the two disjoint circle
summands `X₁` and `X₂` satisfy `X₁ ⊔ X₂ = ⊤`, `ConnectedSpace X₁`, `ConnectedSpace X₂`, and
null-homotopic (empty-domain) inclusions from `X₁ ⊓ X₂ = ⊥`, with `0`-cells `u₀ ∈ X₁`,
`v₀ ∈ X₂`, yet `X₁ ⊔ X₂` and `Circle ⊕ Circle` admit no homotopy equivalence to the three-fold
wedge sum `(X₁, u₀) ∨ (X₂, v₀) ∨ (Σ(X₁ ⊓ X₂), north)`. -/
theorem lemma_2_2_part2_counterexample :
    ∃ (hCW : CWComplex (univ : Set (Circle ⊕ Circle))),
      let _ := hCW
      RelCWComplex.Finite (univ : Set (Circle ⊕ Circle)) ∧
      ∃ X₁ X₂ : Subcomplex (univ : Set (Circle ⊕ Circle)),
        X₁ ⊔ X₂ = ⊤ ∧ X₁ ⊓ X₂ = ⊥ ∧ ConnectedSpace X₁ ∧ ConnectedSpace X₂ ∧
        (ContinuousMap.inclusion
          (SetLike.coe_subset_coe.2 (inf_le_left : X₁ ⊓ X₂ ≤ X₁))).Nullhomotopic ∧
        (ContinuousMap.inclusion
          (SetLike.coe_subset_coe.2 (inf_le_right : X₁ ⊓ X₂ ≤ X₂))).Nullhomotopic ∧
        ∃ (u₀ : X₁) (v₀ : X₂),
          (u₀ : Circle ⊕ Circle) ∈ skeletonLT (X₁ : Set (Circle ⊕ Circle)) 1 ∧
          (v₀ : Circle ⊕ Circle) ∈ skeletonLT (X₂ : Set (Circle ⊕ Circle)) 1 ∧
          IsEmpty (↥(X₁ ⊔ X₂) ≃ₕ TauCeti.WedgeSum
            (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(X₁ ⊓ X₂)) u₀ v₀)) ∧
          IsEmpty ((Circle ⊕ Circle) ≃ₕ TauCeti.WedgeSum
            (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(X₁ ⊓ X₂)) u₀ v₀)) := by
  let _ := circleCWComplex
  have _ := circleCWComplex_finite
  let hCW : CWComplex (univ : Set (Circle ⊕ Circle)) := sumCWComplex (X := Circle) (Y := Circle)
  let _ := hCW
  have hfin : RelCWComplex.Finite (univ : Set (Circle ⊕ Circle)) :=
    sumCWComplex_finite (X := Circle) (Y := Circle)
  let X₁ : Subcomplex (univ : Set (Circle ⊕ Circle)) := sumLeftSubcomplex
  let X₂ : Subcomplex (univ : Set (Circle ⊕ Circle)) := sumRightSubcomplex
  have hsup : X₁ ⊔ X₂ = ⊤ := by
    rw [Subcomplex.eq_iff, Subcomplex.coe_sup, Subcomplex.coe_top,
      coe_sumLeftSubcomplex, coe_sumRightSubcomplex]
    ext p; rcases p with z | z <;> simp
  have hinf : X₁ ⊓ X₂ = ⊥ := by
    rw [Subcomplex.eq_iff, Subcomplex.coe_inf, Subcomplex.coe_bot,
      coe_sumLeftSubcomplex, coe_sumRightSubcomplex]
    ext p; rcases p with z | z <;> simp
  have hEmp : IsEmpty ↥(X₁ ⊓ X₂) := ⟨fun p ↦ by
    have hp : (p : Circle ⊕ Circle) ∈
        ((⊥ : Subcomplex (univ : Set (Circle ⊕ Circle))) : Set (Circle ⊕ Circle)) := by
      rw [← hinf]; exact p.2
    simp [Subcomplex.coe_bot] at hp⟩
  have hc₁ : ConnectedSpace X₁ := connectedSpace_of_homeomorph homeomorphSumLeftSubcomplex
  have hc₂ : ConnectedSpace X₂ := connectedSpace_of_homeomorph homeomorphSumRightSubcomplex
  obtain ⟨u₀p, hu₀_skel⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    (C := (X₁ : Set (Circle ⊕ Circle)))
    ⟨Sum.inl 1, coe_sumLeftSubcomplex (X := Circle) (Y := Circle) ▸ mem_range_self (1 : Circle)⟩
  obtain ⟨v₀p, hv₀_skel⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    (C := (X₂ : Set (Circle ⊕ Circle)))
    ⟨Sum.inr 1, coe_sumRightSubcomplex (X := Circle) (Y := Circle) ▸ mem_range_self (1 : Circle)⟩
  let u₀ : X₁ := ⟨u₀p, (skeletonLT (X₁ : Set (Circle ⊕ Circle)) 1).subset_complex hu₀_skel⟩
  let v₀ : X₂ := ⟨v₀p, (skeletonLT (X₂ : Set (Circle ⊕ Circle)) 1).subset_complex hv₀_skel⟩
  have hnull₁ : (ContinuousMap.inclusion
      (SetLike.coe_subset_coe.2 (inf_le_left : X₁ ⊓ X₂ ≤ X₁))).Nullhomotopic :=
    ⟨u₀, ⟨{ toFun := fun p ↦ isEmptyElim p.2
            continuous_toFun := continuous_of_discreteTopology
            map_zero_left := fun a ↦ isEmptyElim a
            map_one_left := fun a ↦ isEmptyElim a }⟩⟩
  have hnull₂ : (ContinuousMap.inclusion
      (SetLike.coe_subset_coe.2 (inf_le_right : X₁ ⊓ X₂ ≤ X₂))).Nullhomotopic :=
    ⟨v₀, ⟨{ toFun := fun p ↦ isEmptyElim p.2
            continuous_toFun := continuous_of_discreteTopology
            map_zero_left := fun a ↦ isEmptyElim a
            map_one_left := fun a ↦ isEmptyElim a }⟩⟩
  let pt := Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(X₁ ⊓ X₂)) u₀ v₀
  have hnoSum : IsEmpty ((Circle ⊕ Circle) ≃ₕ TauCeti.WedgeSum pt) := ⟨fun e ↦ by
    let w₀ : TauCeti.WedgeSum pt := TauCeti.WedgeSum.incl pt 2 TauCeti.UnreducedSuspension.south
    have hsub : Subsingleton (FundamentalGroup (TauCeti.WedgeSum pt) w₀) :=
      subsingleton_fundamentalGroup_wedge_south u₀ v₀
    have hsub' : Subsingleton (FundamentalGroup (Circle ⊕ Circle) (e.symm w₀)) :=
      (e.symm.fundamentalGroupMulEquiv w₀).symm.toEquiv.subsingleton
    exact not_subsingleton_iff_nontrivial.2
      (nontrivial_fundamentalGroup_circleSum (e.symm w₀)) hsub'⟩
  have hnoSup : IsEmpty (↥(X₁ ⊔ X₂) ≃ₕ TauCeti.WedgeSum pt) := ⟨fun e ↦ by
    let eTop : (Circle ⊕ Circle) ≃ₜ ↥(X₁ ⊔ X₂) :=
      (Homeomorph.Set.univ (Circle ⊕ Circle)).symm.trans
        (Homeomorph.setCongr ((congrArg SetLike.coe hsup).trans Subcomplex.coe_top).symm)
    exact hnoSum.false (eTop.toHomotopyEquiv.trans e)⟩
  exact ⟨hCW, hfin, X₁, X₂, hsup, hinf, hc₁, hc₂, hnull₁, hnull₂,
    u₀, v₀, hu₀_skel, hv₀_skel, hnoSup, hnoSum⟩

end Lemma22

/-! ### 4. Proposition 2.3: Join and Suspension of a Disjoint Union -/

section Proposition23

private lemma pathConnectedSpace_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [PathConnectedSpace A] (e : A ≃ₜ B) : PathConnectedSpace B :=
  pathConnectedSpace_iff_univ.2 <| by
    simpa [e.surjective.range_eq] using
      (pathConnectedSpace_iff_univ.1 inferInstance).image' e.continuous.continuousOn

private lemma prop_2_3_nullhomotopic_aux {X Y Z : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] [TopologicalSpace Z] [T2Space Z]
    [hZ : CWComplex (univ : Set Z)] [hFinZ : RelCWComplex.Finite (univ : Set Z)] :
    let _ := sumCWComplex (X := X) (Y := Y)
    have _ := sumCWComplex_finite (X := X) (Y := Y)
    let _ := TopJoin.cwComplexUniv (X := X ⊕ Y) (Y := Z)
    let E₁ : Subcomplex (univ : Set (X ⊕ Y)) := sumLeftSubcomplex
    let E₂ : Subcomplex (univ : Set (X ⊕ Y)) := sumRightSubcomplex
    let J₁ := TopJoin.subjoinSubcomplex E₁ (⊤ : Subcomplex (univ : Set Z))
    let J₂ := TopJoin.subjoinSubcomplex E₂ (⊤ : Subcomplex (univ : Set Z))
    ∀ (x₀ : X) (y₀ : Y),
      let eJ₁ : TopJoin X Z ≃ₜ ↥J₁ :=
        (TopJoin.congrHomeomorph homeomorphSumLeftSubcomplex
          (Homeomorph.Set.univ Z).symm).trans (TopJoin.subjoinSubcomplexHomeomorph E₁ ⊤)
      let eJ₂ : TopJoin Y Z ≃ₜ ↥J₂ :=
        (TopJoin.congrHomeomorph homeomorphSumRightSubcomplex
          (Homeomorph.Set.univ Z).symm).trans (TopJoin.subjoinSubcomplexHomeomorph E₂ ⊤)
      Nonempty (↥(J₁ ⊓ J₂) ≃ₜ Z) ∧
        (ContinuousMap.inclusion
          (SetLike.coe_subset_coe.2 (inf_le_left : J₁ ⊓ J₂ ≤ J₁))).Homotopic
          (ContinuousMap.const ↥(J₁ ⊓ J₂) (eJ₁ (TopJoin.inl x₀))) ∧
        (ContinuousMap.inclusion
          (SetLike.coe_subset_coe.2 (inf_le_right : J₁ ⊓ J₂ ≤ J₂))).Homotopic
          (ContinuousMap.const ↥(J₁ ⊓ J₂) (eJ₂ (TopJoin.inl y₀))) := by
  intro _ _ _ E₁ E₂ J₁ J₂ x₀ y₀ eJ₁ eJ₂
  have hEinf : E₁ ⊓ E₂ = ⊥ := by
    rw [Subcomplex.eq_iff, Subcomplex.coe_inf, Subcomplex.coe_bot,
      coe_sumLeftSubcomplex, coe_sumRightSubcomplex]
    ext p; rcases p with z | z <;> simp
  have hEmpty : IsEmpty ↥(E₁ ⊓ E₂) := ⟨fun p ↦ by
    have hp : (p : X ⊕ Y) ∈ ((⊥ : Subcomplex (univ : Set (X ⊕ Y))) : Set (X ⊕ Y)) := by
      rw [← hEinf]; exact p.2
    simp [Subcomplex.coe_bot] at hp⟩
  let eZ : ↥(⊤ ⊓ ⊤ : Subcomplex (univ : Set Z)) ≃ₜ Z :=
    (Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ Z)
  let eJinf : ↥(J₁ ⊓ J₂) ≃ₜ ↥(TopJoin.subjoinSubcomplex (E₁ ⊓ E₂) (⊤ ⊓ ⊤)) :=
    Homeomorph.setCongr (congrArg SetLike.coe (TopJoin.subjoinSubcomplex_inf E₁ E₂ ⊤ ⊤).symm)
  let eInter : ↥(J₁ ⊓ J₂) ≃ₜ Z :=
    eJinf.trans ((TopJoin.subjoinSubcomplexHomeomorph (E₁ ⊓ E₂) (⊤ ⊓ ⊤)).symm.trans
      (TopJoin.homeomorphEmptyLeft.trans eZ))
  have hInter_symm_coe (z : Z) :
      ((eInter.symm z : ↥(J₁ ⊓ J₂)) : TopJoin (X ⊕ Y) Z) = TopJoin.inr z := by
    change (TopJoin.subjoinSubcomplexHomeomorph (E₁ ⊓ E₂) (⊤ ⊓ ⊤)
      (TopJoin.homeomorphEmptyLeft.symm (eZ.symm z)) : TopJoin (X ⊕ Y) Z) = TopJoin.inr z
    rw [TopJoin.homeomorphEmptyLeft_symm_apply, TopJoin.coe_subjoinSubcomplexHomeomorph_apply,
      TopJoin.map_inr]
    rfl
  have hInter_coe (w : ↥(J₁ ⊓ J₂)) :
      (w : TopJoin (X ⊕ Y) Z) = TopJoin.inr (eInter w) := by
    simpa [eInter.symm_apply_apply w] using hInter_symm_coe (eInter w)
  have heJ₁_inr (z : Z) : ((eJ₁ (TopJoin.inr z) : ↥J₁) : TopJoin (X ⊕ Y) Z) = TopJoin.inr z := by
    change (TopJoin.subjoinSubcomplexHomeomorph E₁ ⊤
      (TopJoin.congrHomeomorph homeomorphSumLeftSubcomplex (Homeomorph.Set.univ Z).symm
        (TopJoin.inr z)) : TopJoin (X ⊕ Y) Z) = TopJoin.inr z
    rw [TopJoin.congrHomeomorph_inr, TopJoin.coe_subjoinSubcomplexHomeomorph_apply,
      TopJoin.map_inr]
    rfl
  have heJ₂_inr (z : Z) : ((eJ₂ (TopJoin.inr z) : ↥J₂) : TopJoin (X ⊕ Y) Z) = TopJoin.inr z := by
    change (TopJoin.subjoinSubcomplexHomeomorph E₂ ⊤
      (TopJoin.congrHomeomorph homeomorphSumRightSubcomplex (Homeomorph.Set.univ Z).symm
        (TopJoin.inr z)) : TopJoin (X ⊕ Y) Z) = TopJoin.inr z
    rw [TopJoin.congrHomeomorph_inr, TopJoin.coe_subjoinSubcomplexHomeomorph_apply,
      TopJoin.map_inr]
    rfl
  refine ⟨⟨eInter⟩, ⟨{
    toFun := fun p ↦ eJ₁ (TopJoin.seg (σ p.1) x₀ (eInter p.2))
    continuous_toFun := eJ₁.continuous.comp <| TopJoin.continuous_seg.comp <|
      (continuous_symm.comp continuous_fst).prodMk <|
        continuous_const.prodMk (eInter.continuous.comp continuous_snd)
    map_zero_left := fun w ↦ by
      apply Subtype.ext
      change ((eJ₁ (TopJoin.seg (σ 0) x₀ (eInter w)) : ↥J₁) : TopJoin (X ⊕ Y) Z) =
        (w : TopJoin (X ⊕ Y) Z)
      rw [symm_zero, TopJoin.seg_one, heJ₁_inr, hInter_coe]
    map_one_left := fun w ↦ by
      simp [symm_one, TopJoin.seg_zero] }⟩, ⟨{
    toFun := fun p ↦ eJ₂ (TopJoin.seg (σ p.1) y₀ (eInter p.2))
    continuous_toFun := eJ₂.continuous.comp <| TopJoin.continuous_seg.comp <|
      (continuous_symm.comp continuous_fst).prodMk <|
        continuous_const.prodMk (eInter.continuous.comp continuous_snd)
    map_zero_left := fun w ↦ by
      apply Subtype.ext
      change ((eJ₂ (TopJoin.seg (σ 0) y₀ (eInter w)) : ↥J₂) : TopJoin (X ⊕ Y) Z) =
        (w : TopJoin (X ⊕ Y) Z)
      rw [symm_zero, TopJoin.seg_one, heJ₂_inr, hInter_coe]
    map_one_left := fun w ↦ by
      simp [symm_one, TopJoin.seg_zero] }⟩⟩

/-- Explicit-`0`-cell form of Proposition 2.3: for nonempty finite
Hausdorff CW complexes `X, Y, Z` with `0`-cells `x₀ ∈ X`, `y₀ ∈ Y`,
`(X ⊕ Y) * Z ≃ₕ (X * Z) ∨ (Y * Z) ∨ ΣZ`. -/
theorem prop_2_3_disjoint_join_at {X Y Z : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)]
    [TopologicalSpace Z] [T2Space Z] [hZ : CWComplex (univ : Set Z)]
    [hFinZ : RelCWComplex.Finite (univ : Set Z)] [Nonempty Z]
    {x₀ : X} {y₀ : Y} (hx₀ : x₀ ∈ skeletonLT (univ : Set X) 1)
    (hy₀ : y₀ ∈ skeletonLT (univ : Set Y) 1) :
    Nonempty (TopJoin (X ⊕ Y) Z ≃ₕ
      TauCeti.WedgeSum (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := Z)
        (TopJoin.inl x₀ : TopJoin X Z) (TopJoin.inl y₀ : TopJoin Y Z))) := by
  let _ := sumCWComplex (X := X) (Y := Y)
  have _ := sumCWComplex_finite (X := X) (Y := Y)
  let _ := TopJoin.cwComplexUniv (X := X ⊕ Y) (Y := Z)
  let E₁ : Subcomplex (univ : Set (X ⊕ Y)) := sumLeftSubcomplex
  let E₂ : Subcomplex (univ : Set (X ⊕ Y)) := sumRightSubcomplex
  let J₁ := TopJoin.subjoinSubcomplex E₁ (⊤ : Subcomplex (univ : Set Z))
  let J₂ := TopJoin.subjoinSubcomplex E₂ (⊤ : Subcomplex (univ : Set Z))
  have hE_sup : E₁ ⊔ E₂ = ⊤ := by
    rw [Subcomplex.eq_iff, Subcomplex.coe_sup, Subcomplex.coe_top,
      coe_sumLeftSubcomplex, coe_sumRightSubcomplex]
    ext p; rcases p with x | y <;> simp
  have hJ_sup : J₁ ⊔ J₂ = ⊤ := by
    rw [← TopJoin.subjoinSubcomplex_sup_left, hE_sup, TopJoin.subjoinSubcomplex_top_top]
  let eJ₁ : TopJoin X Z ≃ₜ ↥J₁ :=
    (TopJoin.congrHomeomorph homeomorphSumLeftSubcomplex (Homeomorph.Set.univ Z).symm).trans
      (TopJoin.subjoinSubcomplexHomeomorph E₁ ⊤)
  let eJ₂ : TopJoin Y Z ≃ₜ ↥J₂ :=
    (TopJoin.congrHomeomorph homeomorphSumRightSubcomplex (Homeomorph.Set.univ Z).symm).trans
      (TopJoin.subjoinSubcomplexHomeomorph E₂ ⊤)
  obtain ⟨⟨eInter⟩, hi₁, hi₂⟩ := prop_2_3_nullhomotopic_aux (X := X) (Y := Y) (Z := Z) x₀ y₀
  have : Nonempty ↥(J₁ ⊓ J₂) := ⟨eInter.symm (Classical.arbitrary Z)⟩
  let u₀ : ↥J₁ := eJ₁ (TopJoin.inl x₀)
  let v₀ : ↥J₂ := eJ₂ (TopJoin.inl y₀)
  have hu₀_hep : TauCeti.HasHomotopyExtensionProperty ({u₀} : Set ↥J₁) :=
    (TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton
      (hasHomotopyExtensionProperty_of_mem_skeletonLT_one hx₀)).of_homeomorph_singleton
        isClosed_singleton eJ₁
  have hv₀_hep : TauCeti.HasHomotopyExtensionProperty ({v₀} : Set ↥J₂) :=
    (TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton
      (hasHomotopyExtensionProperty_of_mem_skeletonLT_one hy₀)).of_homeomorph_singleton
        isClosed_singleton eJ₂
  let eTop : TopJoin (X ⊕ Y) Z ≃ₜ ↥(J₁ ⊔ J₂) :=
    (Homeomorph.Set.univ (TopJoin (X ⊕ Y) Z)).symm.trans
      (Homeomorph.setCongr ((congrArg SetLike.coe hJ_sup).trans Subcomplex.coe_top).symm)
  let eGlue := Topology.CWComplex.homotopyEquivWedgeSumOfNullhomotopic hu₀_hep hv₀_hep hi₁ hi₂
  let f : ∀ i : Fin 3,
      Topology.Homotopy.TwoPointGluing.wedgeFamily (↥J₁) (↥J₂) ↥(J₁ ⊓ J₂) i ≃ₜ
      Topology.Homotopy.TwoPointGluing.wedgeFamily (TopJoin X Z) (TopJoin Y Z) Z i
    | ⟨0, _⟩ => eJ₁.symm
    | ⟨1, _⟩ => eJ₂.symm
    | ⟨2, _⟩ => eInter.unreducedSuspensionCongr
  have hf : ∀ i, f i (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(J₁ ⊓ J₂)) u₀ v₀ i) =
      Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := Z)
        (TopJoin.inl x₀ : TopJoin X Z) (TopJoin.inl y₀ : TopJoin Y Z) i := by
    intro i
    fin_cases i
    · exact eJ₁.symm_apply_apply (TopJoin.inl x₀)
    · exact eJ₂.symm_apply_apply (TopJoin.inl y₀)
    · exact Homeomorph.unreducedSuspensionCongr_north eInter
  exact ⟨(eTop.toHomotopyEquiv.trans eGlue).trans
    (TauCeti.WedgeSum.congrHomeomorph f hf).toHomotopyEquiv⟩

/-- Proposition 2.3 (join form): for nonempty finite Hausdorff CW
complexes `X, Y, Z`, there exist `0`-cells `x₀ ∈ X`, `y₀ ∈ Y` such that
`(X ⊕ Y) * Z ≃ₕ (X * Z) ∨ (Y * Z) ∨ ΣZ`. -/
theorem prop_2_3_disjoint_join {X Y Z : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] [Nonempty Y]
    [TopologicalSpace Z] [T2Space Z] [hZ : CWComplex (univ : Set Z)]
    [hFinZ : RelCWComplex.Finite (univ : Set Z)] [Nonempty Z] :
    ∃ (x₀ : X) (y₀ : Y),
      x₀ ∈ skeletonLT (univ : Set X) 1 ∧ y₀ ∈ skeletonLT (univ : Set Y) 1 ∧
      Nonempty (TopJoin (X ⊕ Y) Z ≃ₕ
        TauCeti.WedgeSum (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := Z)
          (TopJoin.inl x₀ : TopJoin X Z) (TopJoin.inl y₀ : TopJoin Y Z))) := by
  obtain ⟨x₀, hx₀⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one (C := (univ : Set X))
    (mem_univ (Classical.arbitrary X) |> fun h ↦ ⟨_, h⟩)
  obtain ⟨y₀, hy₀⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one (C := (univ : Set Y))
    (mem_univ (Classical.arbitrary Y) |> fun h ↦ ⟨_, h⟩)
  exact ⟨x₀, y₀, hx₀, hy₀, prop_2_3_disjoint_join_at hx₀ hy₀⟩

private lemma discrete_finite_cw {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] :
    let _ : CWComplex (univ : Set A) := CWComplex.OfDiscreteClosed IsDiscrete.univ isClosed_univ
    RelCWComplex.Finite (univ : Set A) :=
  let _ : CWComplex (univ : Set A) := CWComplex.OfDiscreteClosed IsDiscrete.univ isClosed_univ
  { eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨1, fun m hm ↦ by
      cases m with
      | zero => omega
      | succ _ => exact inferInstanceAs (IsEmpty PEmpty)⟩
    finite_cell := fun n ↦ by
      cases n with
      | zero => exact inferInstanceAs (Finite ↥(univ : Set A))
      | succ _ => exact inferInstanceAs (Finite PEmpty) }

/-- Proposition 2.3 (universe-polymorphic suspension form):
`Σ(X ⊕ Y) ≃ₕ ΣX ∨ ΣY ∨ S¹` for nonempty finite Hausdorff CW complexes `X, Y : Type u`. -/
theorem prop_2_3_disjoint_suspension_ulift {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] [Nonempty Y] :
    Nonempty (TauCeti.UnreducedSuspension (X ⊕ Y) ≃ₕ
      TauCeti.WedgeSum (wedgeThreePt
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension X)
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension Y)
        (ULift.up.{u} (TauCeti.sphereNorthPole 1)))) := by
  let _ : DiscreteTopology (ULift.{u} Bool) := Homeomorph.ulift.symm.discreteTopology
  let _ : CWComplex (univ : Set (ULift.{u} Bool)) :=
    CWComplex.OfDiscreteClosed IsDiscrete.univ isClosed_univ
  have _ : RelCWComplex.Finite (univ : Set (ULift.{u} Bool)) := discrete_finite_cw
  obtain ⟨x₀, y₀, hx₀, hy₀, ⟨e⟩⟩ := prop_2_3_disjoint_join (X := X) (Y := Y) (Z := ULift.{u} Bool)
  let eS1 : TauCeti.UnreducedSuspension (ULift.{u} Bool) ≃ₜ
      ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ((Homeomorph.ulift.trans Metric.sphereZeroHomeomorphBool.symm).unreducedSuspensionCongr).trans
      ((TauCeti.sphereSuspensionHomeomorph 1).trans Homeomorph.ulift.symm)
  have heS1 : eS1 TauCeti.UnreducedSuspension.north =
      ULift.up.{u} (TauCeti.sphereNorthPole 1) := by
    simp [eS1]; rfl
  let _ : ∀ i : Fin 3, PathConnectedSpace
      (wedgeThreeFamily (TauCeti.UnreducedSuspension X) (TauCeti.UnreducedSuspension Y)
        (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) i)
    | ⟨0, _⟩ => TauCeti.UnreducedSuspension.instPathConnectedSpace
    | ⟨1, _⟩ => TauCeti.UnreducedSuspension.instPathConnectedSpace
    | ⟨2, _⟩ => pathConnectedSpace_of_homeomorph eS1
  let f : ∀ i : Fin 3,
      Topology.Homotopy.TwoPointGluing.wedgeFamily (TopJoin X (ULift.{u} Bool))
        (TopJoin Y (ULift.{u} Bool)) (ULift.{u} Bool) i ≃ₕ
      wedgeThreeFamily (TauCeti.UnreducedSuspension X) (TauCeti.UnreducedSuspension Y)
        (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) i
    | ⟨0, _⟩ => TopJoin.homeomorphUnreducedSuspension.toHomotopyEquiv
    | ⟨1, _⟩ => TopJoin.homeomorphUnreducedSuspension.toHomotopyEquiv
    | ⟨2, _⟩ => eS1.toHomotopyEquiv
  have hxcl : ∀ i : Fin 3, IsClosed
      (Set.singleton (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ULift.{u} Bool)
        (TopJoin.inl x₀ : TopJoin X (ULift.{u} Bool))
        (TopJoin.inl y₀ : TopJoin Y (ULift.{u} Bool)) i))
    | ⟨0, _⟩ => @isClosed_singleton _ _ (@T2Space.t1Space _ _ TopJoin.instT2Space) _
    | ⟨1, _⟩ => @isClosed_singleton _ _ (@T2Space.t1Space _ _ TopJoin.instT2Space) _
    | ⟨2, _⟩ => @isClosed_singleton _ _
        (@T2Space.t1Space _ _ TauCeti.UnreducedSuspension.instT2Space) _
  have hhep₁ : ∀ i : Fin 3, TauCeti.HasHomotopyExtensionProperty
      (Set.singleton (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ULift.{u} Bool)
        (TopJoin.inl x₀ : TopJoin X (ULift.{u} Bool))
        (TopJoin.inl y₀ : TopJoin Y (ULift.{u} Bool)) i))
    | ⟨0, _⟩ => TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton
        (hasHomotopyExtensionProperty_of_mem_skeletonLT_one hx₀)
    | ⟨1, _⟩ => TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton
        (hasHomotopyExtensionProperty_of_mem_skeletonLT_one hy₀)
    | ⟨2, _⟩ => TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _
  have hycl : ∀ i : Fin 3, IsClosed
      (Set.singleton (wedgeThreePt
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension X)
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension Y)
        (ULift.up.{u} (TauCeti.sphereNorthPole 1)) i))
    | ⟨0, _⟩ => @isClosed_singleton _ _
        (@T2Space.t1Space _ _ TauCeti.UnreducedSuspension.instT2Space) _
    | ⟨1, _⟩ => @isClosed_singleton _ _
        (@T2Space.t1Space _ _ TauCeti.UnreducedSuspension.instT2Space) _
    | ⟨2, _⟩ => isClosed_singleton
  have hhep₂ : ∀ i : Fin 3, TauCeti.HasHomotopyExtensionProperty
      (Set.singleton (wedgeThreePt
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension X)
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension Y)
        (ULift.up.{u} (TauCeti.sphereNorthPole 1)) i))
    | ⟨0, _⟩ => TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _
    | ⟨1, _⟩ => TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _
    | ⟨2, _⟩ => by
      dsimp only [wedgeThreePt]
      rw [← heS1]
      exact (TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north
        (ULift.{u} Bool)).of_homeomorph_singleton isClosed_singleton eS1
  obtain ⟨ew⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected hxcl hhep₁ hycl hhep₂ f
  exact ⟨(TopJoin.homeomorphUnreducedSuspension.symm.toHomotopyEquiv.trans e).trans ew⟩

/-- Proposition 2.3 (`Type` suspension form):
`Σ(X ⊕ Y) ≃ₕ ΣX ∨ ΣY ∨ S¹` for nonempty finite Hausdorff CW complexes `X, Y : Type`. -/
theorem prop_2_3_disjoint_suspension {X Y : Type} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] [Nonempty Y] :
    Nonempty (TauCeti.UnreducedSuspension (X ⊕ Y) ≃ₕ
      TauCeti.WedgeSum (wedgeThreePt
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension X)
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension Y)
        (TauCeti.sphereNorthPole 1))) := by
  obtain ⟨e⟩ := prop_2_3_disjoint_suspension_ulift (X := X) (Y := Y)
  let f : ∀ i : Fin 3,
      wedgeThreeFamily (TauCeti.UnreducedSuspension X) (TauCeti.UnreducedSuspension Y)
        (ULift.{0} (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) i ≃ₜ
      wedgeThreeFamily (TauCeti.UnreducedSuspension X) (TauCeti.UnreducedSuspension Y)
        (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) i
    | ⟨0, _⟩ => Homeomorph.refl _
    | ⟨1, _⟩ => Homeomorph.refl _
    | ⟨2, _⟩ => Homeomorph.ulift
  exact ⟨e.trans (TauCeti.WedgeSum.congrHomeomorph f
    (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)).toHomotopyEquiv⟩

end Proposition23

/-! ### 5. Proposition 2.4: Join and Suspension of a Wedge Sum -/

section Proposition24

private lemma homotopic_const_of_contractible {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [ContractibleSpace A] [PathConnectedSpace B] (f : C(A, B)) (b₀ : B) :
    f.Homotopic (ContinuousMap.const A b₀) := by
  obtain ⟨b₁, hfb₁⟩ := TauCeti.HasHomotopyExtensionProperty.nullhomotopic_of_contractible f
  obtain ⟨γ⟩ := PathConnectedSpace.joined b₁ b₀
  exact hfb₁.trans ⟨{
    toFun := fun p ↦ γ p.1
    continuous_toFun := γ.continuous.comp continuous_fst
    map_zero_left := fun _ ↦ γ.source
    map_one_left := fun _ ↦ γ.target }⟩

/-- Proposition 2.4 (join form): for nonempty finite Hausdorff CW complexes
`X, Y, Z` and `0`-cells `x₀ ∈ X`, `y₀ ∈ Y`, `(X ∨ Y) * Z ≃ₕ (X * Z) ∨ (Y * Z)`. -/
theorem prop_2_4_wedge_join {X Y Z : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] [Nonempty Y]
    [TopologicalSpace Z] [T2Space Z] [hZ : CWComplex (univ : Set Z)]
    [hFinZ : RelCWComplex.Finite (univ : Set Z)] [Nonempty Z]
    {x₀ : X} {y₀ : Y} (hx₀ : x₀ ∈ skeletonLT (univ : Set X) 1)
    (hy₀ : y₀ ∈ skeletonLT (univ : Set Y) 1) :
    Nonempty (TopJoin (TopWedge x₀ y₀) Z ≃ₕ
      TopWedge (TopJoin.inl x₀ : TopJoin X Z) (TopJoin.inl y₀ : TopJoin Y Z)) := by
  let _ := pairFamilyT2 X Y
  let _ := pairFamilyCW X Y
  let _ := pairFamilyFinite X Y
  let pt := TauCeti.WedgeSum.pairPt x₀ y₀
  let hpt : ∀ b, pt b ∈ skeletonLT (univ : Set (TauCeti.WedgeSum.pairFamily X Y b)) 1 :=
    fun b ↦ Bool.rec hx₀ hy₀ b
  let _ := TauCeti.WedgeSum.cwComplexUniv pt hpt
  have _ := TauCeti.WedgeSum.finite_cwComplexUniv pt hpt
  let _ := TopJoin.cwComplexUniv (X := TopWedge x₀ y₀) (Y := Z)
  let E₁ := TauCeti.WedgeSum.summandSubcomplex pt hpt false
  let E₂ := TauCeti.WedgeSum.summandSubcomplex pt hpt true
  let eE₁ : X ≃ₜ ↥E₁ :=
    (TauCeti.WedgeSum.isClosedEmbedding_incl pt false).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (TauCeti.WedgeSum.coe_summandSubcomplex pt hpt false).symm)
  let eE₂ : Y ≃ₜ ↥E₂ :=
    (TauCeti.WedgeSum.isClosedEmbedding_incl pt true).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (TauCeti.WedgeSum.coe_summandSubcomplex pt hpt true).symm)
  let J₁ := TopJoin.subjoinSubcomplex E₁ (⊤ : Subcomplex (univ : Set Z))
  let J₂ := TopJoin.subjoinSubcomplex E₂ (⊤ : Subcomplex (univ : Set Z))
  have hE_sup : E₁ ⊔ E₂ = ⊤ := TauCeti.WedgeSum.summandSubcomplex_sup_bool pt hpt
  have hJ_sup : J₁ ⊔ J₂ = ⊤ := by
    rw [← TopJoin.subjoinSubcomplex_sup_left, hE_sup, TopJoin.subjoinSubcomplex_top_top]
  let eJ₁ : TopJoin X Z ≃ₜ ↥J₁ :=
    (TopJoin.congrHomeomorph eE₁ (Homeomorph.Set.univ Z).symm).trans
      (TopJoin.subjoinSubcomplexHomeomorph E₁ ⊤)
  let eJ₂ : TopJoin Y Z ≃ₜ ↥J₂ :=
    (TopJoin.congrHomeomorph eE₂ (Homeomorph.Set.univ Z).symm).trans
      (TopJoin.subjoinSubcomplexHomeomorph E₂ ⊤)
  have hE_inf : ((E₁ ⊓ E₂ : Subcomplex (univ : Set (TopWedge x₀ y₀))) : Set (TopWedge x₀ y₀)) =
      {TauCeti.WedgeSum.base pt} :=
    TauCeti.WedgeSum.coe_inf_summandSubcomplex_bool pt hpt
  let _ : Nonempty ↥(E₁ ⊓ E₂) := ⟨⟨TauCeti.WedgeSum.base pt, by
    change TauCeti.WedgeSum.base pt ∈ ((E₁ ⊓ E₂ : Subcomplex _) : Set _)
    rw [hE_inf]; exact mem_singleton _⟩⟩
  let _ : Subsingleton ↥(E₁ ⊓ E₂) := ⟨fun a b ↦ Subtype.ext <| by
    have ha : (a : TopWedge x₀ y₀) ∈ ({TauCeti.WedgeSum.base pt} : Set _) := hE_inf ▸ a.2
    have hb : (b : TopWedge x₀ y₀) ∈ ({TauCeti.WedgeSum.base pt} : Set _) := hE_inf ▸ b.2
    rw [mem_singleton_iff.1 ha, mem_singleton_iff.1 hb]⟩
  let _ : DiscreteTopology ↥(E₁ ⊓ E₂) := Finite.instDiscreteTopology
  let ePt : ↥(E₁ ⊓ E₂) ≃ₜ PUnit.{u + 1} :=
    ⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ Classical.arbitrary _, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _⟩, continuous_const, continuous_of_discreteTopology⟩
  let eZ : ↥(⊤ ⊓ ⊤ : Subcomplex (univ : Set Z)) ≃ₜ Z :=
    (Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ Z)
  let eJinf : ↥(J₁ ⊓ J₂) ≃ₜ TopJoin PUnit.{u + 1} Z :=
    (Homeomorph.setCongr
      (congrArg SetLike.coe (TopJoin.subjoinSubcomplex_inf E₁ E₂ ⊤ ⊤).symm)).trans
      ((TopJoin.subjoinSubcomplexHomeomorph (E₁ ⊓ E₂) (⊤ ⊓ ⊤)).symm.trans
        (TopJoin.congrHomeomorph ePt eZ))
  have _ : ContractibleSpace (TopJoin PUnit.{u + 1} Z) :=
    TopJoin.contractibleSpace_punit_left Z
  have _ : ContractibleSpace ↥(J₁ ⊓ J₂) := eJinf.contractibleSpace
  have _ : Nonempty ↥(J₁ ⊓ J₂) := ⟨eJinf.symm (TopJoin.inl PUnit.unit)⟩
  have _ : PathConnectedSpace ↥J₁ := pathConnectedSpace_of_homeomorph eJ₁
  have _ : PathConnectedSpace ↥J₂ := pathConnectedSpace_of_homeomorph eJ₂
  let u₀ : ↥J₁ := eJ₁ (TopJoin.inl x₀)
  let v₀ : ↥J₂ := eJ₂ (TopJoin.inl y₀)
  have hu₀_hep : TauCeti.HasHomotopyExtensionProperty ({u₀} : Set ↥J₁) :=
    (TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton
      (hasHomotopyExtensionProperty_of_mem_skeletonLT_one hx₀)).of_homeomorph_singleton
        isClosed_singleton eJ₁
  have hv₀_hep : TauCeti.HasHomotopyExtensionProperty ({v₀} : Set ↥J₂) :=
    (TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton
      (hasHomotopyExtensionProperty_of_mem_skeletonLT_one hy₀)).of_homeomorph_singleton
        isClosed_singleton eJ₂
  have hi₁ := homotopic_const_of_contractible
    (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 (inf_le_left : J₁ ⊓ J₂ ≤ J₁))) u₀
  have hi₂ := homotopic_const_of_contractible
    (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 (inf_le_right : J₁ ⊓ J₂ ≤ J₂))) v₀
  let eTop : TopJoin (TopWedge x₀ y₀) Z ≃ₜ ↥(J₁ ⊔ J₂) :=
    (Homeomorph.Set.univ (TopJoin (TopWedge x₀ y₀) Z)).symm.trans
      (Homeomorph.setCongr ((congrArg SetLike.coe hJ_sup).trans Subcomplex.coe_top).symm)
  let eGlue := Topology.CWComplex.homotopyEquivWedgeSumOfNullhomotopic hu₀_hep hv₀_hep hi₁ hi₂
  let s : Set (Fin 3) := {0, 1}
  have _ : ContractibleSpace (TauCeti.UnreducedSuspension ↥(J₁ ⊓ J₂)) :=
    TauCeti.UnreducedSuspension.contractibleSpace_of_contractible
  obtain ⟨eDrop⟩ := TauCeti.WedgeSum.homotopyEquivSubfamily_of_contractible
    (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(J₁ ⊓ J₂)) u₀ v₀) s fun
      | ⟨0, _⟩, hi => False.elim (hi (Or.inl rfl))
      | ⟨1, _⟩, hi => False.elim (hi (Or.inr rfl))
      | ⟨2, _⟩, _ =>
        ⟨TauCeti.UnreducedSuspension.contractibleSpace_of_contractible,
          TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _⟩
  let eIdx : Bool ≃ s :=
    { toFun := fun b ↦ match b with | false => ⟨0, Or.inl rfl⟩ | true => ⟨1, Or.inr rfl⟩
      invFun := fun ⟨i, hi⟩ ↦ match i with
        | ⟨0, _⟩ => false
        | ⟨1, _⟩ => true
        | ⟨2, _⟩ => False.elim (by simp [s] at hi)
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by
        fin_cases i
        · rfl
        · rfl
        · simp [s] at hi }
  let eReidx := (TauCeti.WedgeSum.equivHomeomorph
    (fun i : s ↦ Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(J₁ ⊓ J₂)) u₀ v₀ i.1)
      eIdx).symm
  let g : ∀ b : Bool,
      Topology.Homotopy.TwoPointGluing.wedgeFamily (↥J₁) (↥J₂) ↥(J₁ ⊓ J₂) (eIdx b).1 ≃ₜ
      TauCeti.WedgeSum.pairFamily (TopJoin X Z) (TopJoin Y Z) b
    | false => eJ₁.symm
    | true => eJ₂.symm
  have hg : ∀ b : Bool,
      g b (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(J₁ ⊓ J₂)) u₀ v₀ (eIdx b).1) =
        TauCeti.WedgeSum.pairPt (TopJoin.inl x₀ : TopJoin X Z)
          (TopJoin.inl y₀ : TopJoin Y Z) b := by
    intro b
    cases b
    · exact eJ₁.symm_apply_apply (TopJoin.inl x₀)
    · exact eJ₂.symm_apply_apply (TopJoin.inl y₀)
  exact ⟨((eTop.toHomotopyEquiv.trans eGlue).trans eDrop).trans
    (eReidx.trans (TauCeti.WedgeSum.congrHomeomorph g hg)).toHomotopyEquiv⟩

/-- Proposition 2.4 (suspension form): for nonempty finite Hausdorff CW
complexes `X, Y` and `0`-cells `x₀ ∈ X`, `y₀ ∈ Y`, `Σ(X ∨ Y) ≃ₕ ΣX ∨ ΣY`. -/
theorem prop_2_4_wedge_suspension {X Y : Type u} [TopologicalSpace X] [T2Space X]
    [hX : CWComplex (univ : Set X)] [hFinX : RelCWComplex.Finite (univ : Set X)] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] [hY : CWComplex (univ : Set Y)]
    [hFinY : RelCWComplex.Finite (univ : Set Y)] [Nonempty Y]
    {x₀ : X} {y₀ : Y} (hx₀ : x₀ ∈ skeletonLT (univ : Set X) 1)
    (hy₀ : y₀ ∈ skeletonLT (univ : Set Y) 1) :
    Nonempty (TauCeti.UnreducedSuspension (TopWedge x₀ y₀) ≃ₕ
      TopWedge (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension X)
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension Y)) := by
  let _ : DiscreteTopology (ULift.{u} Bool) := Homeomorph.ulift.symm.discreteTopology
  let _ : CWComplex (univ : Set (ULift.{u} Bool)) :=
    CWComplex.OfDiscreteClosed IsDiscrete.univ isClosed_univ
  have _ : RelCWComplex.Finite (univ : Set (ULift.{u} Bool)) := discrete_finite_cw
  obtain ⟨e⟩ := prop_2_4_wedge_join (Z := ULift.{u} Bool) hx₀ hy₀
  let _ : ∀ b : Bool, PathConnectedSpace
      (TauCeti.WedgeSum.pairFamily (TauCeti.UnreducedSuspension X)
        (TauCeti.UnreducedSuspension Y) b) := fun b ↦ match b with
    | false => inferInstance
    | true => inferInstance
  let f : ∀ b : Bool,
      TauCeti.WedgeSum.pairFamily (TopJoin X (ULift.{u} Bool)) (TopJoin Y (ULift.{u} Bool)) b ≃ₕ
      TauCeti.WedgeSum.pairFamily (TauCeti.UnreducedSuspension X)
        (TauCeti.UnreducedSuspension Y) b
    | false => TopJoin.homeomorphUnreducedSuspension.toHomotopyEquiv
    | true => TopJoin.homeomorphUnreducedSuspension.toHomotopyEquiv
  have hhep₁ : ∀ b : Bool, TauCeti.HasHomotopyExtensionProperty
      (Set.singleton (TauCeti.WedgeSum.pairPt (TopJoin.inl x₀ : TopJoin X (ULift.{u} Bool))
        (TopJoin.inl y₀ : TopJoin Y (ULift.{u} Bool)) b)) := fun b ↦ match b with
    | false => TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton
        (hasHomotopyExtensionProperty_of_mem_skeletonLT_one hx₀)
    | true => TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton
        (hasHomotopyExtensionProperty_of_mem_skeletonLT_one hy₀)
  have hhep₂ : ∀ b : Bool, TauCeti.HasHomotopyExtensionProperty
      (Set.singleton (TauCeti.WedgeSum.pairPt
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension X)
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension Y) b)) :=
    fun b ↦ match b with
    | false => TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _
    | true => TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _
  obtain ⟨ew⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    (fun | false => isClosed_singleton | true => isClosed_singleton) hhep₁
    (fun | false => isClosed_singleton | true => isClosed_singleton) hhep₂ f
  exact ⟨(TopJoin.homeomorphUnreducedSuspension.symm.toHomotopyEquiv.trans e).trans ew⟩

end Proposition24

end Papers.arxiv_2303_11984

end
