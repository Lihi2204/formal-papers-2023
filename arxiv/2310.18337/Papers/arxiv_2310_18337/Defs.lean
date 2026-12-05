module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krassimira Vlachkova, "Testing tensor
   product B\'{e}zier surfaces for coincidence: A comprehensive solution", arXiv:2310.18337
   (v1), https://arxiv.org/abs/2310.18337. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BezierBlossom.Univariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Tensor Product Bézier Surface Coincidence

Formalizes the foundational definitions and geometric symmetries of Section 2 (`sec:1`) of
Krassimira Vlachkova, *Testing tensor product Bézier surfaces for coincidence: A comprehensive
solution* (`arXiv:2310.18337v1`):

- Tensor product Bézier (TPB) surfaces `evalTPB` built on `Bezier.bernsteinEval` and bridged
  to `Bezier.evalCurve` and `bernsteinPolynomial ℝ n i`.
- Surface locus `tpbLocus`, coincidence relations (`HaveCoincidence`, `AreCoincident`,
  `HaveCoincidentPart`, `AreDisjoint`, `AreDifferent` — Definition 1), affine and bilinear
  reparameterizations (`affineReparam`, `bilinearReparam`, `bilinearQuad`, `HasAffineReparam`,
  `HasDihedralAffineReparam`, `HasBilinearReparam`), and the eight dihedral enumerations of a
  rectangular control polygon (`gridFlip`, `gridTranspose`, `gridDihedral`, `GridEqUpToSymm`).
- Corner and boundary finite differences (`curveDelta`, `curveDelta1`, `tpbRho`, `tpbRho10`,
  `tpbRho01`, `bdryDelta`, `bdryDelta1`).
- Curve and surface irreducibility (`IsDegreeElevated`, `IsPolynomialComposition`,
  `IsIrreducibleCurve`, `IsIrreducibleTPB` — Definition 2).

## Main declarations

- `Papers.arxiv_2310_18337.pt3`, `Papers.arxiv_2310_18337.pt2`.
- `Papers.arxiv_2310_18337.evalTPB`, `Papers.arxiv_2310_18337.tpbLocus`.
- `Papers.arxiv_2310_18337.HaveCoincidence`, `Papers.arxiv_2310_18337.AreCoincident`,
  `Papers.arxiv_2310_18337.HaveCoincidentPart`, `Papers.arxiv_2310_18337.AreDisjoint`,
  `Papers.arxiv_2310_18337.AreDifferent`.
- `Papers.arxiv_2310_18337.affineReparam`, `Papers.arxiv_2310_18337.bilinearReparam`,
  `Papers.arxiv_2310_18337.bilinearQuad`, `Papers.arxiv_2310_18337.HasAffineReparam`,
  `Papers.arxiv_2310_18337.HasDihedralAffineReparam`,
  `Papers.arxiv_2310_18337.HasBilinearReparam`.
- `Papers.arxiv_2310_18337.gridFlip`, `Papers.arxiv_2310_18337.gridTranspose`,
  `Papers.arxiv_2310_18337.gridDihedral`, `Papers.arxiv_2310_18337.GridEqUpToFlips`,
  `Papers.arxiv_2310_18337.GridEqUpToDihedral`, `Papers.arxiv_2310_18337.GridEqUpToSymm`.
- `Papers.arxiv_2310_18337.curveDelta`, `Papers.arxiv_2310_18337.curveDelta1`,
  `Papers.arxiv_2310_18337.tpbRho`, `Papers.arxiv_2310_18337.tpbRho10`,
  `Papers.arxiv_2310_18337.tpbRho01`, `Papers.arxiv_2310_18337.bdryDelta`,
  `Papers.arxiv_2310_18337.bdryDelta1`.
- `Papers.arxiv_2310_18337.IsIrreducibleCurve`, `Papers.arxiv_2310_18337.IsIrreducibleTPB`.

## Source correspondence

- Equation `(ee1)`: `evalTPB`.
- Definition 1 (`sec:1`, lines 139–147): `tpbLocus`, `HaveCoincidence`, `AreCoincident`,
  `HaveCoincidentPart`, `AreDisjoint`, `AreDifferent`.
- Definition 2 (`sec:1`, lines 149–153): `IsDegreeElevated`, `IsPolynomialComposition`,
  `IsIrreducibleCurve`, `IsIrreducibleTPB`.
- Equation `(e02)`: `tpbRho`, `tpbRho10`, `tpbRho01`.
- Boundary finite differences (Subsection 2.2, lines 403–412): `bdryDelta`, `bdryDelta1`.

## Formalization Notes

- Line 138 of `arXiv:2310.18337v1` writes $L(S)$ as the locus of $(u, v, S(u, v))$ in
  $\mathbb{R}^3$; from line 90 and Definition 1, `tpbLocus` models the intended point locus
  $S([0, 1]^2) \subseteq \mathbb{R}^3$.
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

section PointHelpers

/-- Construct a 3D Euclidean vector from Cartesian coordinates `(x, y, z)`. -/
def pt3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Definitional unfolding of `pt3`. -/
lemma pt3_def (x y z : ℝ) : pt3 x y z = WithLp.toLp 2 ![x, y, z] := by rfl

/-- First coordinate of `pt3 x y z`. -/
@[simp]
lemma pt3_zero (x y z : ℝ) : pt3 x y z 0 = x := by rfl

/-- Second coordinate of `pt3 x y z`. -/
@[simp]
lemma pt3_one (x y z : ℝ) : pt3 x y z 1 = y := by rfl

/-- Third coordinate of `pt3 x y z`. -/
@[simp]
lemma pt3_two (x y z : ℝ) : pt3 x y z 2 = z := by rfl

/-- Coordinatewise equality characterization for `pt3`. -/
lemma pt3_eq_iff (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    pt3 x₁ y₁ z₁ = pt3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Construct a 2D Euclidean point from coordinates `(x, y)`. -/
def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `pt2`. -/
lemma pt2_def (x y : ℝ) : pt2 x y = WithLp.toLp 2 ![x, y] := by rfl

/-- First coordinate of `pt2 x y`. -/
@[simp]
lemma pt2_zero (x y : ℝ) : pt2 x y 0 = x := by rfl

/-- Second coordinate of `pt2 x y`. -/
@[simp]
lemma pt2_one (x y : ℝ) : pt2 x y 1 = y := by rfl

/-- Coordinatewise equality characterization for `pt2`. -/
lemma pt2_eq_iff (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ = pt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  · rintro ⟨rfl, rfl⟩; rfl

end PointHelpers

section SurfacesAndCurves

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Evaluate a tensor product Bézier (TPB) surface of degree `(n, m)` with control polygon
`p : Fin (n + 1) → Fin (m + 1) → E` at parameters `(u, v)`. -/
noncomputable def evalTPB {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (u v : ℝ) : E :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    (Bezier.bernsteinEval n i.1 u * Bezier.bernsteinEval m j.1 v) • p i j

/-- Definitional unfolding of `evalTPB`. -/
lemma evalTPB_def {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) :
    evalTPB p = fun u v ↦ ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      (Bezier.bernsteinEval n i.1 u * Bezier.bernsteinEval m j.1 v) • p i j := by rfl

/-- Evaluation formula for `evalTPB`. -/
lemma evalTPB_apply {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (u v : ℝ) :
    evalTPB p u v = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      (Bezier.bernsteinEval n i.1 u * Bezier.bernsteinEval m j.1 v) • p i j := by rfl

/-- Evaluation of `evalTPB` expressed via Mathlib's `bernsteinPolynomial`. -/
lemma evalTPB_eq_bernsteinPolynomial {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (u v : ℝ) :
    evalTPB p u v = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      ((bernsteinPolynomial ℝ n i).eval u * (bernsteinPolynomial ℝ m j).eval v) • p i j := by
  simp only [evalTPB_apply, Bezier.bernsteinEval_eq_eval_bernsteinPolynomial]

/-- Evaluating a TPB surface via iterated `Bezier.evalCurve` along the `v` then `u` directions. -/
lemma evalTPB_eq_evalCurve {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (u v : ℝ) :
    evalTPB p u v = Bezier.evalCurve n (fun i ↦ Bezier.evalCurve m (p i) v) u := by
  simp only [evalTPB_apply, Bezier.evalCurve_def, Finset.smul_sum, smul_smul]

/-- Evaluating a TPB surface via iterated `Bezier.evalCurve` along the `u` then `v` directions. -/
lemma evalTPB_eq_evalCurve_swap {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (u v : ℝ) :
    evalTPB p u v = Bezier.evalCurve m (fun j ↦ Bezier.evalCurve n (fun i ↦ p i j) u) v := by
  rw [evalTPB_apply, Finset.sum_comm, Bezier.evalCurve_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Bezier.evalCurve_def, Finset.smul_sum, smul_smul, mul_comm]

/-- Boundary restriction `evalTPB p s 0` equals the `j = 0` Bézier boundary curve. -/
@[simp]
lemma evalTPB_zero_right {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (s : ℝ) :
    evalTPB p s 0 = Bezier.evalCurve n (fun i ↦ p i 0) s := by
  rw [evalTPB_eq_evalCurve_swap, Bezier.evalCurve_at_zero]

/-- Boundary restriction `evalTPB p 0 t` equals the `i = 0` Bézier boundary curve. -/
@[simp]
lemma evalTPB_zero_left {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (t : ℝ) :
    evalTPB p 0 t = Bezier.evalCurve m (fun j ↦ p 0 j) t := by
  rw [evalTPB_eq_evalCurve, Bezier.evalCurve_at_zero]

/-- Boundary restriction `evalTPB p s 1` equals the `j = m` Bézier boundary curve. -/
@[simp]
lemma evalTPB_one_right {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (s : ℝ) :
    evalTPB p s 1 = Bezier.evalCurve n (fun i ↦ p i (Fin.last m)) s := by
  rw [evalTPB_eq_evalCurve_swap, Bezier.evalCurve_at_one]

/-- Boundary restriction `evalTPB p 1 t` equals the `i = n` Bézier boundary curve. -/
@[simp]
lemma evalTPB_one_left {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (t : ℝ) :
    evalTPB p 1 t = Bezier.evalCurve m (fun j ↦ p (Fin.last n) j) t := by
  rw [evalTPB_eq_evalCurve, Bezier.evalCurve_at_one]

/-- Point locus `L(S)` of a TPB surface over the unit parameter square `[0, 1] × [0, 1]`. -/
def tpbLocus {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) : Set E :=
  { x | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1, evalTPB p u v = x }

/-- Definitional unfolding of `tpbLocus`. -/
lemma tpbLocus_def {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) :
    tpbLocus p =
      { x | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1, evalTPB p u v = x } := by rfl

/-- Membership characterization for `tpbLocus`. -/
@[simp]
lemma mem_tpbLocus_iff {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (x : E) :
    x ∈ tpbLocus p ↔
      ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1, evalTPB p u v = x := by rfl

/-- Any evaluation of `evalTPB p` at `(u, v) ∈ [0, 1]²` belongs to `tpbLocus p`. -/
lemma evalTPB_mem_tpbLocus {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    evalTPB p u v ∈ tpbLocus p := by
  exact ⟨u, hu, v, hv, rfl⟩

end SurfacesAndCurves

section CoincidenceDefinitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Definition 1: Two TPB surfaces `p₁` and `p₂` have coincidence if there exists a TPB surface
`p` containing both `tpbLocus p₁` and `tpbLocus p₂`. -/
def HaveCoincidence {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) : Prop :=
  ∃ (n m : ℕ) (p : Fin (n + 1) → Fin (m + 1) → E),
    tpbLocus p₁ ⊆ tpbLocus p ∧ tpbLocus p₂ ⊆ tpbLocus p

/-- Definitional characterization of `HaveCoincidence`. -/
lemma haveCoincidence_iff {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) :
    HaveCoincidence p₁ p₂ ↔ ∃ (n m : ℕ) (p : Fin (n + 1) → Fin (m + 1) → E),
      tpbLocus p₁ ⊆ tpbLocus p ∧ tpbLocus p₂ ⊆ tpbLocus p := by rfl

/-- Symmetry of `HaveCoincidence`. -/
lemma haveCoincidence_comm {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) :
    HaveCoincidence p₁ p₂ ↔ HaveCoincidence p₂ p₁ := by
  exact ⟨fun ⟨n, m, p, h₁, h₂⟩ ↦ ⟨n, m, p, h₂, h₁⟩, fun ⟨n, m, p, h₁, h₂⟩ ↦ ⟨n, m, p, h₂, h₁⟩⟩

/-- Definition 1(i): Two TPB surfaces are coincident if their loci coincide (`L(S₁) = L(S₂)`). -/
def AreCoincident {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) : Prop :=
  tpbLocus p₁ = tpbLocus p₂

/-- Characterization of `AreCoincident`. -/
@[simp]
lemma areCoincident_iff {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) :
    AreCoincident p₁ p₂ ↔ tpbLocus p₁ = tpbLocus p₂ := by rfl

/-- Coincident surfaces automatically have coincidence (taking `S = S₁`). -/
lemma AreCoincident.haveCoincidence {n₁ m₁ n₂ m₂ : ℕ} {p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E}
    {p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E} (h : AreCoincident p₁ p₂) :
    HaveCoincidence p₁ p₂ := by
  rw [haveCoincidence_iff]
  rw [areCoincident_iff] at h
  exact ⟨n₁, m₁, p₁, Set.Subset.rfl, h.symm.subset⟩

/-- Definition 1(ii): Two TPB surfaces have a coincident part when they have coincidence and
`L(S₁) ∩ L(S₂)` is nonempty. -/
def HaveCoincidentPart {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) : Prop :=
  HaveCoincidence p₁ p₂ ∧ (tpbLocus p₁ ∩ tpbLocus p₂).Nonempty

/-- Characterization of `HaveCoincidentPart`. -/
lemma haveCoincidentPart_iff {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) :
    HaveCoincidentPart p₁ p₂ ↔
      HaveCoincidence p₁ p₂ ∧ (tpbLocus p₁ ∩ tpbLocus p₂).Nonempty := by rfl

/-- Surfaces with a coincident part have coincidence. -/
lemma HaveCoincidentPart.haveCoincidence {n₁ m₁ n₂ m₂ : ℕ}
    {p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E} {p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E}
    (h : HaveCoincidentPart p₁ p₂) : HaveCoincidence p₁ p₂ :=
  h.1

/-- Definition 1(iii): Two TPB surfaces are disjoint when they have coincidence and
`L(S₁) ∩ L(S₂) = ∅`. -/
def AreDisjoint {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) : Prop :=
  HaveCoincidence p₁ p₂ ∧ tpbLocus p₁ ∩ tpbLocus p₂ = ∅

/-- Characterization of `AreDisjoint`. -/
lemma areDisjoint_iff {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) :
    AreDisjoint p₁ p₂ ↔ HaveCoincidence p₁ p₂ ∧ tpbLocus p₁ ∩ tpbLocus p₂ = ∅ := by rfl

/-- Disjoint surfaces (in the sense of Definition 1(iii)) have coincidence. -/
lemma AreDisjoint.haveCoincidence {n₁ m₁ n₂ m₂ : ℕ}
    {p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E} {p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E}
    (h : AreDisjoint p₁ p₂) : HaveCoincidence p₁ p₂ :=
  h.1

/-- Surfaces with a coincident part are not disjoint. -/
lemma HaveCoincidentPart.not_areDisjoint {n₁ m₁ n₂ m₂ : ℕ}
    {p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E} {p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E}
    (h : HaveCoincidentPart p₁ p₂) : ¬ AreDisjoint p₁ p₂ := by
  rintro ⟨_, hemp⟩
  rcases h.2 with ⟨x, hx⟩
  rw [hemp] at hx
  exact hx

/-- Definition 1: Two TPB surfaces are different if they do not have coincidence. -/
def AreDifferent {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) : Prop :=
  ¬ HaveCoincidence p₁ p₂

/-- Characterization of `AreDifferent`. -/
@[simp]
lemma areDifferent_iff {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) :
    AreDifferent p₁ p₂ ↔ ¬ HaveCoincidence p₁ p₂ := by rfl

end CoincidenceDefinitions

section ReparameterizationMaps

/-- Axis-aligned affine transformation `φ(s, t) = ((1 - s)a + sb, (1 - t)c + td)` of `(k1)`. -/
def affineReparam (a b c d s t : ℝ) : ℝ × ℝ :=
  ((1 - s) * a + s * b, (1 - t) * c + t * d)

/-- Definitional unfolding of `affineReparam`. -/
lemma affineReparam_def (a b c d : ℝ) :
    affineReparam a b c d = fun s t ↦ ((1 - s) * a + s * b, (1 - t) * c + t * d) := by rfl

/-- Evaluation of `affineReparam`. -/
@[simp]
lemma affineReparam_apply (a b c d s t : ℝ) :
    affineReparam a b c d s t = ((1 - s) * a + s * b, (1 - t) * c + t * d) := by rfl

/-- Bilinear transformation `ψ(s, t)` mapping `[0, 1]²` to quadrilateral `ABCD` of `(k5)`. -/
def bilinearReparam (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t : ℝ) : ℝ × ℝ :=
  ((1 - s) * (1 - t) * a₁ + (1 - s) * t * d₁ + s * t * c₁ + s * (1 - t) * b₁,
   (1 - s) * (1 - t) * a₂ + (1 - s) * t * d₂ + s * t * c₂ + s * (1 - t) * b₂)

/-- Definitional unfolding of `bilinearReparam`. -/
lemma bilinearReparam_def (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ = fun s t ↦
      ((1 - s) * (1 - t) * a₁ + (1 - s) * t * d₁ + s * t * c₁ + s * (1 - t) * b₁,
       (1 - s) * (1 - t) * a₂ + (1 - s) * t * d₂ + s * t * c₂ + s * (1 - t) * b₂) := by rfl

/-- Evaluation of `bilinearReparam`. -/
@[simp]
lemma bilinearReparam_apply (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t : ℝ) :
    bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t =
      ((1 - s) * (1 - t) * a₁ + (1 - s) * t * d₁ + s * t * c₁ + s * (1 - t) * b₁,
       (1 - s) * (1 - t) * a₂ + (1 - s) * t * d₂ + s * t * c₂ + s * (1 - t) * b₂) := by rfl

/-- The quadrilateral polygon `ABCD` in `EuclideanSpace ℝ (Fin 2)` associated with
`bilinearReparam`. -/
def bilinearQuad (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![pt2 a₁ a₂, pt2 b₁ b₂, pt2 c₁ c₂, pt2 d₁ d₂]⟩

/-- Vertex lookup for `bilinearQuad`. -/
@[simp]
lemma bilinearQuad_vertices (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    (bilinearQuad a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂).vertices =
      ![pt2 a₁ a₂, pt2 b₁ b₂, pt2 c₁ c₂, pt2 d₁ d₂] := by rfl

end ReparameterizationMaps

section GridSymmetries

variable {E : Type*}

/-- The four axis-preserving flips of a rectangular `(n, m)` control polygon corresponding to
`(s, t)`, `(1 - s, t)`, `(s, 1 - t)`, and `(1 - s, 1 - t)`. -/
def gridFlip {n m : ℕ} (k : Fin 4) (p : Fin (n + 1) → Fin (m + 1) → E) :
    Fin (n + 1) → Fin (m + 1) → E :=
  match k with
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => fun i j ↦ p i.rev j
  | ⟨2, _⟩ => fun i j ↦ p i j.rev
  | ⟨3, _⟩ => fun i j ↦ p i.rev j.rev

/-- Identity flip `gridFlip 0`. -/
@[simp]
lemma gridFlip_zero {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) :
    gridFlip 0 p = p := by rfl

/-- Flip `gridFlip 1` reversing the first index. -/
@[simp]
lemma gridFlip_one {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (i : Fin (n + 1))
    (j : Fin (m + 1)) : gridFlip 1 p i j = p i.rev j := by rfl

/-- Flip `gridFlip 2` reversing the second index. -/
@[simp]
lemma gridFlip_two {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (i : Fin (n + 1))
    (j : Fin (m + 1)) : gridFlip 2 p i j = p i j.rev := by rfl

/-- Flip `gridFlip 3` reversing both indices. -/
@[simp]
lemma gridFlip_three {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) (i : Fin (n + 1))
    (j : Fin (m + 1)) : gridFlip 3 p i j = p i.rev j.rev := by rfl

/-- Transpose of a square `(n, n)` control polygon. -/
def gridTranspose {n : ℕ} (p : Fin (n + 1) → Fin (n + 1) → E) :
    Fin (n + 1) → Fin (n + 1) → E :=
  fun i j ↦ p j i

/-- Definitional unfolding of `gridTranspose`. -/
lemma gridTranspose_def {n : ℕ} (p : Fin (n + 1) → Fin (n + 1) → E) :
    gridTranspose p = fun i j ↦ p j i := by rfl

/-- Entrywise evaluation of `gridTranspose`. -/
@[simp]
lemma gridTranspose_apply {n : ℕ} (p : Fin (n + 1) → Fin (n + 1) → E) (i j : Fin (n + 1)) :
    gridTranspose p i j = p j i := by rfl

/-- All eight dihedral enumerations of a square `(n, n)` control polygon. -/
def gridDihedral {n : ℕ} (k : Fin 8) (p : Fin (n + 1) → Fin (n + 1) → E) :
    Fin (n + 1) → Fin (n + 1) → E :=
  if h : k.1 < 4 then gridFlip ⟨k.1, h⟩ p
  else gridFlip ⟨k.1 - 4, by omega⟩ (gridTranspose p)

/-- Lower four dihedral actions agree with `gridFlip`. -/
lemma gridDihedral_lt {n : ℕ} {k : Fin 8} (hk : k.1 < 4)
    (p : Fin (n + 1) → Fin (n + 1) → E) :
    gridDihedral k p = gridFlip ⟨k.1, hk⟩ p := by
  unfold gridDihedral; simp [hk]

/-- Upper four dihedral actions apply `gridFlip` to `gridTranspose`. -/
lemma gridDihedral_ge {n : ℕ} {k : Fin 8} (hk : 4 ≤ k.1)
    (p : Fin (n + 1) → Fin (n + 1) → E) :
    gridDihedral k p = gridFlip ⟨k.1 - 4, by omega⟩ (gridTranspose p) := by
  unfold gridDihedral; simp [show ¬ k.1 < 4 by omega]

/-- Identity element `k = 0` of `gridDihedral`. -/
@[simp]
lemma gridDihedral_zero {n : ℕ} (p : Fin (n + 1) → Fin (n + 1) → E) :
    gridDihedral 0 p = p := by
  rw [gridDihedral_lt (by decide)]
  exact gridFlip_zero p

/-- Two `(n, m)` control polygons agree up to the four axis-preserving flips. -/
def GridEqUpToFlips {n m : ℕ} (p q : Fin (n + 1) → Fin (m + 1) → E) : Prop :=
  ∃ k : Fin 4, gridFlip k q = p

/-- Characterization of `GridEqUpToFlips`. -/
lemma gridEqUpToFlips_iff {n m : ℕ} (p q : Fin (n + 1) → Fin (m + 1) → E) :
    GridEqUpToFlips p q ↔ ∃ k : Fin 4, gridFlip k q = p := by rfl

/-- Reflexivity of `GridEqUpToFlips`. -/
@[simp]
lemma gridEqUpToFlips_refl {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) :
    GridEqUpToFlips p p := by
  exact ⟨0, gridFlip_zero p⟩

/-- Two `(n, n)` control polygons agree up to the eight dihedral enumerations of the square. -/
def GridEqUpToDihedral {n : ℕ} (p q : Fin (n + 1) → Fin (n + 1) → E) : Prop :=
  ∃ k : Fin 8, gridDihedral k q = p

/-- Characterization of `GridEqUpToDihedral`. -/
lemma gridEqUpToDihedral_iff {n : ℕ} (p q : Fin (n + 1) → Fin (n + 1) → E) :
    GridEqUpToDihedral p q ↔ ∃ k : Fin 8, gridDihedral k q = p := by rfl

/-- Reflexivity of `GridEqUpToDihedral`. -/
@[simp]
lemma gridEqUpToDihedral_refl {n : ℕ} (p : Fin (n + 1) → Fin (n + 1) → E) :
    GridEqUpToDihedral p p := by
  exact ⟨0, gridDihedral_zero p⟩

/-- Two `(n, m)` control polygons agree up to valid dihedral symmetries of the unit square
(all 8 when `n = m`, and the 4 axis-preserving flips when `n ≠ m`). -/
def GridEqUpToSymm {n m : ℕ} (p q : Fin (n + 1) → Fin (m + 1) → E) : Prop :=
  GridEqUpToFlips p q ∨ ∃ h : n = m, GridEqUpToDihedral (h ▸ p) (h ▸ q)

/-- Characterization of `GridEqUpToSymm`. -/
lemma gridEqUpToSymm_iff {n m : ℕ} (p q : Fin (n + 1) → Fin (m + 1) → E) :
    GridEqUpToSymm p q ↔
      GridEqUpToFlips p q ∨ ∃ h : n = m, GridEqUpToDihedral (h ▸ p) (h ▸ q) := by rfl

/-- When `n = m`, `GridEqUpToSymm` reduces to `GridEqUpToDihedral`. -/
lemma gridEqUpToSymm_of_eq {n : ℕ} (p q : Fin (n + 1) → Fin (n + 1) → E) :
    GridEqUpToSymm p q ↔ GridEqUpToDihedral p q := by
  rw [gridEqUpToSymm_iff]
  constructor
  · rintro (⟨k, hk⟩ | ⟨_, hk⟩)
    · refine ⟨⟨k.1, Nat.lt_trans k.isLt (by decide)⟩, ?_⟩
      rw [gridDihedral_lt (Fin.isLt k)]
      exact hk
    · exact hk
  · intro hk
    exact Or.inr ⟨rfl, hk⟩

/-- Reflexivity of `GridEqUpToSymm`. -/
@[simp]
lemma gridEqUpToSymm_refl {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) :
    GridEqUpToSymm p p := by
  exact Or.inl (gridEqUpToFlips_refl p)

end GridSymmetries

section Reparameterizations

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Surface `p₂` is an axis-aligned affine reparameterization of `p₁` (`Proposition 1(i)`). -/
def HasAffineReparam {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) : Prop :=
  ∃ a b c d : ℝ, ∀ s t, evalTPB p₂ s t = evalTPB p₁ ((1 - s) * a + s * b) ((1 - t) * c + t * d)

/-- Characterization of `HasAffineReparam`. -/
lemma hasAffineReparam_iff {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) :
    HasAffineReparam p₁ p₂ ↔
      ∃ a b c d : ℝ, ∀ s t,
        evalTPB p₂ s t = evalTPB p₁ ((1 - s) * a + s * b) ((1 - t) * c + t * d) := by rfl

/-- Surface `p₂` is an affine reparameterization of `p₁` allowing `(s, t)` swap when degrees are
equal (`n₂ = m₂`). -/
def HasDihedralAffineReparam {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) : Prop :=
  HasAffineReparam p₁ p₂ ∨
    (n₂ = m₂ ∧ ∃ a b c d : ℝ, ∀ s t,
      evalTPB p₂ s t = evalTPB p₁ ((1 - t) * a + t * b) ((1 - s) * c + s * d))

/-- Characterization of `HasDihedralAffineReparam`. -/
lemma hasDihedralAffineReparam_iff {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) :
    HasDihedralAffineReparam p₁ p₂ ↔
      HasAffineReparam p₁ p₂ ∨
        (n₂ = m₂ ∧ ∃ a b c d : ℝ, ∀ s t,
          evalTPB p₂ s t = evalTPB p₁ ((1 - t) * a + t * b) ((1 - s) * c + s * d)) := by rfl

/-- Surface `p₂` is a bilinear reparameterization of `p₁` (`Proposition 1(ii)`). -/
def HasBilinearReparam {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) : Prop :=
  ∃ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ, ∀ s t,
    let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t
    evalTPB p₂ s t = evalTPB p₁ uv.1 uv.2

/-- Characterization of `HasBilinearReparam`. -/
lemma hasBilinearReparam_iff {n₁ m₁ n₂ m₂ : ℕ} (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E)
    (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E) :
    HasBilinearReparam p₁ p₂ ↔
      ∃ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ, ∀ s t,
        let uv := bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t
        evalTPB p₂ s t = evalTPB p₁ uv.1 uv.2 := by rfl

/-- Evaluating a flipped Bernstein control polygon `(gridFlip k p)` flips `(s, t)` on `[0, 1]²`.
-/
lemma evalTPB_gridFlip {n m : ℕ} (k : Fin 4) (p : Fin (n + 1) → Fin (m + 1) → E) (s t : ℝ) :
    evalTPB (gridFlip k p) s t = match k with
      | ⟨0, _⟩ => evalTPB p s t
      | ⟨1, _⟩ => evalTPB p (1 - s) t
      | ⟨2, _⟩ => evalTPB p s (1 - t)
      | ⟨3, _⟩ => evalTPB p (1 - s) (1 - t) := by
  have hflip : ∀ (d : ℕ) (f : Fin (d + 1) → E) (x : ℝ),
      ∑ i : Fin (d + 1), Bezier.bernsteinEval d i.1 x • f i.rev =
        ∑ i : Fin (d + 1), Bezier.bernsteinEval d i.1 (1 - x) • f i := by
    intro d f x
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
    simp only [Fin.revPerm_apply, Bezier.bernsteinEval_eq_eval_bernsteinPolynomial]
    have hfl := congrArg (Polynomial.eval (1 - x))
      (bernsteinPolynomial.flip ℝ d i.1 (Nat.lt_succ_iff.mp i.isLt))
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      sub_sub_cancel] at hfl
    have hrev : d - i.1 = i.rev.1 := by rw [Fin.val_rev]; omega
    rw [hrev] at hfl
    rw [← hfl]
  fin_cases k
  · rfl
  · dsimp only
    rw [evalTPB_eq_evalCurve, evalTPB_eq_evalCurve, Bezier.evalCurve_def, Bezier.evalCurve_def]
    have h := hflip n (fun i ↦ Bezier.evalCurve m (p i) t) s
    convert h using 2 with i _
    rfl
  · dsimp only
    rw [evalTPB_eq_evalCurve_swap, evalTPB_eq_evalCurve_swap,
      Bezier.evalCurve_def, Bezier.evalCurve_def]
    have h := hflip m (fun j ↦ Bezier.evalCurve n (fun i ↦ p i j) s) t
    convert h using 2 with j _
    rfl
  · dsimp only
    rw [evalTPB_eq_evalCurve, evalTPB_eq_evalCurve, Bezier.evalCurve_def, Bezier.evalCurve_def]
    have h1 := hflip n (fun i ↦ Bezier.evalCurve m (fun j ↦ p i j.rev) t) s
    calc ∑ i : Fin (n + 1), Bezier.bernsteinEval n i.1 s •
          Bezier.evalCurve m (gridFlip 3 p i) t
        = ∑ i : Fin (n + 1), Bezier.bernsteinEval n i.1 s •
          Bezier.evalCurve m (fun j ↦ p i.rev j.rev) t := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
      _ = ∑ i : Fin (n + 1), Bezier.bernsteinEval n i.1 (1 - s) •
          Bezier.evalCurve m (fun j ↦ p i j.rev) t := h1
      _ = ∑ i : Fin (n + 1), Bezier.bernsteinEval n i.1 (1 - s) •
          Bezier.evalCurve m (p i) (1 - t) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          rw [Bezier.evalCurve_def, Bezier.evalCurve_def]
          exact hflip m (p i) t

/-- Evaluating a transposed `(n, n)` TPB surface swaps `s` and `t`. -/
@[simp]
lemma evalTPB_gridTranspose {n : ℕ} (p : Fin (n + 1) → Fin (n + 1) → E) (s t : ℝ) :
    evalTPB (gridTranspose p) s t = evalTPB p t s := by
  simp only [gridTranspose_apply, evalTPB_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- Evaluating a dihedrally transformed `(n, n)` TPB surface swaps/flips `(s, t)` on `[0, 1]²`. -/
lemma evalTPB_gridDihedral {n : ℕ} (k : Fin 8) (p : Fin (n + 1) → Fin (n + 1) → E) (s t : ℝ) :
    ∃ u v : ℝ, (u = s ∨ u = 1 - s ∨ u = t ∨ u = 1 - t) ∧
      (v = t ∨ v = 1 - t ∨ v = s ∨ v = 1 - s) ∧
      ((u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1) ↔
        (s ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ Set.Icc (0 : ℝ) 1)) ∧
      evalTPB (gridDihedral k p) s t = evalTPB p u v := by
  have hmem : ∀ x : ℝ, (1 - x) ∈ Set.Icc (0 : ℝ) 1 ↔ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    simp only [Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  fin_cases k
  · refine ⟨s, t, Or.inl rfl, Or.inl rfl, Iff.rfl, ?_⟩
    rw [gridDihedral_lt (by decide), evalTPB_gridFlip]
  · refine ⟨1 - s, t, Or.inr (Or.inl rfl), Or.inl rfl, by simp [hmem], ?_⟩
    rw [gridDihedral_lt (by decide)]
    exact evalTPB_gridFlip ⟨1, by decide⟩ p s t
  · refine ⟨s, 1 - t, Or.inl rfl, Or.inr (Or.inl rfl), by simp [hmem], ?_⟩
    rw [gridDihedral_lt (by decide)]
    exact evalTPB_gridFlip ⟨2, by decide⟩ p s t
  · refine ⟨1 - s, 1 - t, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), by simp [hmem], ?_⟩
    rw [gridDihedral_lt (by decide)]
    exact evalTPB_gridFlip ⟨3, by decide⟩ p s t
  · refine ⟨t, s, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inl rfl)), and_comm, ?_⟩
    rw [gridDihedral_ge (by decide), evalTPB_gridFlip]; dsimp only
    exact evalTPB_gridTranspose p s t
  · refine ⟨t, 1 - s, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl)),
      by simp [hmem, and_comm], ?_⟩
    rw [gridDihedral_ge (by decide), evalTPB_gridFlip]; dsimp only
    exact evalTPB_gridTranspose p (1 - s) t
  · refine ⟨1 - t, s, Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl)),
      by simp [hmem, and_comm], ?_⟩
    rw [gridDihedral_ge (by decide), evalTPB_gridFlip]; dsimp only
    exact evalTPB_gridTranspose p s (1 - t)
  · refine ⟨1 - t, 1 - s, Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inr rfl)),
      by simp [hmem, and_comm], ?_⟩
    rw [gridDihedral_ge (by decide), evalTPB_gridFlip]; dsimp only
    exact evalTPB_gridTranspose p (1 - s) (1 - t)

/-- `gridFlip k` preserves the locus `tpbLocus p`. -/
@[simp]
lemma tpbLocus_gridFlip {n m : ℕ} (k : Fin 4) (p : Fin (n + 1) → Fin (m + 1) → E) :
    tpbLocus (gridFlip k p) = tpbLocus p := by
  ext x
  simp only [mem_tpbLocus_iff]
  have hmem : ∀ a : ℝ, (1 - a) ∈ Set.Icc (0 : ℝ) 1 ↔ a ∈ Set.Icc (0 : ℝ) 1 := fun a ↦ by
    simp only [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
  fin_cases k
  · simp only [evalTPB_gridFlip]
  · simp only [evalTPB_gridFlip]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩; exact ⟨1 - s, (hmem s).mpr hs, t, ht, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨1 - u, (hmem u).mpr hu, v, hv, by rw [sub_sub_cancel]⟩
  · simp only [evalTPB_gridFlip]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩; exact ⟨s, hs, 1 - t, (hmem t).mpr ht, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, hu, 1 - v, (hmem v).mpr hv, by rw [sub_sub_cancel]⟩
  · simp only [evalTPB_gridFlip]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨1 - s, (hmem s).mpr hs, 1 - t, (hmem t).mpr ht, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨1 - u, (hmem u).mpr hu, 1 - v, (hmem v).mpr hv,
        by rw [sub_sub_cancel, sub_sub_cancel]⟩

/-- `gridTranspose` preserves the locus `tpbLocus p`. -/
@[simp]
lemma tpbLocus_gridTranspose {n : ℕ} (p : Fin (n + 1) → Fin (n + 1) → E) :
    tpbLocus (gridTranspose p) = tpbLocus p := by
  ext x
  simp only [mem_tpbLocus_iff, evalTPB_gridTranspose]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h⟩, fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h⟩⟩

/-- `gridDihedral k` preserves the locus `tpbLocus p`. -/
@[simp]
lemma tpbLocus_gridDihedral {n : ℕ} (k : Fin 8) (p : Fin (n + 1) → Fin (n + 1) → E) :
    tpbLocus (gridDihedral k p) = tpbLocus p := by
  rcases Nat.lt_or_ge k.1 4 with hk | hk
  · rw [gridDihedral_lt hk, tpbLocus_gridFlip]
  · rw [gridDihedral_ge hk, tpbLocus_gridFlip, tpbLocus_gridTranspose]

/-- Control polygons related by `GridEqUpToSymm` have identical loci. -/
lemma tpbLocus_eq_of_gridEqUpToSymm {n m : ℕ} {p q : Fin (n + 1) → Fin (m + 1) → E}
    (h : GridEqUpToSymm p q) : tpbLocus p = tpbLocus q := by
  rw [gridEqUpToSymm_iff] at h
  rcases h with ⟨k, rfl⟩ | ⟨hnm, k, hk⟩
  · exact tpbLocus_gridFlip k q
  · subst hnm
    dsimp only at hk
    rw [← hk]
    exact tpbLocus_gridDihedral k q

end Reparameterizations

section FiniteDifferences

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Top finite difference `Δ^n c_0` of a Bézier curve of degree `n`. -/
noncomputable def curveDelta {n : ℕ} (c : Fin (n + 1) → E) : E :=
  ∑ i : Fin (n + 1), ((-1 : ℝ) ^ (n - i.1) * (n.choose i.1 : ℝ)) • c i

/-- Definitional unfolding of `curveDelta`. -/
lemma curveDelta_def {n : ℕ} (c : Fin (n + 1) → E) :
    curveDelta c = ∑ i : Fin (n + 1), ((-1 : ℝ) ^ (n - i.1) * (n.choose i.1 : ℝ)) • c i := by rfl

/-- Scaled sub-top finite difference `n Δ^{n-1} c_0` of a Bézier curve of degree `n`. -/
noncomputable def curveDelta1 {n : ℕ} (c : Fin (n + 1) → E) : E :=
  ∑ i : Fin (n + 1), ((-1 : ℝ) ^ (n - i.1) * (n.choose i.1 : ℝ) * ((i.1 : ℝ) - n)) • c i

/-- Definitional unfolding of `curveDelta1`. -/
lemma curveDelta1_def {n : ℕ} (c : Fin (n + 1) → E) :
    curveDelta1 c =
      ∑ i : Fin (n + 1),
        ((-1 : ℝ) ^ (n - i.1) * (n.choose i.1 : ℝ) * ((i.1 : ℝ) - n)) • c i := by rfl

/-- Corner finite difference `ρ := Δ^{n, m} p_{00}` from `(e02)`. -/
noncomputable def tpbRho {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) : E :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    ((-1 : ℝ) ^ ((n - i.1) + (m - j.1)) * (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ)) • p i j

/-- Definitional unfolding of `tpbRho`. -/
lemma tpbRho_def {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) :
    tpbRho p = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      ((-1 : ℝ) ^ ((n - i.1) + (m - j.1)) *
        (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ)) • p i j := by rfl

/-- Corner finite difference `ρ^{1,0} := Δ^{n-1, m} p_{00}` from `(e02)`. -/
noncomputable def tpbRho10 {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) : E :=
  (1 / (n : ℝ)) • ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    ((-1 : ℝ) ^ ((n - i.1) + (m - j.1)) * (n.choose i.1 : ℝ) *
      (m.choose j.1 : ℝ) * ((i.1 : ℝ) - n)) • p i j

/-- Definitional unfolding of `tpbRho10`. -/
lemma tpbRho10_def {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) :
    tpbRho10 p = (1 / (n : ℝ)) • ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      ((-1 : ℝ) ^ ((n - i.1) + (m - j.1)) * (n.choose i.1 : ℝ) *
        (m.choose j.1 : ℝ) * ((i.1 : ℝ) - n)) • p i j := by rfl

/-- Corner finite difference `ρ^{0,1} := Δ^{n, m-1} p_{00}` from `(e02)`. -/
noncomputable def tpbRho01 {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) : E :=
  (1 / (m : ℝ)) • ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    ((-1 : ℝ) ^ ((n - i.1) + (m - j.1)) * (n.choose i.1 : ℝ) *
      (m.choose j.1 : ℝ) * ((j.1 : ℝ) - m)) • p i j

/-- Definitional unfolding of `tpbRho01`. -/
lemma tpbRho01_def {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) :
    tpbRho01 p = (1 / (m : ℝ)) • ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      ((-1 : ℝ) ^ ((n - i.1) + (m - j.1)) * (n.choose i.1 : ℝ) *
        (m.choose j.1 : ℝ) * ((j.1 : ℝ) - m)) • p i j := by rfl

/-- Boundary finite difference `δ_k` (`k = 0..3` corresponding to `k = 1..4` in Section 2.2) of
a degree `(N, N)` TPB surface `p₂`. -/
noncomputable def bdryDelta {N : ℕ} (p₂ : Fin (N + 1) → Fin (N + 1) → E) (k : Fin 4) : E :=
  match k with
  | ⟨0, _⟩ => curveDelta (fun i ↦ p₂ i 0)
  | ⟨1, _⟩ => curveDelta (fun i ↦ p₂ 0 i)
  | ⟨2, _⟩ => curveDelta (fun i ↦ p₂ i ⟨N, Nat.lt_succ_self N⟩)
  | ⟨3, _⟩ => curveDelta (fun i ↦ p₂ ⟨N, Nat.lt_succ_self N⟩ i)

/-- Boundary difference `δ_1` along `t = 0`. -/
@[simp]
lemma bdryDelta_zero {N : ℕ} (p₂ : Fin (N + 1) → Fin (N + 1) → E) :
    bdryDelta p₂ 0 = curveDelta (fun i ↦ p₂ i 0) := by rfl

/-- Boundary difference `δ_2` along `s = 0`. -/
@[simp]
lemma bdryDelta_one {N : ℕ} (p₂ : Fin (N + 1) → Fin (N + 1) → E) :
    bdryDelta p₂ 1 = curveDelta (fun i ↦ p₂ 0 i) := by rfl

/-- Boundary difference `δ_3` along `t = 1`. -/
@[simp]
lemma bdryDelta_two {N : ℕ} (p₂ : Fin (N + 1) → Fin (N + 1) → E) :
    bdryDelta p₂ 2 = curveDelta (fun i ↦ p₂ i ⟨N, Nat.lt_succ_self N⟩) := by rfl

/-- Boundary difference `δ_4` along `s = 1`. -/
@[simp]
lemma bdryDelta_three {N : ℕ} (p₂ : Fin (N + 1) → Fin (N + 1) → E) :
    bdryDelta p₂ 3 = curveDelta (fun i ↦ p₂ ⟨N, Nat.lt_succ_self N⟩ i) := by rfl

/-- Boundary finite difference `δ_k^1` (`k = 0..3` corresponding to `k = 1..4` in Section 2.2) of
a degree `(N, N)` TPB surface `p₂`. -/
noncomputable def bdryDelta1 {N : ℕ} (p₂ : Fin (N + 1) → Fin (N + 1) → E) (k : Fin 4) : E :=
  match k with
  | ⟨0, _⟩ => curveDelta1 (fun i ↦ p₂ i 0)
  | ⟨1, _⟩ => curveDelta1 (fun i ↦ p₂ 0 i)
  | ⟨2, _⟩ => curveDelta1 (fun i ↦ p₂ i ⟨N, Nat.lt_succ_self N⟩)
  | ⟨3, _⟩ => curveDelta1 (fun i ↦ p₂ ⟨N, Nat.lt_succ_self N⟩ i)

/-- Boundary sub-top difference `δ_1^1` along `t = 0`. -/
@[simp]
lemma bdryDelta1_zero {N : ℕ} (p₂ : Fin (N + 1) → Fin (N + 1) → E) :
    bdryDelta1 p₂ 0 = curveDelta1 (fun i ↦ p₂ i 0) := by rfl

/-- Boundary sub-top difference `δ_2^1` along `s = 0`. -/
@[simp]
lemma bdryDelta1_one {N : ℕ} (p₂ : Fin (N + 1) → Fin (N + 1) → E) :
    bdryDelta1 p₂ 1 = curveDelta1 (fun i ↦ p₂ 0 i) := by rfl

/-- Boundary sub-top difference `δ_3^1` along `t = 1`. -/
@[simp]
lemma bdryDelta1_two {N : ℕ} (p₂ : Fin (N + 1) → Fin (N + 1) → E) :
    bdryDelta1 p₂ 2 = curveDelta1 (fun i ↦ p₂ i ⟨N, Nat.lt_succ_self N⟩) := by rfl

/-- Boundary sub-top difference `δ_4^1` along `s = 1`. -/
@[simp]
lemma bdryDelta1_three {N : ℕ} (p₂ : Fin (N + 1) → Fin (N + 1) → E) :
    bdryDelta1 p₂ 3 = curveDelta1 (fun i ↦ p₂ ⟨N, Nat.lt_succ_self N⟩ i) := by rfl

end FiniteDifferences

section Irreducibility

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A Bézier curve `c` of degree `n` is degree-elevated (or degenerate of degree 0) if `n = 0` or
its top monomial coefficient `curveDelta c` vanishes. -/
def IsDegreeElevated {n : ℕ} (c : Fin (n + 1) → E) : Prop :=
  n = 0 ∨ curveDelta c = 0

/-- Characterization of `IsDegreeElevated`. -/
@[simp]
lemma isDegreeElevated_iff {n : ℕ} (c : Fin (n + 1) → E) :
    IsDegreeElevated c ↔ n = 0 ∨ curveDelta c = 0 := by rfl

/-- A Bézier curve `c` is a nontrivial polynomial composition if there exist a polynomial
`φ : ℝ[X]` of degree `≥ 2` and a vector polynomial `q : Fin (d + 1) → E` such that
`Bezier.evalCurve n c t = ∑ k, (φ.eval t)^k • q k` for all `t`. -/
def IsPolynomialComposition {n : ℕ} (c : Fin (n + 1) → E) : Prop :=
  ∃ (d : ℕ) (q : Fin (d + 1) → E) (φ : Polynomial ℝ),
    2 ≤ φ.natDegree ∧
      ∀ t : ℝ, Bezier.evalCurve n c t = ∑ k : Fin (d + 1), (φ.eval t ^ k.1) • q k

/-- Characterization of `IsPolynomialComposition`. -/
lemma isPolynomialComposition_iff {n : ℕ} (c : Fin (n + 1) → E) :
    IsPolynomialComposition c ↔
      ∃ (d : ℕ) (q : Fin (d + 1) → E) (φ : Polynomial ℝ),
        2 ≤ φ.natDegree ∧
          ∀ t : ℝ, Bezier.evalCurve n c t = ∑ k : Fin (d + 1), (φ.eval t ^ k.1) • q k := by rfl

/-- Definition 2 (curves): A Bézier curve is irreducible if it has not been degree elevated
(so `1 ≤ n` and `curveDelta c ≠ 0`) and is not a nontrivial polynomial composition. -/
def IsIrreducibleCurve {n : ℕ} (c : Fin (n + 1) → E) : Prop :=
  ¬ IsDegreeElevated c ∧ ¬ IsPolynomialComposition c

/-- Characterization of `IsIrreducibleCurve`. -/
@[simp]
lemma isIrreducibleCurve_iff {n : ℕ} (c : Fin (n + 1) → E) :
    IsIrreducibleCurve c ↔ ¬ IsDegreeElevated c ∧ ¬ IsPolynomialComposition c := by rfl

/-- An irreducible Bézier curve has positive degree `1 ≤ n`. -/
lemma IsIrreducibleCurve.pos_degree {n : ℕ} {c : Fin (n + 1) → E} (hc : IsIrreducibleCurve c) :
    1 ≤ n := by
  have h1 := hc.1
  simp only [isDegreeElevated_iff, not_or] at h1
  exact Nat.pos_of_ne_zero h1.1

/-- An irreducible Bézier curve has nonzero top finite difference `curveDelta c ≠ 0`. -/
lemma IsIrreducibleCurve.curveDelta_ne_zero {n : ℕ} {c : Fin (n + 1) → E}
    (hc : IsIrreducibleCurve c) : curveDelta c ≠ 0 := by
  have h1 := hc.1
  simp only [isDegreeElevated_iff, not_or] at h1
  exact h1.2

/-- Definition 2 (surfaces): A TPB surface `p` is irreducible if all `u`-curves and all
`v`-curves defined by its control grid are irreducible. -/
def IsIrreducibleTPB {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) : Prop :=
  (∀ j : Fin (m + 1), IsIrreducibleCurve (fun i ↦ p i j)) ∧
  (∀ i : Fin (n + 1), IsIrreducibleCurve (fun j ↦ p i j))

/-- Characterization of `IsIrreducibleTPB`. -/
@[simp]
lemma isIrreducibleTPB_iff {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1) → E) :
    IsIrreducibleTPB p ↔
      (∀ j : Fin (m + 1), IsIrreducibleCurve (fun i ↦ p i j)) ∧
      (∀ i : Fin (n + 1), IsIrreducibleCurve (fun j ↦ p i j)) := by rfl

/-- Positive degree holds for any irreducible TPB surface. -/
lemma IsIrreducibleTPB.pos_degrees {n m : ℕ} {p : Fin (n + 1) → Fin (m + 1) → E}
    (hp : IsIrreducibleTPB p) : 1 ≤ n ∧ 1 ≤ m := by
  exact ⟨(hp.1 0).pos_degree, (hp.2 0).pos_degree⟩

/-- All four boundary finite differences `bdryDelta p₂ k` (`k : Fin 4`) are nonzero for an
irreducible square TPB surface `p₂`. -/
lemma IsIrreducibleTPB.bdryDelta_ne_zero {N : ℕ} {p₂ : Fin (N + 1) → Fin (N + 1) → E}
    (hp₂ : IsIrreducibleTPB p₂) (k : Fin 4) : bdryDelta p₂ k ≠ 0 := by
  fin_cases k
  · exact (hp₂.1 0).curveDelta_ne_zero
  · exact (hp₂.2 0).curveDelta_ne_zero
  · exact (hp₂.1 ⟨N, Nat.lt_succ_self N⟩).curveDelta_ne_zero
  · exact (hp₂.2 ⟨N, Nat.lt_succ_self N⟩).curveDelta_ne_zero

end Irreducibility

end Papers.arxiv_2310_18337
