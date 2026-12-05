module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrike Bücking, Christian Haase, Karin Schaller, Jan-Hendrik de Wiljes,
"LDP Polygons and the Number 12 Revisited", arXiv:2309.02339,
https://arxiv.org/abs/2309.02339 (DOI: https://doi.org/10.37236/12783). Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import Papers.arxiv_2309_02339.ConeTheorem
public import Papers.arxiv_2309_02339.SailRefinement

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Euclidean Sail Geometry, Triangle Volume Bridges, and Subsingleton Uniqueness

This module connects the lattice-chain objects in `ConeSail`, `ConeTheorem`, `DedekindLHS`, and
`SailRefinement` directly to genuine convex hulls, interior lattice points, regular fan
subdivisions, and two-dimensional Lebesgue measure (`MeasureTheory.volume.real`) in
`EuclideanSpace ℝ (Fin 2)`:

1. **Lattice cone triangles `∇_σ`, sails `sail_σ`, and rational dual triangles `conv[m_σ, i]`**:
   - `coneTriangleSet u₁ u₂`: `∇_σ = convexHull ℝ {0, u₁, u₂}` in `EuclideanSpace ℝ (Fin 2)`,
     with exact interior lattice-point equivalence
     `toEuclid (intCastVec n) ∈ interior (coneTriangleSet u₁ u₂) ↔ IsInConeTriangleInterior u₁ u₂ n`
     and `2 * volume.real (coneTriangleSet u₁ u₂) = finTwoDet u₁ u₂`.
   - `coneSailSet u₁ u₂`:
     `sail_σ = ∇_σ \ convexHull ℝ {x ∈ ∇_σ | x ≠ 0 ∧ x ∈ range intToEuclidean}`.
   - `coneComplementSet u₁ u₂`: `∇_σ \ sail_σ = convexHull ℝ (range S.pts)`, proving
     `2 * volume.real (coneComplementSet u₁ u₂) = (S.complementNvol : ℝ)` and
     `2 * volume.real (closure (coneSailSet u₁ u₂)) = (S.k : ℝ)`.
   - `ratTriangleSet a b c`: `convexHull ℝ {a, b, c}` in `EuclideanSpace ℝ (Fin 2)`, proving
     `2 * volume.real (ratTriangleSet a b c) = (ratTriangleNvol a b c : ℝ)`.
2. **Uniqueness of minimal sails & intrinsic Theorem `theoCones`**:
   - `ConeSail.instSubsingleton`: uniqueness of `ConeSail u₁ u₂`.
   - `canonicalConeSail`: unique canonical sail for primitive `(u₁, u₂)` with `0 < finTwoDet u₁ u₂`.
   - `LdpPoly.theoCones`: intrinsic cone-wise identity on `(P : LdpPoly) (i : Fin P.c)` using
     `P.kappa` and genuine Euclidean Lebesgue volumes with zero auxiliary binders.
3. **Smooth refinement fan subdivision & global sail union volume**:
   - `LdpPoly.refinedFan`, `LdpPoly.isRegular_refinedFan`, `LdpPoly.isComplete_refinedFan`,
     `LdpPoly.isSubdivision_refinedFan` (`IsSubdivision P.spanningFan`).
   - `LdpPoly.sailUnionSet`, `LdpPoly.two_mul_volume_real_sailUnionSet`:
     `2 * volume.real (⋃ i, closure (P.coneSailSet i)) = P.refinedRayCount S`.

## Main declarations

- `Papers.arxiv_2309_02339.coneTriangleSet`,
  `Papers.arxiv_2309_02339.mem_interior_coneTriangleSet_iff`,
  `Papers.arxiv_2309_02339.ratTriangleSet`,
  `Papers.arxiv_2309_02339.two_mul_volume_real_ratTriangleSet`.
- `Papers.arxiv_2309_02339.coneSailSet`, `Papers.arxiv_2309_02339.coneComplementSet`,
  `Papers.arxiv_2309_02339.coneComplementSet_eq_hull_pts`,
  `Papers.arxiv_2309_02339.two_mul_volume_real_coneComplementSet`,
  `Papers.arxiv_2309_02339.two_mul_volume_real_closure_coneSailSet`.
- `Papers.arxiv_2309_02339.ConeSail.instSubsingleton`,
  `Papers.arxiv_2309_02339.canonicalConeSail`,
  `Papers.arxiv_2309_02339.LdpPoly.refinedFan`,
  `Papers.arxiv_2309_02339.LdpPoly.isRegular_refinedFan`,
  `Papers.arxiv_2309_02339.LdpPoly.isSubdivision_refinedFan`,
  `Papers.arxiv_2309_02339.LdpPoly.sailUnionSet`,
  `Papers.arxiv_2309_02339.LdpPoly.two_mul_volume_real_sailUnionSet`.

## Source correspondence

- `main.tex`:
  - Section 2.1 (Definition of `∇_σ`, `sail_σ`): `coneTriangleSet`, `coneSailSet`,
    `coneComplementSet`, `two_mul_volume_real_coneComplementSet`.
  - Section 2.2: `LdpPoly.refinedFan`, `LdpPoly.isRegular_refinedFan`,
    `LdpPoly.isSubdivision_refinedFan`.
  - Section 3:
    `ratTriangleSet`, `two_mul_volume_real_ratTriangleSet`,
    `LdpPoly.two_mul_volume_real_sailUnionSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset TauCeti.Toric AlgebraicGeometry
open scoped BigOperators EuclideanGeometry Topology

namespace Papers.arxiv_2309_02339

/-! ### 1. Euclidean triangles `∇_σ` and rational dual triangles `conv(a, b, c)` -/

section TriangleGeometry

private lemma volume_affineSpan_pair_eq_zero (a b : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.volume ((affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) :
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  refine MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume
    (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))) fun htop ↦ ?_
  have hdir : Module.finrank ℝ
      (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).direction ≤ 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    by_cases hab : a -ᵥ b = 0
    · rw [hab, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hab).le
  rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdir
  omega

/-- The lattice triangle `∇_σ = convexHull ℝ {0, u₁, u₂}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coneTriangleSet (u₁ u₂ : Fin 2 → ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {0, toEuclid (intCastVec u₁), toEuclid (intCastVec u₂)}

theorem coneTriangleSet_def (u₁ u₂ : Fin 2 → ℤ) :
    coneTriangleSet u₁ u₂ =
      convexHull ℝ {0, toEuclid (intCastVec u₁), toEuclid (intCastVec u₂)} := rfl

/-- The counterclockwise Euclidean triangle `Polygon` `(0, u₁, u₂)` when `0 < finTwoDet u₁ u₂`. -/
noncomputable def coneTrianglePoly (u₁ u₂ : Fin 2 → ℤ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  Polygon.mk ![0, toEuclid (intCastVec u₁), toEuclid (intCastVec u₂)]

theorem coneTrianglePoly_hull_eq (u₁ u₂ : Fin 2 → ℤ) :
    (coneTrianglePoly u₁ u₂).hull ℝ = coneTriangleSet u₁ u₂ := by
  rw [Polygon.hull_def, Polygon.vertexSet_def, coneTriangleSet_def]
  congr 1
  ext x
  simp only [coneTrianglePoly, Set.mem_range, Fin.exists_fin_succ, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- When `0 < finTwoDet u₁ u₂`, `coneTrianglePoly u₁ u₂` is strictly positively convex. -/
theorem isStrictlyPosConvex_coneTrianglePoly {u₁ u₂ : Fin 2 → ℤ} (hdet : 0 < finTwoDet u₁ u₂) :
    (coneTrianglePoly u₁ u₂).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  refine ⟨le_rfl, fun i k hki hkn ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_eq_cyclicNext le_rfl]
  have hkn' : k ≠ cyclicNext i := by rwa [← finRotate_eq_cyclicNext le_rfl]
  have h01 : cyclicNext (0 : Fin 3) = 1 := Fin.ext (by simp [cyclicNext_val])
  have h12 : cyclicNext (1 : Fin 3) = 2 := Fin.ext (by simp [cyclicNext_val])
  have h20 : cyclicNext (2 : Fin 3) = 0 := Fin.ext (by simp [cyclicNext_val])
  have hdR : 0 < finTwoDet (intCastVec u₁) (intCastVec u₂) := by
    rw [finTwoDet_intCastVec]; exact_mod_cast hdet
  fin_cases i <;> fin_cases k
  · exact absurd rfl hki
  · exact absurd h01.symm hkn'
  · change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
        (toEuclid (intCastVec u₁) - 0) (toEuclid (intCastVec u₂) - 0)
    rw [sub_zero, sub_zero, areaForm_toEuclid]; exact hdR
  · change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
        (toEuclid (intCastVec u₂) - toEuclid (intCastVec u₁))
        (0 - toEuclid (intCastVec u₁))
    rw [zero_sub, ← toEuclid_sub, show -toEuclid (intCastVec u₁) =
        toEuclid (-intCastVec u₁) by ext t; simp, areaForm_toEuclid, finTwoDet_apply]
    rw [finTwoDet_apply] at hdR; simp only [Pi.sub_apply, Pi.neg_apply] at hdR ⊢; linarith
  · exact absurd rfl hki
  · exact absurd h12.symm hkn'
  · exact absurd h20.symm hkn'
  · change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
        (0 - toEuclid (intCastVec u₂))
        (toEuclid (intCastVec u₁) - toEuclid (intCastVec u₂))
    rw [zero_sub, ← toEuclid_sub, show -toEuclid (intCastVec u₂) = toEuclid (-intCastVec u₂) by
      ext t; simp, areaForm_toEuclid, finTwoDet_apply]
    rw [finTwoDet_apply] at hdR; simp only [Pi.sub_apply, Pi.neg_apply] at hdR ⊢; linarith
  · exact absurd rfl hki

/-- Lebesgue area bridge for `coneTriangleSet`: `2 * volume.real (∇_σ) = det(u₁, u₂)`. -/
theorem two_mul_volume_real_coneTriangleSet {u₁ u₂ : Fin 2 → ℤ} (hdet : 0 < finTwoDet u₁ u₂) :
    2 * MeasureTheory.volume.real (coneTriangleSet u₁ u₂) = ((finTwoDet u₁ u₂ : ℤ) : ℝ) := by
  rw [← coneTrianglePoly_hull_eq,
    (isStrictlyPosConvex_coneTrianglePoly hdet).measureReal_hull_eq_signedArea,
    Polygon.signedArea_three, vsub_eq_sub, vsub_eq_sub, coneTrianglePoly]
  change 2 * ((2 : ℝ)⁻¹ * EuclideanGeometry.stdPlaneOrientation.areaForm
    (toEuclid (intCastVec u₁) - 0) (toEuclid (intCastVec u₂) - 0)) = _
  rw [sub_zero, sub_zero, areaForm_toEuclid, finTwoDet_intCastVec]; ring

private lemma coneTriangle_edge_areaForms (u₁ u₂ : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm (toEuclid (intCastVec u₁) - 0) (x - 0) =
      finTwoDet (intCastVec u₁) (WithLp.ofLp x) ∧
    EuclideanGeometry.stdPlaneOrientation.areaForm
      (toEuclid (intCastVec u₂) - toEuclid (intCastVec u₁)) (x - toEuclid (intCastVec u₁)) =
      finTwoDet (intCastVec u₁) (intCastVec u₂) -
        (finTwoDet (WithLp.ofLp x) (intCastVec u₂) +
          finTwoDet (intCastVec u₁) (WithLp.ofLp x)) ∧
    EuclideanGeometry.stdPlaneOrientation.areaForm
      (0 - toEuclid (intCastVec u₂)) (x - toEuclid (intCastVec u₂)) =
      finTwoDet (WithLp.ofLp x) (intCastVec u₂) := by
  rw [sub_zero, sub_zero, zero_sub,
    show x = toEuclid (WithLp.ofLp x) by ext t; rfl,
    show toEuclid (WithLp.ofLp x) - toEuclid (intCastVec u₁) =
      toEuclid (WithLp.ofLp x - intCastVec u₁) by ext t; simp,
    ← toEuclid_sub, ← toEuclid_sub,
    show -toEuclid (intCastVec u₂) = toEuclid (-intCastVec u₂) by ext t; simp]
  simp only [areaForm_toEuclid, finTwoDet_apply, Pi.sub_apply, Pi.neg_apply]
  have hof : (toEuclid (WithLp.ofLp x)).ofLp = WithLp.ofLp x := rfl
  simp only [hof]
  exact ⟨trivial, by ring, by ring⟩

/-- Characterization of membership in `∇_σ = coneTriangleSet u₁ u₂` via determinants. -/
theorem mem_coneTriangleSet_iff {u₁ u₂ : Fin 2 → ℤ} (hdet : 0 < finTwoDet u₁ u₂)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ coneTriangleSet u₁ u₂ ↔
      0 ≤ finTwoDet (WithLp.ofLp x) (intCastVec u₂) ∧
      0 ≤ finTwoDet (intCastVec u₁) (WithLp.ofLp x) ∧
      finTwoDet (WithLp.ofLp x) (intCastVec u₂) + finTwoDet (intCastVec u₁) (WithLp.ofLp x) ≤
        finTwoDet (intCastVec u₁) (intCastVec u₂) := by
  rw [← coneTrianglePoly_hull_eq,
    (isStrictlyPosConvex_coneTrianglePoly hdet).hull_eq_iInter_closedEdgeHalfPlane,
    Set.mem_iInter, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    IsEmpty.forall_iff, and_true]
  simp only [Polygon.mem_closedEdgeHalfPlane_iff,
    Polygon.edgeVec_def, finRotate_eq_cyclicNext le_rfl]
  have h1 : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
  have h2 : (((0 : Fin 1).succ).succ : Fin 3) = 2 := rfl
  rw [h1, h2]
  have h01 : cyclicNext (0 : Fin 3) = 1 := by decide
  have h12 : cyclicNext (1 : Fin 3) = 2 := by decide
  have h20 : cyclicNext (2 : Fin 3) = 0 := by decide
  rw [h01, h12, h20]
  obtain ⟨he0, he1, he2⟩ := coneTriangle_edge_areaForms u₁ u₂ x
  change 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm
      (toEuclid (intCastVec u₁) - 0) (x - 0) ∧
    0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm
      (toEuclid (intCastVec u₂) - toEuclid (intCastVec u₁)) (x - toEuclid (intCastVec u₁)) ∧
    0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm
      (0 - toEuclid (intCastVec u₂)) (x - toEuclid (intCastVec u₂)) ↔ _
  rw [he0, he1, he2]
  exact ⟨fun ⟨ha, hb, hc⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨ha, hb, hc⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Characterization of interior membership `x ∈ interior (coneTriangleSet u₁ u₂)` via strict
determinant inequalities. -/
theorem mem_interior_coneTriangleSet_iff_real {u₁ u₂ : Fin 2 → ℤ} (hdet : 0 < finTwoDet u₁ u₂)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior (coneTriangleSet u₁ u₂) ↔
      0 < finTwoDet (WithLp.ofLp x) (intCastVec u₂) ∧
      0 < finTwoDet (intCastVec u₁) (WithLp.ofLp x) ∧
      finTwoDet (WithLp.ofLp x) (intCastVec u₂) + finTwoDet (intCastVec u₁) (WithLp.ofLp x) <
        finTwoDet (intCastVec u₁) (intCastVec u₂) := by
  rw [← coneTrianglePoly_hull_eq,
    (isStrictlyPosConvex_coneTrianglePoly hdet).interior_hull_eq_iInter_openEdgeHalfPlane,
    Set.mem_iInter, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    IsEmpty.forall_iff, and_true]
  simp only [Polygon.mem_openEdgeHalfPlane_iff,
    Polygon.edgeVec_def, finRotate_eq_cyclicNext le_rfl]
  have h1 : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
  have h2 : (((0 : Fin 1).succ).succ : Fin 3) = 2 := rfl
  rw [h1, h2]
  have h01 : cyclicNext (0 : Fin 3) = 1 := by decide
  have h12 : cyclicNext (1 : Fin 3) = 2 := by decide
  have h20 : cyclicNext (2 : Fin 3) = 0 := by decide
  rw [h01, h12, h20]
  obtain ⟨he0, he1, he2⟩ := coneTriangle_edge_areaForms u₁ u₂ x
  change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm
      (toEuclid (intCastVec u₁) - 0) (x - 0) ∧
    0 < EuclideanGeometry.stdPlaneOrientation.areaForm
      (toEuclid (intCastVec u₂) - toEuclid (intCastVec u₁)) (x - toEuclid (intCastVec u₁)) ∧
    0 < EuclideanGeometry.stdPlaneOrientation.areaForm
      (0 - toEuclid (intCastVec u₂)) (x - toEuclid (intCastVec u₂)) ↔ _
  rw [he0, he1, he2]
  exact ⟨fun ⟨ha, hb, hc⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨ha, hb, hc⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Exact equivalence between Euclidean triangle interior and `IsInConeTriangleInterior` on `ℤ²`. -/
theorem mem_interior_coneTriangleSet_iff {u₁ u₂ : Fin 2 → ℤ} (hdet : 0 < finTwoDet u₁ u₂)
    (n : Fin 2 → ℤ) :
    toEuclid (intCastVec n) ∈ interior (coneTriangleSet u₁ u₂) ↔
      IsInConeTriangleInterior u₁ u₂ n := by
  rw [mem_interior_coneTriangleSet_iff_real hdet, isInConeTriangleInterior_iff]
  change 0 < finTwoDet (intCastVec n) (intCastVec u₂) ∧
      0 < finTwoDet (intCastVec u₁) (intCastVec n) ∧
      finTwoDet (intCastVec n) (intCastVec u₂) + finTwoDet (intCastVec u₁) (intCastVec n) <
        finTwoDet (intCastVec u₁) (intCastVec u₂) ↔ _
  rw [finTwoDet_intCastVec, finTwoDet_intCastVec, finTwoDet_intCastVec]
  norm_cast

/-- The rational triangle `convexHull ℝ {a, b, c}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ratTriangleSet (a b c : Fin 2 → ℚ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {toEuclid (ratToRealVec a), toEuclid (ratToRealVec b), toEuclid (ratToRealVec c)}

theorem ratTriangleSet_def (a b c : Fin 2 → ℚ) :
    ratTriangleSet a b c =
      convexHull ℝ {toEuclid (ratToRealVec a), toEuclid (ratToRealVec b),
        toEuclid (ratToRealVec c)} := rfl

/-- Exact Euclidean Lebesgue area bridge for any rational triangle:
`2 * MeasureTheory.volume.real (ratTriangleSet a b c) = (ratTriangleNvol a b c : ℝ)`. -/
theorem two_mul_volume_real_ratTriangleSet (a b c : Fin 2 → ℚ) :
    2 * MeasureTheory.volume.real (ratTriangleSet a b c) = (ratTriangleNvol a b c : ℝ) := by
  rw [ratTriangleSet_def, ratTriangleNvol_def]
  have hcast : |finTwoDet (b - a) (c - a)| =
      |finTwoDet (ratToRealVec b - ratToRealVec a) (ratToRealVec c - ratToRealVec a)| := by
    rw [finTwoDet_apply, finTwoDet_apply]
    simp only [Pi.sub_apply, ratToRealVec_apply]; push_cast; rfl
  by_cases hdet0 : finTwoDet (b - a) (c - a) = 0
  · rw [hdet0, abs_zero, Rat.cast_zero]
    let p := toEuclid (ratToRealVec a)
    let q := toEuclid (ratToRealVec b)
    let r := toEuclid (ratToRealVec c)
    have hsub : convexHull ℝ {p, q, r} ⊆
        (if p = q then affineSpan ℝ {p, r} else affineSpan ℝ {p, q} : Set _) := by
      split_ifs with hpq
      · refine convexHull_min ?_ (AffineSubspace.convex _)
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact mem_affineSpan ℝ (by simp)
        · rw [← hpq]; exact mem_affineSpan ℝ (by simp)
        · exact mem_affineSpan ℝ (by simp)
      · refine convexHull_min ?_ (AffineSubspace.convex _)
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact mem_affineSpan ℝ (by simp)
        · exact mem_affineSpan ℝ (by simp)
        · have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
            by_contra h0; push Not at h0
            have h00 : b 0 = a 0 := sub_eq_zero.mp h0.1
            have h01 : b 1 = a 1 := sub_eq_zero.mp h0.2
            apply hpq; ext t; fin_cases t
            · simp only [p, q, toEuclid_apply, ratToRealVec_apply]; exact congrArg _ h00.symm
            · simp only [p, q, toEuclid_apply, ratToRealVec_apply]; exact congrArg _ h01.symm
          rw [finTwoDet_apply] at hdet0
          simp only [Pi.sub_apply] at hdet0
          rcases hne with hne0 | hne1
          · let s : ℝ := ((c 0 - a 0 : ℚ) : ℝ) / ((b 0 - a 0 : ℚ) : ℝ)
            have hs : r = AffineMap.lineMap p q s := by
              ext t; fin_cases t
              · simp only [AffineMap.lineMap_apply, p, q, r, vadd_eq_add, vsub_eq_sub,
                  PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toEuclid_apply,
                  ratToRealVec_apply, smul_eq_mul, s]
                have hneR : ((b 0 - a 0 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne0
                push_cast at hneR ⊢; field_simp; ring
              · simp only [AffineMap.lineMap_apply, p, q, r, vadd_eq_add, vsub_eq_sub,
                  PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toEuclid_apply,
                  ratToRealVec_apply, smul_eq_mul, s]
                have hneR : ((b 0 - a 0 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne0
                have hdR : ((b 0 : ℝ) - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
                  exact_mod_cast hdet0
                push_cast at hneR ⊢; field_simp; ring_nf at hdR ⊢; linarith
            rw [hs]
            exact AffineMap.lineMap_mem_affineSpan_pair s p q
          · let s : ℝ := ((c 1 - a 1 : ℚ) : ℝ) / ((b 1 - a 1 : ℚ) : ℝ)
            have hs : r = AffineMap.lineMap p q s := by
              ext t; fin_cases t
              · simp only [AffineMap.lineMap_apply, p, q, r, vadd_eq_add, vsub_eq_sub,
                  PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toEuclid_apply,
                  ratToRealVec_apply, smul_eq_mul, s]
                have hneR : ((b 1 - a 1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne1
                have hdR : ((b 0 : ℝ) - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
                  exact_mod_cast hdet0
                push_cast at hneR ⊢; field_simp; ring_nf at hdR ⊢; linarith
              · simp only [AffineMap.lineMap_apply, p, q, r, vadd_eq_add, vsub_eq_sub,
                  PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toEuclid_apply,
                  ratToRealVec_apply, smul_eq_mul, s]
                have hneR : ((b 1 - a 1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne1
                push_cast at hneR ⊢; field_simp; ring
            rw [hs]
            exact AffineMap.lineMap_mem_affineSpan_pair s p q
    have hzero : MeasureTheory.volume (convexHull ℝ {p, q, r}) = 0 := by
      split_ifs at hsub
      · exact MeasureTheory.measure_mono_null hsub (volume_affineSpan_pair_eq_zero p r)
      · exact MeasureTheory.measure_mono_null hsub (volume_affineSpan_pair_eq_zero p q)
    rw [MeasureTheory.measureReal_def, hzero]; simp
  · let p := toEuclid (ratToRealVec a)
    let q := toEuclid (ratToRealVec b)
    let r := toEuclid (ratToRealVec c)
    have harea_eq : EuclideanGeometry.stdPlaneOrientation.areaForm (q - p) (r - p) =
        ((finTwoDet (b - a) (c - a) : ℚ) : ℝ) := by
      rw [← toEuclid_sub, ← toEuclid_sub, areaForm_toEuclid, finTwoDet_apply, finTwoDet_apply]
      simp only [Pi.sub_apply, ratToRealVec_apply]; push_cast; rfl
    have hdetR_ne : ((finTwoDet (b - a) (c - a) : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hdet0
    have htri_vol (u v : EuclideanSpace ℝ (Fin 2))
        (hpos : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (u - p) (v - p)) :
        2 * MeasureTheory.volume.real (convexHull ℝ {p, u, v}) =
          EuclideanGeometry.stdPlaneOrientation.areaForm (u - p) (v - p) := by
      let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := Polygon.mk ![p, u, v]
      have hpoly_hull : poly.hull ℝ = convexHull ℝ {p, u, v} := by
        rw [Polygon.hull_def, Polygon.vertexSet_def]
        congr 1; ext x
        simp only [poly, Set.mem_range, Fin.exists_fin_succ, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
        refine ⟨le_rfl, fun i k hki hkn ↦ ?_⟩
        rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_eq_cyclicNext le_rfl]
        have hkn' : k ≠ cyclicNext i := by rwa [← finRotate_eq_cyclicNext le_rfl]
        have h01 : cyclicNext (0 : Fin 3) = 1 := Fin.ext (by simp [cyclicNext_val])
        have h12 : cyclicNext (1 : Fin 3) = 2 := Fin.ext (by simp [cyclicNext_val])
        have h20 : cyclicNext (2 : Fin 3) = 0 := Fin.ext (by simp [cyclicNext_val])
        fin_cases i <;> fin_cases k
        · exact absurd rfl hki
        · exact absurd h01.symm hkn'
        · change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (u - p) (v - p); exact hpos
        · change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (v - u) (p - u)
          have heq : EuclideanGeometry.stdPlaneOrientation.areaForm (v - u) (p - u) =
              EuclideanGeometry.stdPlaneOrientation.areaForm (u - p) (v - p) := by
            rw [show v - u = toEuclid (WithLp.ofLp v - WithLp.ofLp u) by ext t; rfl,
              show p - u = toEuclid (WithLp.ofLp p - WithLp.ofLp u) by ext t; rfl,
              show u - p = toEuclid (WithLp.ofLp u - WithLp.ofLp p) by ext t; rfl,
              show v - p = toEuclid (WithLp.ofLp v - WithLp.ofLp p) by ext t; rfl,
              areaForm_toEuclid, areaForm_toEuclid, finTwoDet_apply, finTwoDet_apply]
            simp only [Pi.sub_apply]
            ring
          rw [heq]; exact hpos
        · exact absurd rfl hki
        · exact absurd h12.symm hkn'
        · exact absurd h20.symm hkn'
        · change 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (p - v) (u - v)
          have heq : EuclideanGeometry.stdPlaneOrientation.areaForm (p - v) (u - v) =
              EuclideanGeometry.stdPlaneOrientation.areaForm (u - p) (v - p) := by
            rw [show p - v = toEuclid (WithLp.ofLp p - WithLp.ofLp v) by ext t; rfl,
              show u - v = toEuclid (WithLp.ofLp u - WithLp.ofLp v) by ext t; rfl,
              show u - p = toEuclid (WithLp.ofLp u - WithLp.ofLp p) by ext t; rfl,
              show v - p = toEuclid (WithLp.ofLp v - WithLp.ofLp p) by ext t; rfl,
              areaForm_toEuclid, areaForm_toEuclid, finTwoDet_apply, finTwoDet_apply]
            simp only [Pi.sub_apply]
            ring
          rw [heq]; exact hpos
        · exact absurd rfl hki
      rw [← hpoly_hull, hconv.measureReal_hull_eq_signedArea, Polygon.signedArea_three,
        vsub_eq_sub, vsub_eq_sub]
      change 2 * (2⁻¹ * EuclideanGeometry.stdPlaneOrientation.areaForm (u - p) (v - p)) = _
      ring
    rcases lt_or_gt_of_ne hdetR_ne with hneg | hpos
    · rw [← harea_eq] at hneg
      have hswap := EuclideanGeometry.stdPlaneOrientation.areaForm_swap (q - p) (r - p)
      have hpos' : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (r - p) (q - p) := by
        linarith
      have hset : ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) = {p, r, q} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hneg' : ((finTwoDet (b - a) (c - a) : ℚ) : ℝ) < 0 := harea_eq ▸ hneg
      rw [hset, htri_vol r q hpos', Rat.cast_abs, abs_of_neg hneg']
      linarith
    · rw [← harea_eq] at hpos
      rw [htri_vol q r hpos, harea_eq, Rat.cast_abs, abs_of_pos (harea_eq ▸ hpos)]

end TriangleGeometry

/-! ### 2. Euclidean cone sail `sail_σ`, complement `∇_σ \ sail_σ`, and volume identities -/

section SailAndComplement

/-- The minimal cone sail `sail_σ = ∇_σ \ conv((∇_σ \ {0}) ∩ ℤ²)` in `EuclideanSpace ℝ (Fin 2)`
(Section 2.1). -/
noncomputable def coneSailSet (u₁ u₂ : Fin 2 → ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  coneTriangleSet u₁ u₂ \
    convexHull ℝ {x ∈ coneTriangleSet u₁ u₂ |
      x ≠ 0 ∧ x ∈ Set.range (AlgebraicGeometry.intToEuclidean 2)}

theorem coneSailSet_def (u₁ u₂ : Fin 2 → ℤ) :
    coneSailSet u₁ u₂ = coneTriangleSet u₁ u₂ \
      convexHull ℝ {x ∈ coneTriangleSet u₁ u₂ |
        x ≠ 0 ∧ x ∈ Set.range (AlgebraicGeometry.intToEuclidean 2)} := rfl

/-- The complementary polytope `∇_σ \ sail_σ = conv((∇_σ \ {0}) ∩ ℤ²)` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coneComplementSet (u₁ u₂ : Fin 2 → ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  coneTriangleSet u₁ u₂ \ coneSailSet u₁ u₂

theorem coneComplementSet_def (u₁ u₂ : Fin 2 → ℤ) :
    coneComplementSet u₁ u₂ = coneTriangleSet u₁ u₂ \ coneSailSet u₁ u₂ := rfl

theorem coneComplementSet_eq_hull_nonzero_lattice (u₁ u₂ : Fin 2 → ℤ) :
    coneComplementSet u₁ u₂ =
      convexHull ℝ {x ∈ coneTriangleSet u₁ u₂ |
        x ≠ 0 ∧ x ∈ Set.range (AlgebraicGeometry.intToEuclidean 2)} := by
  let L := {x ∈ coneTriangleSet u₁ u₂ |
    x ≠ 0 ∧ x ∈ Set.range (AlgebraicGeometry.intToEuclidean 2)}
  have hsub : convexHull ℝ L ⊆ coneTriangleSet u₁ u₂ :=
    convexHull_min (fun _ hx ↦ hx.1) (convex_convexHull ℝ _)
  ext x
  simp only [coneComplementSet_def, coneSailSet_def, Set.mem_sdiff]
  constructor
  · rintro ⟨hxT, hnot⟩
    by_contra hxL
    exact hnot ⟨hxT, hxL⟩
  · intro hxL
    exact ⟨hsub hxL, fun h ↦ h.2 hxL⟩

/-- Helper: every sail point `toEuclid (intCastVec (S.pts i))` lies in `coneTriangleSet u₁ u₂`. -/
theorem ConeSail.toEuclid_pts_mem_coneTriangleSet {u₁ u₂ : Fin 2 → ℤ}
    (S : ConeSail u₁ u₂) (i : Fin (S.k + 1)) :
    toEuclid (intCastVec (S.pts i)) ∈ coneTriangleSet u₁ u₂ := by
  rw [mem_coneTriangleSet_iff S.det_pos]
  change 0 ≤ finTwoDet (intCastVec (S.pts i)) (intCastVec u₂) ∧
    0 ≤ finTwoDet (intCastVec u₁) (intCastVec (S.pts i)) ∧
    finTwoDet (intCastVec (S.pts i)) (intCastVec u₂) +
      finTwoDet (intCastVec u₁) (intCastVec (S.pts i)) ≤
    finTwoDet (intCastVec u₁) (intCastVec u₂)
  rw [finTwoDet_intCastVec, finTwoDet_intCastVec, finTwoDet_intCastVec]
  refine ⟨?_, ?_, by exact_mod_cast S.pts_in_triangle i⟩
  · by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, S.pts_zero, finTwoDet_self, Int.cast_zero]
    · have hp := S.det_pts_pos (i := 0) (j := i.1) (by omega) (by omega)
      rw [S.pts_zero] at hp
      have hidx : (⟨i.1, by omega⟩ : Fin (S.k + 1)) = i := Fin.ext rfl
      rw [hidx] at hp
      exact Int.cast_nonneg_iff.mpr (by omega)
  · by_cases hik : i.1 = S.k
    · have hi : i = ⟨S.k, by omega⟩ := Fin.ext hik
      rw [hi, S.pts_last, finTwoDet_self, Int.cast_zero]
    · have hp := S.det_pts_pos (i := i.1) (j := S.k) (by omega) le_rfl
      rw [S.pts_last] at hp
      have hidx : (⟨i.1, by omega⟩ : Fin (S.k + 1)) = i := Fin.ext rfl
      rw [hidx] at hp
      exact Int.cast_nonneg_iff.mpr (by omega)

/-- Every point `y ∈ coneTriangleSet u₁ u₂` of the form `y = a • pts (j + 1) + b • pts j` with
`a, b ≥ 0` and `1 ≤ a + b` belongs to `convexHull ℝ (range (toEuclid ∘ intCastVec ∘ S.pts))`. -/
private lemma ConeSail.mem_hull_pts_of_sector_ge_one {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂)
    {y : EuclideanSpace ℝ (Fin 2)} (hy_tri : y ∈ coneTriangleSet u₁ u₂)
    {j : ℕ} (hj : j < S.k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 ≤ a + b)
    (hy_eq : y = a • toEuclid (intCastVec (S.pts ⟨j + 1, by omega⟩)) +
      b • toEuclid (intCastVec (S.pts ⟨j, by omega⟩))) :
    y ∈ convexHull ℝ (Set.range fun i : Fin (S.k + 1) ↦ toEuclid (intCastVec (S.pts i))) := by
  let P_pts := Set.range fun i : Fin (S.k + 1) ↦ toEuclid (intCastVec (S.pts i))
  have hpts_mem (i : Fin (S.k + 1)) : toEuclid (intCastVec (S.pts i)) ∈ convexHull ℝ P_pts :=
    subset_convexHull ℝ P_pts ⟨i, rfl⟩
  let t : ℝ := a + b
  have ht_pos : 0 < t := by linarith
  let p : EuclideanSpace ℝ (Fin 2) :=
    (a / t) • toEuclid (intCastVec (S.pts ⟨j + 1, by omega⟩)) +
      (b / t) • toEuclid (intCastVec (S.pts ⟨j, by omega⟩))
  have hp_mem : p ∈ convexHull ℝ P_pts :=
    (convex_convexHull ℝ P_pts) (hpts_mem ⟨j + 1, by omega⟩) (hpts_mem ⟨j, by omega⟩)
      (div_nonneg ha ht_pos.le) (div_nonneg hb ht_pos.le)
      (by rw [← add_div, div_self ht_pos.ne'])
  have hy_tp : y = t • p := by
    ext k
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) hy_eq
    simp only [p, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
    rw [hk]; field_simp [ht_pos.ne']
  rcases eq_or_lt_of_le hab with hab1 | hab_gt1
  · have ht1 : t = 1 := hab1.symm
    rwa [hy_tp, ht1, one_smul]
  · obtain ⟨h1, h2, hsum⟩ := (mem_coneTriangleSet_iff S.det_pos).mp hy_tri
    let V : ℝ := ((finTwoDet u₁ u₂ : ℤ) : ℝ)
    have hV_pos : 0 < V := Int.cast_pos.mpr S.det_pos
    let c1 : ℝ := finTwoDet (WithLp.ofLp y) (intCastVec u₂) / V
    let c2 : ℝ := finTwoDet (intCastVec u₁) (WithLp.ofLp y) / V
    have hc1 : 0 ≤ c1 := div_nonneg h1 hV_pos.le
    have hc2 : 0 ≤ c2 := div_nonneg h2 hV_pos.le
    have hc_sum_le : c1 + c2 ≤ 1 := by
      rw [← add_div, div_le_one hV_pos]
      simpa [V, finTwoDet_intCastVec] using hsum
    have hy_u : y = c1 • toEuclid (intCastVec u₁) + c2 • toEuclid (intCastVec u₂) := by
      have hcr := finTwoDet_smul_eq (intCastVec u₁) (intCastVec u₂) (WithLp.ofLp y)
      rw [finTwoDet_intCastVec] at hcr
      ext k
      have hk := congrFun hcr k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      simp only [c1, c2, V, PiLp.add_apply, PiLp.smul_apply, toEuclid_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hV_pos.ne']
      linarith
    let s : ℝ := c1 + c2
    have hy_ne0 : y ≠ 0 := by
      intro h0
      rw [h0] at hy_tp
      have hp0 : p = 0 := by
        rcases smul_eq_zero.mp hy_tp.symm with ht0 | hp0
        · exact absurd ht0 ht_pos.ne'
        · exact hp0
      have hdet_p := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦
        finTwoDet (WithLp.ofLp z) (intCastVec (S.pts ⟨j, by omega⟩))) hp0
      simp only [p, WithLp.ofLp_add, WithLp.ofLp_smul,
        finTwoDet_add_left, finTwoDet_smul_left] at hdet_p
      have hd1 : finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩))
          (intCastVec (S.pts ⟨j, by omega⟩)) = 1 := by
        have hu : finTwoDet (S.pts ⟨j + 1, by omega⟩) (S.pts ⟨j, by omega⟩) = 1 :=
          S.unimodular ⟨j, hj⟩
        rw [finTwoDet_intCastVec, hu, Int.cast_one]
      have hd2 : finTwoDet (intCastVec (S.pts ⟨j, by omega⟩))
          (intCastVec (S.pts ⟨j, by omega⟩)) = 0 := finTwoDet_self _
      change a / t * finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩))
            (intCastVec (S.pts ⟨j, by omega⟩)) +
          b / t * finTwoDet (intCastVec (S.pts ⟨j, by omega⟩))
            (intCastVec (S.pts ⟨j, by omega⟩)) =
        finTwoDet (WithLp.ofLp 0) (intCastVec (S.pts ⟨j, by omega⟩)) at hdet_p
      rw [hd1, hd2, mul_one, mul_zero, add_zero, WithLp.ofLp_zero, finTwoDet_zero_left] at hdet_p
      have ha0 : a = 0 := (div_eq_zero_iff.mp hdet_p).resolve_right ht_pos.ne'
      have hb0 : b = 0 := by
        have hdet_p2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦
          finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩)) (WithLp.ofLp z)) hp0
        simp only [p, WithLp.ofLp_add, WithLp.ofLp_smul,
          finTwoDet_add_right, finTwoDet_smul_right] at hdet_p2
        change a / t * finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩))
              (intCastVec (S.pts ⟨j + 1, by omega⟩)) +
            b / t * finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩))
              (intCastVec (S.pts ⟨j, by omega⟩)) =
          finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩)) (WithLp.ofLp 0) at hdet_p2
        rw [finTwoDet_self, mul_zero, zero_add, hd1, mul_one,
          WithLp.ofLp_zero, finTwoDet_zero_right] at hdet_p2
        exact (div_eq_zero_iff.mp hdet_p2).resolve_right ht_pos.ne'
      linarith
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le (add_nonneg hc1 hc2) with hs0 | hs_pos
      · exfalso; apply hy_ne0; rw [hy_u]
        have hc10 : c1 = 0 := by linarith
        have hc20 : c2 = 0 := by linarith
        rw [hc10, hc20, zero_smul, zero_smul, add_zero]
      · exact hs_pos
    let q : EuclideanSpace ℝ (Fin 2) :=
      (c1 / s) • toEuclid (intCastVec u₁) + (c2 / s) • toEuclid (intCastVec u₂)
    have hq_mem : q ∈ convexHull ℝ P_pts := by
      have hu1_mem : toEuclid (intCastVec u₁) ∈ convexHull ℝ P_pts := by
        rw [← S.pts_last]; exact hpts_mem ⟨S.k, by omega⟩
      have hu2_mem : toEuclid (intCastVec u₂) ∈ convexHull ℝ P_pts := by
        rw [← S.pts_zero]; exact hpts_mem ⟨0, by omega⟩
      exact (convex_convexHull ℝ P_pts) hu1_mem hu2_mem (div_nonneg hc1 hs_pos.le)
        (div_nonneg hc2 hs_pos.le) (by rw [← add_div, div_self hs_pos.ne'])
    have hy_sq : y = s • q := by
      ext k
      have hk := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) hy_u
      simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
      rw [hk, mul_add, ← mul_assoc, ← mul_assoc,
        mul_div_cancel₀ _ hs_pos.ne', mul_div_cancel₀ _ hs_pos.ne']
    have hts : 0 < t - s := by linarith
    let w1 : ℝ := (t - 1) * s / (t - s)
    let w2 : ℝ := (1 - s) * t / (t - s)
    have hw1 : 0 ≤ w1 := div_nonneg (mul_nonneg (by linarith) hs_pos.le) hts.le
    have hw2 : 0 ≤ w2 := div_nonneg (mul_nonneg (by linarith) ht_pos.le) hts.le
    have hw12 : w1 + w2 = 1 := by
      dsimp only [w1, w2]; rw [← add_div, div_eq_one_iff_eq hts.ne']; ring
    have hy_comb : y = w1 • q + w2 • p := by
      calc y = ((t - 1) / (t - s)) • (s • q) + ((1 - s) / (t - s)) • (t • p) := by
            rw [← hy_sq, ← hy_tp, ← add_smul]
            have : (t - 1) / (t - s) + (1 - s) / (t - s) = 1 := by
              rw [← add_div, div_eq_one_iff_eq hts.ne']; ring
            rw [this, one_smul]
        _ = w1 • q + w2 • p := by
            rw [smul_smul, smul_smul]
            congr 1 <;> congr 1 <;> dsimp only [w1, w2] <;> ring
    rw [hy_comb]
    exact (convex_convexHull ℝ P_pts) hq_mem hp_mem hw1 hw2 hw12

/-- Exact equality `∇_σ \ sail_σ = conv(pts 0, ..., pts k)` for every minimal sail
`S : ConeSail u₁ u₂`. -/
theorem coneComplementSet_eq_hull_pts {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) :
    coneComplementSet u₁ u₂ =
      convexHull ℝ (Set.range fun i : Fin (S.k + 1) ↦ toEuclid (intCastVec (S.pts i))) := by
  rw [coneComplementSet_eq_hull_nonzero_lattice]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x ⟨hx_tri, hx_ne0, ⟨n, rfl⟩⟩
    rw [← toEuclid_intCastVec_eq_intToEuclidean] at hx_tri hx_ne0 ⊢
    have hn_ne0 : n ≠ 0 := by
      intro h0; apply hx_ne0; rw [h0, map_zero, toEuclid_zero]
    obtain ⟨h1R, h2R, _⟩ := (mem_coneTriangleSet_iff S.det_pos).mp hx_tri
    change 0 ≤ finTwoDet (intCastVec n) (intCastVec u₂) at h1R
    change 0 ≤ finTwoDet (intCastVec u₁) (intCastVec n) at h2R
    rw [finTwoDet_intCastVec] at h1R h2R
    have h1 : 0 ≤ finTwoDet n u₂ := by exact_mod_cast h1R
    have h2 : 0 ≤ finTwoDet u₁ n := by exact_mod_cast h2R
    -- Locate the unimodular sector `cone(pts (j + 1), pts j)` containing `n`
    have hex_sec : ∃ j : ℕ, ∃ hj : j < S.k,
        0 ≤ finTwoDet n (S.pts ⟨j, by omega⟩) ∧
        0 ≤ finTwoDet (S.pts ⟨j + 1, by omega⟩) n := by
      suffices ∀ d : ℕ, (hd : d + 1 ≤ S.k) →
          0 ≤ finTwoDet (S.pts ⟨d + 1, by omega⟩) n →
          ∃ j : ℕ, ∃ hj : j < d + 1,
            0 ≤ finTwoDet n (S.pts ⟨j, by omega⟩) ∧
            0 ≤ finTwoDet (S.pts ⟨j + 1, by omega⟩) n by
        have hk : S.k - 1 + 1 = S.k := by have := S.hk; omega
        have hlast : 0 ≤ finTwoDet (S.pts ⟨S.k - 1 + 1, by omega⟩) n := by
          have hidx : (⟨S.k - 1 + 1, by omega⟩ : Fin (S.k + 1)) = ⟨S.k, by omega⟩ := by
            ext; simp; omega
          rw [hidx, S.pts_last]; exact h2
        obtain ⟨j, hj, ha, hb⟩ := this (S.k - 1) (by omega) hlast
        exact ⟨j, by omega, ha, hb⟩
      intro d
      induction d with
      | zero =>
        intro hd hle
        refine ⟨0, Nat.zero_lt_one, ?_, hle⟩
        rw [S.pts_zero]; exact h1
      | succ d ih =>
        intro hd hle
        by_cases hmid : 0 ≤ finTwoDet n (S.pts ⟨d + 1, by omega⟩)
        · exact ⟨d + 1, by omega, hmid, hle⟩
        · push Not at hmid
          have hmid' : 0 ≤ finTwoDet (S.pts ⟨d + 1, by omega⟩) n := by
            rw [finTwoDet_swap]; linarith
          obtain ⟨j, hj, ha, hb⟩ := ih (by omega) hmid'
          exact ⟨j, by omega, ha, hb⟩
    obtain ⟨j, hj, haZ, hbZ⟩ := hex_sec
    have hn_comb : n = finTwoDet n (S.pts ⟨j, by omega⟩) • S.pts ⟨j + 1, by omega⟩ +
        finTwoDet (S.pts ⟨j + 1, by omega⟩) n • S.pts ⟨j, by omega⟩ := by
      have hcr := finTwoDet_smul_eq (S.pts ⟨j + 1, by omega⟩) (S.pts ⟨j, by omega⟩) n
      have hu : finTwoDet (S.pts ⟨j + 1, by omega⟩) (S.pts ⟨j, by omega⟩) = 1 :=
        S.unimodular ⟨j, hj⟩
      rw [hu, one_smul] at hcr
      exact hcr
    have habZ_ge1 : 1 ≤ finTwoDet n (S.pts ⟨j, by omega⟩) +
        finTwoDet (S.pts ⟨j + 1, by omega⟩) n := by
      by_contra hlt
      have ha0 : finTwoDet n (S.pts ⟨j, by omega⟩) = 0 := by omega
      have hb0 : finTwoDet (S.pts ⟨j + 1, by omega⟩) n = 0 := by omega
      rw [ha0, hb0, zero_smul, zero_smul, add_zero] at hn_comb
      exact hn_ne0 hn_comb
    have hy_eq : toEuclid (intCastVec n) =
        ((finTwoDet n (S.pts ⟨j, by omega⟩) : ℤ) : ℝ) •
          toEuclid (intCastVec (S.pts ⟨j + 1, by omega⟩)) +
        ((finTwoDet (S.pts ⟨j + 1, by omega⟩) n : ℤ) : ℝ) •
          toEuclid (intCastVec (S.pts ⟨j, by omega⟩)) := by
      ext k
      have hk := congrArg (fun v : Fin 2 → ℤ ↦ (v k : ℝ)) hn_comb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        PiLp.add_apply, PiLp.smul_apply, toEuclid_apply, intCastVec_apply] at hk ⊢
      exact hk
    exact S.mem_hull_pts_of_sector_ge_one hx_tri hj (Int.cast_nonneg_iff.mpr haZ)
      (Int.cast_nonneg_iff.mpr hbZ) (by exact_mod_cast habZ_ge1) hy_eq
  · refine convexHull_mono ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨S.toEuclid_pts_mem_coneTriangleSet i, ?_,
      ⟨S.pts i, (toEuclid_intCastVec_eq_intToEuclidean (S.pts i)).symm⟩⟩
    intro h0
    have hpts_ne : S.pts i ≠ 0 := by
      by_cases hi0 : i.1 = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi, S.pts_zero]
        intro hu20
        have := S.det_pos
        rw [hu20, finTwoDet_zero_right] at this
        omega
      · have hp := S.det_pts_pos (i := 0) (j := i.1) (by omega) (by omega)
        have hidx : (⟨i.1, by omega⟩ : Fin (S.k + 1)) = i := Fin.ext rfl
        rw [hidx] at hp
        intro hpi0
        rw [hpi0, finTwoDet_zero_left] at hp
        omega
    apply hpts_ne
    ext k
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) h0
    simp only [toEuclid_apply, intCastVec_apply, PiLp.zero_apply, Int.cast_eq_zero] at hk ⊢
    exact hk

/-- Supporting inequality along every sail edge: for every `j < S.k` and every
`z ∈ coneComplementSet u₁ u₂`,
`1 ≤ finTwoDet z.ofLp (S.pts j) + finTwoDet (S.pts (j + 1)) z.ofLp`. -/
theorem ConeSail.one_le_edgeFunctional_of_mem_coneComplementSet {u₁ u₂ : Fin 2 → ℤ}
    (S : ConeSail u₁ u₂) {j : ℕ} (hj : j < S.k)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ coneComplementSet u₁ u₂) :
    (1 : ℝ) ≤ finTwoDet (WithLp.ofLp z) (intCastVec (S.pts ⟨j, by omega⟩)) +
      finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩)) (WithLp.ofLp z) := by
  rw [coneComplementSet_eq_hull_pts S] at hz
  have hdet_sub_left : ∀ a b c : Fin 2 → ℤ,
      finTwoDet (a - b) c = finTwoDet a c - finTwoDet b c := by
    intro a b c
    rw [finTwoDet_apply, finTwoDet_apply, finTwoDet_apply]
    simp only [Pi.sub_apply]; ring
  have hdet_sub_right : ∀ a b c : Fin 2 → ℤ,
      finTwoDet a (b - c) = finTwoDet a b - finTwoDet a c := by
    intro a b c
    rw [finTwoDet_apply, finTwoDet_apply, finTwoDet_apply]
    simp only [Pi.sub_apply]; ring
  let g : Fin (S.k + 1) → ℤ := fun t ↦
    finTwoDet (S.pts ⟨j + 1, by omega⟩ - S.pts ⟨j, by omega⟩) (S.pts t - S.pts ⟨j, by omega⟩)
  have hg_base : g ⟨j, by omega⟩ = 0 := by dsimp only [g]; rw [sub_self, finTwoDet_zero_right]
  have hg_next : g ⟨j + 1, by omega⟩ = 0 := by dsimp only [g]; exact finTwoDet_self _
  have hv_base : finTwoDet (S.pts ⟨j + 1, by omega⟩ - S.pts ⟨j, by omega⟩)
      (S.pts ⟨j, by omega⟩) = 1 := by
    rw [hdet_sub_left, finTwoDet_self, sub_zero]; exact S.unimodular ⟨j, hj⟩
  have hg_step_right : ∀ d : ℕ, (hd : j + d + 2 ≤ S.k) →
      0 ≤ g ⟨j + d + 1, by omega⟩ ∧
      g ⟨j + d + 1, by omega⟩ ≤ g ⟨j + d + 2, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      have h0 : g ⟨j + 0 + 1, by omega⟩ = 0 := hg_next
      have hc := S.convex j hd
      have hu12 : finTwoDet (S.pts ⟨j + 2, by omega⟩) (S.pts ⟨j + 1, by omega⟩) = 1 :=
        S.unimodular ⟨j + 1, by omega⟩
      have hg2 : 0 ≤ g ⟨j + 0 + 2, by omega⟩ := by
        have h02 : (⟨j + 0 + 2, by omega⟩ : Fin (S.k + 1)) = ⟨j + 2, by omega⟩ := rfl
        have hswap1 : finTwoDet (S.pts ⟨j + 1, by omega⟩) (S.pts ⟨j + 2, by omega⟩) = -1 := by
          rw [finTwoDet_swap, hu12]
        have hswap2 : finTwoDet (S.pts ⟨j, by omega⟩) (S.pts ⟨j + 2, by omega⟩) =
            -finTwoDet (S.pts ⟨j + 2, by omega⟩) (S.pts ⟨j, by omega⟩) :=
          finTwoDet_swap _ _
        rw [h02]
        dsimp only [g]
        rw [hdet_sub_right, hdet_sub_left, hv_base, hswap1, hswap2]
        omega
      exact ⟨by omega, by omega⟩
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hrel := S.interior_relation (i := j + d + 1) (by omega)
      set lam := finTwoDet (S.pts ⟨j + d + 1 + 2, by omega⟩) (S.pts ⟨j + d + 1, by omega⟩)
      have hlam : 2 ≤ lam := S.convex (j + d + 1) (by omega)
      have hdet := congrArg
        (fun w ↦ finTwoDet (S.pts ⟨j + 1, by omega⟩ - S.pts ⟨j, by omega⟩) w) hrel
      rw [finTwoDet_add_right, finTwoDet_smul_right] at hdet
      have ha1 : (⟨j + d + 1 + 1, by omega⟩ : Fin (S.k + 1)) = ⟨j + d + 2, by omega⟩ := by
        ext; simp
      have ha2 : (⟨j + d + 1 + 2, by omega⟩ : Fin (S.k + 1)) = ⟨j + d + 3, by omega⟩ := by
        ext; simp
      rw [ha1, ha2] at hdet
      have h1 : g ⟨j + d + 1, by omega⟩ =
          finTwoDet (S.pts ⟨j + 1, by omega⟩ - S.pts ⟨j, by omega⟩)
            (S.pts ⟨j + d + 1, by omega⟩) - 1 := by
        dsimp only [g]; rw [hdet_sub_right, hv_base]
      have h2 : g ⟨j + d + 2, by omega⟩ =
          finTwoDet (S.pts ⟨j + 1, by omega⟩ - S.pts ⟨j, by omega⟩)
            (S.pts ⟨j + d + 2, by omega⟩) - 1 := by
        dsimp only [g]; rw [hdet_sub_right, hv_base]
      have h3 : g ⟨j + d + 3, by omega⟩ =
          finTwoDet (S.pts ⟨j + 1, by omega⟩ - S.pts ⟨j, by omega⟩)
            (S.pts ⟨j + d + 3, by omega⟩) - 1 := by
        dsimp only [g]; rw [hdet_sub_right, hv_base]
      have hg_rec : g ⟨j + d + 3, by omega⟩ + g ⟨j + d + 1, by omega⟩ =
          lam * g ⟨j + d + 2, by omega⟩ + (lam - 2) := by
        rw [h1, h2, h3]; linear_combination hdet
      have hg2_nn := hprev.1
      have hg12_le := hprev.2
      have hmul : 2 * g ⟨j + d + 2, by omega⟩ ≤ lam * g ⟨j + d + 2, by omega⟩ := by nlinarith
      have hnn : 0 ≤ g ⟨j + (d + 1) + 1, by omega⟩ := hprev.2.trans' hprev.1
      have hle : g ⟨j + (d + 1) + 1, by omega⟩ ≤ g ⟨j + (d + 1) + 2, by omega⟩ := by
        change g ⟨j + d + 2, by omega⟩ ≤ g ⟨j + d + 3, by omega⟩
        omega
      exact ⟨hnn, hle⟩
  have hg_step_left : ∀ d : ℕ, (hd : d + 1 ≤ j) →
      0 ≤ g ⟨j - d, by omega⟩ ∧ g ⟨j - d, by omega⟩ ≤ g ⟨j - (d + 1), by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      have h0 : g ⟨j - 0, by omega⟩ = 0 := by simpa using hg_base
      have hc := S.convex (j - 1) (by omega)
      have hidx1 : (⟨j - 1 + 2, by omega⟩ : Fin (S.k + 1)) = ⟨j + 1, by omega⟩ := by
        ext; simp; omega
      rw [hidx1] at hc
      have hu01 : finTwoDet (S.pts ⟨j, by omega⟩) (S.pts ⟨j - 1, by omega⟩) = 1 := by
        have h := S.unimodular ⟨j - 1, by omega⟩
        have hs : (⟨j - 1, by omega⟩ : Fin S.k).succ = ⟨j, by omega⟩ := by ext; simp; omega
        have hc' : (⟨j - 1, by omega⟩ : Fin S.k).castSucc = ⟨j - 1, by omega⟩ := rfl
        rwa [hs, hc'] at h
      have hg1 : 0 ≤ g ⟨j - 1, by omega⟩ := by
        dsimp only [g]
        rw [hdet_sub_right, hdet_sub_left, hv_base, hu01]
        omega
      have hidx0 : (⟨j - (0 + 1), by omega⟩ : Fin (S.k + 1)) = ⟨j - 1, by omega⟩ := rfl
      rw [hidx0]
      exact ⟨by omega, by omega⟩
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hrel := S.interior_relation (i := j - (d + 2)) (by omega)
      set lam := finTwoDet (S.pts ⟨j - (d + 2) + 2, by omega⟩) (S.pts ⟨j - (d + 2), by omega⟩)
      have hlam : 2 ≤ lam := S.convex (j - (d + 2)) (by omega)
      have hdet := congrArg
        (fun w ↦ finTwoDet (S.pts ⟨j + 1, by omega⟩ - S.pts ⟨j, by omega⟩) w) hrel
      rw [finTwoDet_add_right, finTwoDet_smul_right] at hdet
      have ha1 : (⟨j - (d + 2) + 1, by omega⟩ : Fin (S.k + 1)) = ⟨j - (d + 1), by omega⟩ := by
        ext; simp; omega
      have ha2 : (⟨j - (d + 2) + 2, by omega⟩ : Fin (S.k + 1)) = ⟨j - d, by omega⟩ := by
        ext; simp; omega
      rw [ha1, ha2] at hdet
      have h1 : g ⟨j - (d + 2), by omega⟩ =
          finTwoDet (S.pts ⟨j + 1, by omega⟩ - S.pts ⟨j, by omega⟩)
            (S.pts ⟨j - (d + 2), by omega⟩) - 1 := by
        dsimp only [g]; rw [hdet_sub_right, hv_base]
      have h2 : g ⟨j - (d + 1), by omega⟩ =
          finTwoDet (S.pts ⟨j + 1, by omega⟩ - S.pts ⟨j, by omega⟩)
            (S.pts ⟨j - (d + 1), by omega⟩) - 1 := by
        dsimp only [g]; rw [hdet_sub_right, hv_base]
      have h3 : g ⟨j - d, by omega⟩ =
          finTwoDet (S.pts ⟨j + 1, by omega⟩ - S.pts ⟨j, by omega⟩)
            (S.pts ⟨j - d, by omega⟩) - 1 := by
        dsimp only [g]; rw [hdet_sub_right, hv_base]
      have hg_rec : g ⟨j - d, by omega⟩ + g ⟨j - (d + 2), by omega⟩ =
          lam * g ⟨j - (d + 1), by omega⟩ + (lam - 2) := by
        rw [h1, h2, h3]; linear_combination hdet
      have hg2_nn := hprev.1
      have hg12_le := hprev.2
      have hmul : 2 * g ⟨j - (d + 1), by omega⟩ ≤ lam * g ⟨j - (d + 1), by omega⟩ := by nlinarith
      have hnn : 0 ≤ g ⟨j - (d + 1), by omega⟩ := by omega
      have hle : g ⟨j - (d + 1), by omega⟩ ≤ g ⟨j - (d + 1 + 1), by omega⟩ := by
        convert (show g ⟨j - (d + 1), by omega⟩ ≤ g ⟨j - (d + 2), by omega⟩ by omega) using 2
      exact ⟨hnn, hle⟩
  have hg_nonneg : ∀ t : Fin (S.k + 1), 0 ≤ g t := by
    intro t
    by_cases htj : t.1 ≤ j
    · have hleft_all : ∀ d : ℕ, (hd : d ≤ j) → 0 ≤ g ⟨j - d, by omega⟩ := by
        intro d hd
        cases d with
        | zero => simpa using hg_base.ge
        | succ d => exact (hg_step_left d hd).1.trans (hg_step_left d hd).2
      have hsub : j - (j - t.1) = t.1 := Nat.sub_sub_self htj
      have ht_eq : t = ⟨j - (j - t.1), by rw [hsub]; exact t.2⟩ := Fin.ext hsub.symm
      rw [ht_eq]
      exact hleft_all (j - t.1) (Nat.sub_le j t.1)
    · by_cases htj1 : t.1 = j + 1
      · have ht_eq : t = ⟨j + 1, by omega⟩ := Fin.ext htj1
        rw [ht_eq]; exact hg_next.ge
      · obtain ⟨d, hd⟩ : ∃ d, t.1 = j + d + 2 := ⟨t.1 - j - 2, by omega⟩
        have ht_eq : t = ⟨j + d + 2, by omega⟩ := Fin.ext hd
        rw [ht_eq]
        exact (hg_step_right d (by omega)).2.trans' (hg_step_right d (by omega)).1
  have hsub : convexHull ℝ (Set.range fun i : Fin (S.k + 1) ↦ toEuclid (intCastVec (S.pts i))) ⊆
      {w : EuclideanSpace ℝ (Fin 2) |
        (1 : ℝ) ≤ finTwoDet (WithLp.ofLp w) (intCastVec (S.pts ⟨j, by omega⟩)) +
          finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩)) (WithLp.ofLp w)} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨t, rfl⟩
      rw [Set.mem_ofPred_eq]
      change (1 : ℝ) ≤ finTwoDet (intCastVec (S.pts t)) (intCastVec (S.pts ⟨j, by omega⟩)) +
        finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩)) (intCastVec (S.pts t))
      rw [finTwoDet_intCastVec, finTwoDet_intCastVec]
      have hid : finTwoDet (S.pts t) (S.pts ⟨j, by omega⟩) +
          finTwoDet (S.pts ⟨j + 1, by omega⟩) (S.pts t) = 1 + g t := by
        dsimp only [g]
        rw [finTwoDet_apply, finTwoDet_apply, finTwoDet_apply]
        simp only [Pi.sub_apply]
        have hu := S.unimodular ⟨j, hj⟩
        have hs : (⟨j, hj⟩ : Fin S.k).succ = ⟨j + 1, by omega⟩ := rfl
        have hc : (⟨j, hj⟩ : Fin S.k).castSucc = ⟨j, by omega⟩ := rfl
        rw [hs, hc, finTwoDet_apply] at hu
        linarith
      have hgt := hg_nonneg t
      exact_mod_cast (show (1 : ℤ) ≤ finTwoDet (S.pts t) (S.pts ⟨j, by omega⟩) +
        finTwoDet (S.pts ⟨j + 1, by omega⟩) (S.pts t) by omega)
    · intro a ha b hb s t hs ht hst
      rw [Set.mem_ofPred_eq] at ha hb ⊢
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
        finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_smul_left,
        finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_smul_right]
      nlinarith
  exact hsub hz

/-- **Uniqueness of minimal Hirzebruch--Jung sails**: any two `ConeSail u₁ u₂` are equal. -/
instance ConeSail.instSubsingleton (u₁ u₂ : Fin 2 → ℤ) : Subsingleton (ConeSail u₁ u₂) where
  allEq S₁ S₂ := by
    have hpts_eq : ∀ d : ℕ, ∀ (h1 : d ≤ S₁.k) (h2 : d ≤ S₂.k),
        S₁.pts ⟨d, by omega⟩ = S₂.pts ⟨d, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _ _; rw [S₁.pts_zero, S₂.pts_zero]
      | succ d ih =>
        intro h1 h2
        have hp : S₁.pts ⟨d, by omega⟩ = S₂.pts ⟨d, by omega⟩ := ih (by omega) (by omega)
        set p := S₁.pts ⟨d, by omega⟩
        set q₁ := S₁.pts ⟨d + 1, by omega⟩
        set q₂ := S₂.pts ⟨d + 1, by omega⟩
        have hu1 : finTwoDet q₁ p = 1 := S₁.unimodular ⟨d, by omega⟩
        have hu2 : finTwoDet q₂ p = 1 := by
          have h := S₂.unimodular ⟨d, by omega⟩
          change finTwoDet q₂ (S₂.pts ⟨d, by omega⟩) = 1 at h
          rwa [← hp] at h
        have hdet_diff : finTwoDet (q₂ - q₁) p = 0 := by
          rw [finTwoDet_apply] at hu1 hu2 ⊢
          simp only [Pi.sub_apply]
          linarith
        have hcr := finTwoDet_smul_eq q₁ p (q₂ - q₁)
        rw [hu1, one_smul, hdet_diff, zero_smul, zero_add] at hcr
        set m := finTwoDet q₁ (q₂ - q₁)
        have hq2_in : toEuclid (intCastVec q₂) ∈ coneComplementSet u₁ u₂ := by
          rw [coneComplementSet_eq_hull_pts S₂]
          exact subset_convexHull ℝ _ ⟨⟨d + 1, by omega⟩, rfl⟩
        have hq1_in : toEuclid (intCastVec q₁) ∈ coneComplementSet u₁ u₂ := by
          rw [coneComplementSet_eq_hull_pts S₁]
          exact subset_convexHull ℝ _ ⟨⟨d + 1, by omega⟩, rfl⟩
        have hge1 := S₁.one_le_edgeFunctional_of_mem_coneComplementSet (j := d) (by omega) hq2_in
        have hge2 := S₂.one_le_edgeFunctional_of_mem_coneComplementSet (j := d) (by omega) hq1_in
        have hq2_eq : q₂ = q₁ + m • p := by
          ext k
          have hk := congrFun hcr k
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          omega
        have hm_ge0 : 0 ≤ m := by
          change (1 : ℝ) ≤ finTwoDet (intCastVec q₂) (intCastVec p) +
            finTwoDet (intCastVec q₁) (intCastVec q₂) at hge1
          rw [finTwoDet_intCastVec, finTwoDet_intCastVec, hq2_eq, finTwoDet_add_left,
            finTwoDet_smul_left, finTwoDet_self, mul_zero, add_zero, hu1, finTwoDet_add_right,
            finTwoDet_smul_right, finTwoDet_self, zero_add, hu1] at hge1
          have hZ : (1 : ℤ) ≤ 1 + m * 1 := by exact_mod_cast hge1
          omega
        have hm_le0 : m ≤ 0 := by
          change (1 : ℝ) ≤ finTwoDet (intCastVec q₁) (intCastVec (S₂.pts ⟨d, by omega⟩)) +
            finTwoDet (intCastVec q₂) (intCastVec q₁) at hge2
          have hqp : finTwoDet p q₁ = -1 := by rw [finTwoDet_swap, hu1]
          rw [← hp, finTwoDet_intCastVec, finTwoDet_intCastVec, hq2_eq, finTwoDet_add_left,
            finTwoDet_smul_left, finTwoDet_self, zero_add, hqp, hu1] at hge2
          have hZ : (1 : ℤ) ≤ 1 + m * -1 := by exact_mod_cast hge2
          omega
        have hm0 : m = 0 := by omega
        rw [hq2_eq, hm0, zero_smul, add_zero]
    have hk_eq : S₁.k = S₂.k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp := hpts_eq S₁.k le_rfl (by omega)
        rw [S₁.pts_last] at hp
        have hu := S₂.unimodular ⟨S₁.k, hlt⟩
        have hidx : (⟨S₁.k, hlt⟩ : Fin S₂.k).castSucc = ⟨S₁.k, by omega⟩ := rfl
        rw [hidx, ← hp] at hu
        change finTwoDet (S₂.pts ⟨S₁.k + 1, by omega⟩) u₁ = 1 at hu
        have hmem := S₂.toEuclid_pts_mem_coneTriangleSet ⟨S₁.k + 1, by omega⟩
        obtain ⟨_, h2, _⟩ := (mem_coneTriangleSet_iff S₂.det_pos).mp hmem
        change 0 ≤ finTwoDet (intCastVec u₁) (intCastVec (S₂.pts ⟨S₁.k + 1, by omega⟩)) at h2
        rw [finTwoDet_intCastVec, finTwoDet_swap] at h2
        have hZ : (0 : ℤ) ≤ -finTwoDet (S₂.pts ⟨S₁.k + 1, by omega⟩) u₁ := by exact_mod_cast h2
        omega
      · have hp := hpts_eq S₂.k (by omega) le_rfl
        rw [S₂.pts_last] at hp
        have hu := S₁.unimodular ⟨S₂.k, hgt⟩
        have hidx : (⟨S₂.k, hgt⟩ : Fin S₁.k).castSucc = ⟨S₂.k, by omega⟩ := rfl
        rw [hidx, hp] at hu
        change finTwoDet (S₁.pts ⟨S₂.k + 1, by omega⟩) u₁ = 1 at hu
        have hmem := S₁.toEuclid_pts_mem_coneTriangleSet ⟨S₂.k + 1, by omega⟩
        obtain ⟨_, h2, _⟩ := (mem_coneTriangleSet_iff S₁.det_pos).mp hmem
        change 0 ≤ finTwoDet (intCastVec u₁) (intCastVec (S₁.pts ⟨S₂.k + 1, by omega⟩)) at h2
        rw [finTwoDet_intCastVec, finTwoDet_swap] at h2
        have hZ : (0 : ℤ) ≤ -finTwoDet (S₁.pts ⟨S₂.k + 1, by omega⟩) u₁ := by exact_mod_cast h2
        omega
    exact ConeSail.ext hk_eq fun i hi1 hi2 ↦ hpts_eq i hi1 hi2

/-- The canonical minimal Hirzebruch--Jung sail `ConeSail u₁ u₂` for any primitive pair
`(u₁, u₂)` with `0 < finTwoDet u₁ u₂`. -/
noncomputable def canonicalConeSail {u₁ u₂ : Fin 2 → ℤ}
    (hu₁ : TauCeti.IsPrimitive u₁) (hu₂ : TauCeti.IsPrimitive u₂)
    (hdet : 0 < finTwoDet u₁ u₂) : ConeSail u₁ u₂ :=
  Classical.choice (ConeSail.exists_coneSail (finTwoDet u₁ u₂).toNat hu₁ hu₂
    (Int.toNat_of_nonneg hdet.le).symm (by omega))

/-- Combined Lebesgue volume formula for `coneComplementSet u₁ u₂` and
`closure (coneSailSet u₁ u₂)`. -/
theorem two_mul_volume_real_coneComplementSet_and_closure {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) :
    (2 * MeasureTheory.volume.real (coneComplementSet u₁ u₂) = (S.complementNvol : ℝ)) ∧
    (2 * MeasureTheory.volume.real (closure (coneSailSet u₁ u₂)) = (S.k : ℝ)) := by
  let T : Fin S.k → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦
    coneTriangleSet (S.pts ⟨j.1 + 1, by omega⟩) (S.pts ⟨j.1, by omega⟩)
  have hT_det : ∀ j : Fin S.k,
      finTwoDet (S.pts ⟨j.1 + 1, by omega⟩) (S.pts ⟨j.1, by omega⟩) = 1 := fun j ↦
    S.unimodular j
  have hT_vol : ∀ j : Fin S.k, 2 * MeasureTheory.volume.real (T j) = 1 := by
    intro j
    have hd : 0 < finTwoDet (S.pts ⟨j.1 + 1, by omega⟩) (S.pts ⟨j.1, by omega⟩) := by
      rw [hT_det j]; norm_num
    rw [two_mul_volume_real_coneTriangleSet hd, hT_det j]; norm_num
  have hT_sub : ∀ j : Fin S.k, T j ⊆ coneTriangleSet u₁ u₂ := by
    intro j
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp)
    · exact S.toEuclid_pts_mem_coneTriangleSet ⟨j.1 + 1, by omega⟩
    · exact S.toEuclid_pts_mem_coneTriangleSet ⟨j.1, by omega⟩
  have htri_compact : IsCompact (coneTriangleSet u₁ u₂) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
  have hcomp_sub : coneComplementSet u₁ u₂ ⊆ coneTriangleSet u₁ u₂ := Set.sdiff_subset
  have hunion : coneTriangleSet u₁ u₂ = coneComplementSet u₁ u₂ ∪ ⋃ j : Fin S.k, T j := by
    apply Set.Subset.antisymm
    · intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        refine Or.inr (Set.mem_iUnion.mpr ⟨⟨0, S.hk⟩, ?_⟩)
        exact subset_convexHull ℝ _ (by simp)
      · obtain ⟨h1, h2, _⟩ := (mem_coneTriangleSet_iff S.det_pos).mp hx
        have hex_sec : ∃ j : ℕ, ∃ hj : j < S.k,
            0 ≤ finTwoDet (WithLp.ofLp x) (intCastVec (S.pts ⟨j, by omega⟩)) ∧
            0 ≤ finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩)) (WithLp.ofLp x) := by
          suffices ∀ d : ℕ, (hd : d + 1 ≤ S.k) →
              0 ≤ finTwoDet (intCastVec (S.pts ⟨d + 1, by omega⟩)) (WithLp.ofLp x) →
              ∃ j : ℕ, ∃ hj : j < d + 1,
                0 ≤ finTwoDet (WithLp.ofLp x) (intCastVec (S.pts ⟨j, by omega⟩)) ∧
                0 ≤ finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩)) (WithLp.ofLp x) by
            have hk : S.k - 1 + 1 = S.k := by have := S.hk; omega
            have hlast :
                0 ≤ finTwoDet (intCastVec (S.pts ⟨S.k - 1 + 1, by omega⟩)) (WithLp.ofLp x) := by
              have hidx : (⟨S.k - 1 + 1, by omega⟩ : Fin (S.k + 1)) = ⟨S.k, by omega⟩ := by
                ext; simp; omega
              rw [hidx, S.pts_last]; exact h2
            obtain ⟨j, hj, ha, hb⟩ := this (S.k - 1) (by omega) hlast
            exact ⟨j, by omega, ha, hb⟩
          intro d
          induction d with
          | zero =>
            intro hd hle
            refine ⟨0, Nat.zero_lt_one, ?_, hle⟩
            rw [S.pts_zero]; exact h1
          | succ d ih =>
            intro hd hle
            by_cases hmid : 0 ≤ finTwoDet (WithLp.ofLp x) (intCastVec (S.pts ⟨d + 1, by omega⟩))
            · exact ⟨d + 1, by omega, hmid, hle⟩
            · push Not at hmid
              have hmid' :
                  0 ≤ finTwoDet (intCastVec (S.pts ⟨d + 1, by omega⟩)) (WithLp.ofLp x) := by
                rw [finTwoDet_swap]; linarith
              obtain ⟨j, hj, ha, hb⟩ := ih (by omega) hmid'
              exact ⟨j, by omega, ha, hb⟩
        obtain ⟨j, hj, ha, hb⟩ := hex_sec
        have hu_j : finTwoDet (S.pts ⟨j + 1, by omega⟩) (S.pts ⟨j, by omega⟩) = 1 :=
          S.unimodular ⟨j, hj⟩
        have hd1 : finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩))
            (intCastVec (S.pts ⟨j, by omega⟩)) = 1 := by
          rw [finTwoDet_intCastVec, hu_j]; norm_num
        by_cases hab : finTwoDet (WithLp.ofLp x) (intCastVec (S.pts ⟨j, by omega⟩)) +
            finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩)) (WithLp.ofLp x) ≤ 1
        · refine Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩)
          rw [mem_coneTriangleSet_iff (by rw [hu_j]; norm_num)]
          exact ⟨ha, hb, by rw [hd1]; exact hab⟩
        · push Not at hab
          left
          rw [coneComplementSet_eq_hull_pts S]
          have hx_eq : x =
              finTwoDet (WithLp.ofLp x) (intCastVec (S.pts ⟨j, by omega⟩)) •
                toEuclid (intCastVec (S.pts ⟨j + 1, by omega⟩)) +
              finTwoDet (intCastVec (S.pts ⟨j + 1, by omega⟩)) (WithLp.ofLp x) •
                toEuclid (intCastVec (S.pts ⟨j, by omega⟩)) := by
            have hcr := finTwoDet_smul_eq (intCastVec (S.pts ⟨j + 1, by omega⟩))
              (intCastVec (S.pts ⟨j, by omega⟩)) (WithLp.ofLp x)
            rw [hd1, one_smul] at hcr
            ext k; have hk := congrFun hcr k
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
            simp only [PiLp.add_apply, PiLp.smul_apply, toEuclid_apply, smul_eq_mul]; exact hk
          exact S.mem_hull_pts_of_sector_ge_one hx hj ha hb hab.le hx_eq
    · exact Set.union_subset hcomp_sub (Set.iUnion_subset hT_sub)
  have hcomp_inter_null : ∀ j : Fin S.k,
      MeasureTheory.volume (coneComplementSet u₁ u₂ ∩ T j) = 0 := by
    intro j
    let p := toEuclid (intCastVec (S.pts ⟨j.1 + 1, by omega⟩))
    let q := toEuclid (intCastVec (S.pts ⟨j.1, by omega⟩))
    have hsub_line : coneComplementSet u₁ u₂ ∩ T j ⊆
        ((affineSpan ℝ {p, q} : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
      rintro x ⟨hxc, hxt⟩
      have hge := S.one_le_edgeFunctional_of_mem_coneComplementSet j.isLt hxc
      have hd_pos : 0 < finTwoDet (S.pts ⟨j.1 + 1, by omega⟩) (S.pts ⟨j.1, by omega⟩) := by
        rw [hT_det j]; norm_num
      obtain ⟨ha, hb, hle⟩ := (mem_coneTriangleSet_iff hd_pos).mp hxt
      have hd1 : finTwoDet (intCastVec (S.pts ⟨j.1 + 1, by omega⟩))
          (intCastVec (S.pts ⟨j.1, by omega⟩)) = 1 := by
        rw [finTwoDet_intCastVec, hT_det j]; norm_num
      rw [hd1] at hle
      have heq1 : finTwoDet (WithLp.ofLp x) (intCastVec (S.pts ⟨j.1, by omega⟩)) +
          finTwoDet (intCastVec (S.pts ⟨j.1 + 1, by omega⟩)) (WithLp.ofLp x) = 1 := by linarith
      set a := finTwoDet (WithLp.ofLp x) (intCastVec (S.pts ⟨j.1, by omega⟩))
      set b := finTwoDet (intCastVec (S.pts ⟨j.1 + 1, by omega⟩)) (WithLp.ofLp x)
      have hx_line : x = AffineMap.lineMap p q b := by
        have hcr := finTwoDet_smul_eq (intCastVec (S.pts ⟨j.1 + 1, by omega⟩))
          (intCastVec (S.pts ⟨j.1, by omega⟩)) (WithLp.ofLp x)
        rw [hd1, one_smul] at hcr
        ext k
        have hk := congrFun hcr k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
        simp only [AffineMap.lineMap_apply, p, q, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, toEuclid_apply, smul_eq_mul]
        linear_combination hk + (intCastVec (S.pts ⟨j.1 + 1, by omega⟩) k) * heq1
      rw [hx_line]
      exact AffineMap.lineMap_mem_affineSpan_pair b p q
    have hnul : MeasureTheory.volume
        ((affineSpan ℝ {p, q} : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
      volume_affineSpan_pair_eq_zero p q
    exact MeasureTheory.measure_mono_null hsub_line hnul
  have hT_inter_null : ∀ j₁ j₂ : Fin S.k, j₁ ≠ j₂ →
      MeasureTheory.volume (T j₁ ∩ T j₂) = 0 := by
    suffices hlt : ∀ j₁ j₂ : Fin S.k, j₁ < j₂ →
        MeasureTheory.volume (T j₁ ∩ T j₂) = 0 by
      intro j₁ j₂ hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt j₁ j₂ h
      · rw [Set.inter_comm]; exact hlt j₂ j₁ h
    intro j₁ j₂ hlt
    let r0 := toEuclid (intCastVec (S.pts ⟨j₂.1, by omega⟩))
    have hsub_ray : T j₁ ∩ T j₂ ⊆
        ((affineSpan ℝ {(0 : EuclideanSpace ℝ (Fin 2)), r0} :
          AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
      rintro x ⟨hx1, hx2⟩
      have hd1_pos : 0 < finTwoDet (S.pts ⟨j₁.1 + 1, by omega⟩) (S.pts ⟨j₁.1, by omega⟩) := by
        rw [hT_det j₁]; norm_num
      have hd2_pos : 0 < finTwoDet (S.pts ⟨j₂.1 + 1, by omega⟩) (S.pts ⟨j₂.1, by omega⟩) := by
        rw [hT_det j₂]; norm_num
      obtain ⟨ha1, hb1, _⟩ := (mem_coneTriangleSet_iff hd1_pos).mp hx1
      obtain ⟨ha2, hb2, _⟩ := (mem_coneTriangleSet_iff hd2_pos).mp hx2
      have hdet_x_j2 : finTwoDet (WithLp.ofLp x) (intCastVec (S.pts ⟨j₂.1, by omega⟩)) = 0 := by
        have hcr := finTwoDet_smul_eq (intCastVec (S.pts ⟨j₁.1 + 1, by omega⟩))
          (intCastVec (S.pts ⟨j₁.1, by omega⟩)) (WithLp.ofLp x)
        have hd1 : finTwoDet (intCastVec (S.pts ⟨j₁.1 + 1, by omega⟩))
            (intCastVec (S.pts ⟨j₁.1, by omega⟩)) = 1 := by
          rw [finTwoDet_intCastVec, hT_det j₁]; norm_num
        rw [hd1, one_smul] at hcr
        have hdet := congrArg (fun w ↦ finTwoDet w (intCastVec (S.pts ⟨j₂.1, by omega⟩))) hcr
        rw [finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_smul_left] at hdet
        have h_nonpos1 : finTwoDet (intCastVec (S.pts ⟨j₁.1 + 1, by omega⟩))
            (intCastVec (S.pts ⟨j₂.1, by omega⟩)) ≤ 0 := by
          rw [finTwoDet_intCastVec]
          by_cases heq : j₁.1 + 1 = j₂.1
          · have hidx : (⟨j₁.1 + 1, by omega⟩ : Fin (S.k + 1)) = ⟨j₂.1, by omega⟩ := Fin.ext heq
            rw [hidx, finTwoDet_self, Int.cast_zero]
          · have hp := S.det_pts_pos (i := j₁.1 + 1) (j := j₂.1) (by omega) (by omega)
            rw [finTwoDet_swap]
            exact Int.cast_nonpos.mpr (by omega)
        have h_nonpos2 : finTwoDet (intCastVec (S.pts ⟨j₁.1, by omega⟩))
            (intCastVec (S.pts ⟨j₂.1, by omega⟩)) ≤ 0 := by
          rw [finTwoDet_intCastVec]
          have hp := S.det_pts_pos (i := j₁.1) (j := j₂.1) (by omega) (by omega)
          rw [finTwoDet_swap]
          exact Int.cast_nonpos.mpr (by omega)
        nlinarith
      have hcr2 := finTwoDet_smul_eq (intCastVec (S.pts ⟨j₂.1 + 1, by omega⟩))
        (intCastVec (S.pts ⟨j₂.1, by omega⟩)) (WithLp.ofLp x)
      have hd2 : finTwoDet (intCastVec (S.pts ⟨j₂.1 + 1, by omega⟩))
          (intCastVec (S.pts ⟨j₂.1, by omega⟩)) = 1 := by
        rw [finTwoDet_intCastVec, hT_det j₂]; norm_num
      rw [hd2, one_smul, hdet_x_j2, zero_smul, zero_add] at hcr2
      set b := finTwoDet (intCastVec (S.pts ⟨j₂.1 + 1, by omega⟩)) (WithLp.ofLp x)
      have hx_line : x = AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2)) r0 b := by
        ext k
        have hk := congrFun hcr2 k
        simp only [Pi.smul_apply, smul_eq_mul] at hk
        simp only [AffineMap.lineMap_apply, r0, vadd_eq_add, vsub_eq_sub, sub_zero, add_zero,
          PiLp.smul_apply, toEuclid_apply, smul_eq_mul]
        exact hk
      rw [hx_line]
      exact AffineMap.lineMap_mem_affineSpan_pair b 0 r0
    have hnul : MeasureTheory.volume
        ((affineSpan ℝ {(0 : EuclideanSpace ℝ (Fin 2)), r0} :
          AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
      volume_affineSpan_pair_eq_zero 0 r0
    exact MeasureTheory.measure_mono_null hsub_ray hnul
  have hT_meas : ∀ j : Fin S.k, MeasurableSet (T j) := fun j ↦
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).measurableSet
  have hT_ne_top : ∀ j : Fin S.k, MeasureTheory.volume (T j) ≠ ⊤ := fun j ↦
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).measure_lt_top.ne
  have hU_vol : MeasureTheory.volume.real (⋃ j : Fin S.k, T j) =
      ∑ j : Fin S.k, MeasureTheory.volume.real (T j) := by
    have hbi : (⋃ j : Fin S.k, T j) = (⋃ j ∈ (Finset.univ : Finset (Fin S.k)), T j) := by simp
    rw [hbi]
    exact MeasureTheory.measureReal_biUnion_finset₀
      (fun j₁ _ j₂ _ hne ↦ hT_inter_null j₁ j₂ hne)
      (fun j _ ↦ (hT_meas j).nullMeasurableSet)
      (fun j _ ↦ hT_ne_top j)
  have hU_inter_null :
      MeasureTheory.volume (coneComplementSet u₁ u₂ ∩ ⋃ j : Fin S.k, T j) = 0 := by
    rw [Set.inter_iUnion]
    exact MeasureTheory.measure_iUnion_null hcomp_inter_null
  have hcomp_ne_top : MeasureTheory.volume (coneComplementSet u₁ u₂) ≠ ⊤ :=
    ((MeasureTheory.measure_mono hcomp_sub).trans_lt htri_compact.measure_lt_top).ne
  have hU_lt_top : MeasureTheory.volume (⋃ j : Fin S.k, T j) < ⊤ :=
    (MeasureTheory.measure_mono (Set.iUnion_subset hT_sub)).trans_lt htri_compact.measure_lt_top
  have hU_ne_top : MeasureTheory.volume (⋃ j : Fin S.k, T j) ≠ ⊤ := hU_lt_top.ne
  have htotal : MeasureTheory.volume.real (coneTriangleSet u₁ u₂) =
      MeasureTheory.volume.real (coneComplementSet u₁ u₂) +
        MeasureTheory.volume.real (⋃ j : Fin S.k, T j) := by
    rw [hunion]
    exact MeasureTheory.measureReal_union₀ (MeasurableSet.iUnion hT_meas).nullMeasurableSet
      hU_inter_null hcomp_ne_top hU_ne_top
  have hsum_T : 2 * ∑ j : Fin S.k, MeasureTheory.volume.real (T j) = (S.k : ℝ) := by
    rw [Finset.mul_sum]
    simp [hT_vol]
  have htri_vol := two_mul_volume_real_coneTriangleSet S.det_pos
  have hU_vol_2 : 2 * MeasureTheory.volume.real (⋃ j : Fin S.k, T j) = (S.k : ℝ) := by
    rw [hU_vol]; exact hsum_T
  have hcl_vol_2 : 2 * MeasureTheory.volume.real (closure (coneSailSet u₁ u₂)) = (S.k : ℝ) := by
    let U := ⋃ j : Fin S.k, T j
    have hU_closed : IsClosed U :=
      isClosed_iUnion_of_finite fun _ ↦
        (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).isClosed
    have hsail_sub_U : coneSailSet u₁ u₂ ⊆ U := by
      intro x hx
      have hxT : x ∈ coneTriangleSet u₁ u₂ := Set.sdiff_subset hx
      have hxnc : x ∉ coneComplementSet u₁ u₂ := fun hxc ↦ hxc.2 hx
      rw [hunion] at hxT
      exact hxT.resolve_left hxnc
    have hcl_sub_U : closure (coneSailSet u₁ u₂) ⊆ U :=
      hU_closed.closure_subset_iff.mpr hsail_sub_U
    have hdiff_sub : U \ closure (coneSailSet u₁ u₂) ⊆ coneComplementSet u₁ u₂ ∩ U := by
      intro x ⟨hxU, hxncl⟩
      have hxnsail : x ∉ coneSailSet u₁ u₂ := fun hxs ↦ hxncl (subset_closure hxs)
      have hxc : x ∈ coneComplementSet u₁ u₂ := ⟨hunion ▸ Or.inr hxU, hxnsail⟩
      exact ⟨hxc, hxU⟩
    have hdiff_null : MeasureTheory.volume (U \ closure (coneSailSet u₁ u₂)) = 0 :=
      MeasureTheory.measure_mono_null hdiff_sub hU_inter_null
    have hU_split : U = closure (coneSailSet u₁ u₂) ∪ (U \ closure (coneSailSet u₁ u₂)) :=
      (Set.union_sdiff_cancel hcl_sub_U).symm
    have hcl_ne_top : MeasureTheory.volume (closure (coneSailSet u₁ u₂)) ≠ ⊤ :=
      ((MeasureTheory.measure_mono (hcl_sub_U.trans (Set.iUnion_subset hT_sub))).trans_lt
        htri_compact.measure_lt_top).ne
    have hdiff_ne_top : MeasureTheory.volume (U \ closure (coneSailSet u₁ u₂)) ≠ ⊤ :=
      ((MeasureTheory.measure_mono Set.sdiff_subset).trans_lt hU_lt_top).ne
    have hU_meas_eq : MeasureTheory.volume.real U =
        MeasureTheory.volume.real (closure (coneSailSet u₁ u₂)) := by
      conv_lhs => rw [hU_split]
      rw [MeasureTheory.measureReal_union₀
        (hU_closed.measurableSet.diff isClosed_closure.measurableSet).nullMeasurableSet
        (Disjoint.aedisjoint disjoint_sdiff_self_right) hcl_ne_top hdiff_ne_top,
        MeasureTheory.measureReal_def MeasureTheory.volume (U \ closure (coneSailSet u₁ u₂)),
        hdiff_null, ENNReal.toReal_zero, add_zero]
    linarith [hU_vol_2, hU_meas_eq]
  refine ⟨?_, hcl_vol_2⟩
  rw [ConeSail.complementNvol_def, Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast]
  linarith

/-- Separate statement for `2 * volume.real (coneComplementSet u₁ u₂) = S.complementNvol`. -/
theorem two_mul_volume_real_coneComplementSet {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) :
    2 * MeasureTheory.volume.real (coneComplementSet u₁ u₂) = (S.complementNvol : ℝ) :=
  (two_mul_volume_real_coneComplementSet_and_closure S).1

/-- Separate statement for `2 * volume.real (closure (coneSailSet u₁ u₂)) = S.k`. -/
theorem two_mul_volume_real_closure_coneSailSet {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) :
    2 * MeasureTheory.volume.real (closure (coneSailSet u₁ u₂)) = (S.k : ℝ) :=
  (two_mul_volume_real_coneComplementSet_and_closure S).2

end SailAndComplement

/-! ### 3. Canonical cone sail, smooth refinement fan `Σ_{Δ_sails}`, and sail union -/

section CanonicalSailAndRefinedFan

namespace LdpPoly

/-- The unique canonical minimal sail `ConeSail (P.verts i) (P.verts (cyclicNext i))` on the
`i`-th spanning cone of `P : LdpPoly`. -/
noncomputable def coneSail (P : LdpPoly) (i : Fin P.c) :
    ConeSail (P.verts i) (P.verts (cyclicNext i)) :=
  canonicalConeSail (P.prim i) (P.prim (cyclicNext i)) (P.det_pos i)

/-- The smooth complete planar fan `Σ_{Δ_sails}` (`Fan (intCastVec (d := 2))`) constructed from a
global sail family `S : P.SailFamily`. -/
noncomputable def refinedFan (P : LdpPoly) (S : P.SailFamily) : Fan (intCastVec (d := 2)) :=
  TauCeti.Toric.planarCyclicFan (P.isSmoothPlanarFanRays_refinedRays S).1

/-- `P.refinedFan S` is a complete planar fan (`Fan.IsComplete`). -/
theorem isComplete_refinedFan (P : LdpPoly) (S : P.SailFamily) :
    (P.refinedFan S).IsComplete :=
  isComplete_planarCyclicFan _

/-- `P.refinedFan S` is a smooth (regular) toric fan (`Fan.IsRegular`). -/
theorem isRegular_refinedFan (P : LdpPoly) (S : P.SailFamily) :
    (P.refinedFan S).IsRegular :=
  (isRegular_planarCyclicFan_iff _).2 (P.isSmoothPlanarFanRays_refinedRays S).2

/-- `P.refinedFan S` is a fan subdivision (`Fan.IsSubdivision`) of the spanning fan
`P.spanningFan`. -/
theorem isSubdivision_refinedFan (P : LdpPoly) (S : P.SailFamily) :
    (P.refinedFan S).IsSubdivision P.spanningFan := by
  refine planarCyclicFan.isSubdivision_of_subset _ P.isCyclicPlanarFanRays fun i ↦ ?_
  refine ⟨P.refinedIndexEncode S i ⟨0, (S i).hk⟩, ?_⟩
  rw [P.refinedRays_encode, sailRevPt_zero]

/-- The union of the closed cone sails `⋃ i, closure (sail_{σ_i})` across all spanning cones of
`P`. -/
noncomputable def sailUnionSet (P : LdpPoly) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i : Fin P.c, closure (coneSailSet (P.verts i) (P.verts (cyclicNext i)))

/-- Global Euclidean area of the union of closed cone sails:
`2 * MeasureTheory.volume.real P.sailUnionSet = (P.refinedRayCount S : ℝ)`. -/
theorem two_mul_volume_real_sailUnionSet (P : LdpPoly) (S : P.SailFamily) :
    2 * MeasureTheory.volume.real P.sailUnionSet = (P.refinedRayCount S : ℝ) := by
  let C : Fin P.c → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
    closure (coneSailSet (P.verts i) (P.verts (cyclicNext i)))
  have hC_sub_tri : ∀ i : Fin P.c,
      C i ⊆ coneTriangleSet (P.verts i) (P.verts (cyclicNext i)) := fun i ↦
    ((Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).isClosed).closure_subset_iff.mpr
      Set.sdiff_subset
  have htri_inter_null : ∀ i j : Fin P.c, i ≠ j →
      MeasureTheory.volume
        (coneTriangleSet (P.verts i) (P.verts (cyclicNext i)) ∩
          coneTriangleSet (P.verts j) (P.verts (cyclicNext j))) = 0 := by
    intro i j hij
    have hcone_mem {k : Fin P.c} {x : EuclideanSpace ℝ (Fin 2)}
        (hx : x ∈ coneTriangleSet (P.verts k) (P.verts (cyclicNext k))) :
        WithLp.ofLp x ∈ planarCyclicMaxCone P.verts k := by
      obtain ⟨h1, h2, _⟩ := (mem_coneTriangleSet_iff (P.det_pos k)).mp hx
      have hdetR : 0 < finTwoDet (intCastVec (P.verts k))
          (intCastVec (P.verts (cyclicNext k))) := by
        rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos k
      rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det hdetR]
      exact ⟨h2, h1⟩
    by_cases hjn : j = cyclicNext i
    · subst hjn
      have hdet1 : 0 < finTwoDet (intCastVec (P.verts i))
          (intCastVec (P.verts (cyclicNext i))) := by
        rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos i
      have hdet2 : 0 < finTwoDet (intCastVec (P.verts (cyclicNext i)))
          (intCastVec (P.verts (cyclicNext (cyclicNext i)))) := by
        rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos (cyclicNext i)
      have hray := planarTwoRayCone_inf_eq_ray hdet1 hdet2
      have hsub_line :
          coneTriangleSet (P.verts i) (P.verts (cyclicNext i)) ∩
            coneTriangleSet (P.verts (cyclicNext i))
              (P.verts (cyclicNext (cyclicNext i))) ⊆
          ((affineSpan ℝ {(0 : EuclideanSpace ℝ (Fin 2)),
            toEuclid (intCastVec (P.verts (cyclicNext i)))} :
              AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
        rintro x ⟨hxi, hxj⟩
        have hmem : WithLp.ofLp x ∈ PointedCone.hull ℝ {intCastVec (P.verts (cyclicNext i))} := by
          rw [← hray]
          exact ⟨hcone_mem hxi, hcone_mem hxj⟩
        obtain ⟨t, _, htx⟩ := PointedCone.mem_hull_singleton.1 hmem
        have hx_l : x = AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2))
            (toEuclid (intCastVec (P.verts (cyclicNext i)))) t := by
          ext k
          have hk := congrFun htx k
          simp only [Pi.smul_apply, smul_eq_mul] at hk
          simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, sub_zero, add_zero,
            PiLp.smul_apply, toEuclid_apply, smul_eq_mul]
          exact hk.symm
        rw [hx_l]; exact AffineMap.lineMap_mem_affineSpan_pair t 0 _
      have hnul : MeasureTheory.volume
          ((affineSpan ℝ {(0 : EuclideanSpace ℝ (Fin 2)),
            toEuclid (intCastVec (P.verts (cyclicNext i)))} :
              AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
        volume_affineSpan_pair_eq_zero 0 (toEuclid (intCastVec (P.verts (cyclicNext i))))
      exact MeasureTheory.measure_mono_null hsub_line hnul
    · by_cases hin : i = cyclicNext j
      · subst hin
        have hdet1 : 0 < finTwoDet (intCastVec (P.verts j))
            (intCastVec (P.verts (cyclicNext j))) := by
          rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos j
        have hdet2 : 0 < finTwoDet (intCastVec (P.verts (cyclicNext j)))
            (intCastVec (P.verts (cyclicNext (cyclicNext j)))) := by
          rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos (cyclicNext j)
        have hray := planarTwoRayCone_inf_eq_ray hdet1 hdet2
        have hsub_line :
            coneTriangleSet (P.verts (cyclicNext j))
                (P.verts (cyclicNext (cyclicNext j))) ∩
              coneTriangleSet (P.verts j) (P.verts (cyclicNext j)) ⊆
            ((affineSpan ℝ {(0 : EuclideanSpace ℝ (Fin 2)),
              toEuclid (intCastVec (P.verts (cyclicNext j)))} :
                AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
          rintro x ⟨hxi, hxj⟩
          have hmem : WithLp.ofLp x ∈
              PointedCone.hull ℝ {intCastVec (P.verts (cyclicNext j))} := by
            rw [← hray]
            exact ⟨hcone_mem hxj, hcone_mem hxi⟩
          obtain ⟨t, _, htx⟩ := PointedCone.mem_hull_singleton.1 hmem
          have hx_l : x = AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2))
              (toEuclid (intCastVec (P.verts (cyclicNext j)))) t := by
            ext k
            have hk := congrFun htx k
            simp only [Pi.smul_apply, smul_eq_mul] at hk
            simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, sub_zero, add_zero,
              PiLp.smul_apply, toEuclid_apply, smul_eq_mul]
            exact hk.symm
          rw [hx_l]; exact AffineMap.lineMap_mem_affineSpan_pair t 0 _
        have hnul : MeasureTheory.volume
            ((affineSpan ℝ {(0 : EuclideanSpace ℝ (Fin 2)),
              toEuclid (intCastVec (P.verts (cyclicNext j)))} :
                AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
              Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
          volume_affineSpan_pair_eq_zero 0 (toEuclid (intCastVec (P.verts (cyclicNext j))))
        exact MeasureTheory.measure_mono_null hsub_line hnul
      · have hbot := P.isCyclicPlanarFanRays.nonadjacent_inf_eq_bot hij.symm hjn hin
        have hsub0 :
            coneTriangleSet (P.verts i) (P.verts (cyclicNext i)) ∩
              coneTriangleSet (P.verts j) (P.verts (cyclicNext j)) ⊆
            {(0 : EuclideanSpace ℝ (Fin 2))} := by
          rintro x ⟨hxi, hxj⟩
          have hmem : WithLp.ofLp x ∈
              planarCyclicMaxCone P.verts i ⊓ planarCyclicMaxCone P.verts j :=
            ⟨hcone_mem hxi, hcone_mem hxj⟩
          rw [hbot, Submodule.mem_bot] at hmem
          rw [Set.mem_singleton_iff]
          ext k; exact congrFun hmem k
        exact MeasureTheory.measure_mono_null hsub0 (MeasureTheory.measure_singleton _)
  have hC_disj : Set.Pairwise (↑(Finset.univ : Finset (Fin P.c)))
      (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume) C) := by
    intro i _ j _ hij
    exact htri_inter_null i j hij |> MeasureTheory.measure_mono_null
      (Set.inter_subset_inter (hC_sub_tri i) (hC_sub_tri j))
  have hC_ne_top : ∀ i : Fin P.c, MeasureTheory.volume (C i) ≠ ⊤ := fun i ↦
    ((MeasureTheory.measure_mono (hC_sub_tri i)).trans_lt
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).measure_lt_top).ne
  have hbi : P.sailUnionSet = (⋃ i ∈ (Finset.univ : Finset (Fin P.c)), C i) := by
    simp [sailUnionSet, C]
  rw [hbi,
    MeasureTheory.measureReal_biUnion_finset₀ hC_disj
      (fun _ _ ↦ isClosed_closure.nullMeasurableSet) (fun i _ ↦ hC_ne_top i),
    Finset.mul_sum, refinedRayCount_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact two_mul_volume_real_closure_coneSailSet (S i)

end LdpPoly

end CanonicalSailAndRefinedFan

end Papers.arxiv_2309_02339
