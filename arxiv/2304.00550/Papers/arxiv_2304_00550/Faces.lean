module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil A. Ilyukhin,
   "The Fermat-Torricelli problem in normed spaces", arXiv:2304.00550 (v1),
   https://arxiv.org/abs/2304.00550. Original paper copyright (c) 2023 Daniil A. Ilyukhin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.Convex.Zonotope
public import Papers.arxiv_2304_00550.FermatTorricelli
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Unit-Sphere Faces, Consistent Face Families, and Fermat--Torricelli Uniqueness Criteria

Exposed faces of the unit sphere in a real normed space `X`, consistent finite face families, and
uniqueness and segment-rigidity criteria for the Fermat--Torricelli problem (`arXiv:2304.00550v1`).

## Main declarations

* `Papers.arxiv_2304_00550.IsUnitSphereFace`,
  `Papers.arxiv_2304_00550.isUnitSphereFace_of_norm_eq_one`,
  `Papers.arxiv_2304_00550.IsUnitSphereFace.span_inter_hyperplane_eq_affineSpan`,
  `Papers.arxiv_2304_00550.IsUnitSphereFace.finrank_span_eq_finrank_vectorSpan_add_one`,
  `Papers.arxiv_2304_00550.strictConvexSpace_iff_forall_isUnitSphereFace_subsingleton`.
* `Papers.arxiv_2304_00550.IsDimUnitSphereFace`, `Papers.arxiv_2304_00550.IsPointFace`,
  `Papers.arxiv_2304_00550.isPointFace_iff_exists_singleton`,
  `Papers.arxiv_2304_00550.IsSegmentFace`,
  `Papers.arxiv_2304_00550.isSegmentFace_iff_isNondegenerateSegment`,
  `Papers.arxiv_2304_00550.IsMaximalUnitSphereFace`.
* `Papers.arxiv_2304_00550.IsNondegenerateSegment`,
  `Papers.arxiv_2304_00550.IsNondegeneratePolygon`,
  `Papers.arxiv_2304_00550.isNondegenerateSegment_of_isCompact_convex_finrank_eq_one`,
  `Papers.arxiv_2304_00550.IsConsistentFaceFamily`,
  `Papers.arxiv_2304_00550.zero_mem_fermatTorricelliSet_smul_of_isConsistentFaceFamily`,
  `Papers.arxiv_2304_00550.pairwise_disjoint_of_isConsistentFaceFamily_fin_three`.
* `Papers.arxiv_2304_00550.eventually_smul_mem_fermatCone_of_mem_intrinsicInterior`,
  `Papers.arxiv_2304_00550.mem_span_face_of_mem_fermatCone_neg_and_pos`,
  `Papers.arxiv_2304_00550.exists_finset_not_subsingleton_fermatTorricelli_odd_iff`,
  `Papers.arxiv_2304_00550.exists_tuple_not_subsingleton_fermatTorricelli_odd_iff`,
  `Papers.arxiv_2304_00550.forall_finset_subsingleton_fermatTorricelli_even_iff`,
  `Papers.arxiv_2304_00550.forall_tuple_subsingleton_fermatTorricelli_even_iff`,
  `Papers.arxiv_2304_00550.iInf_span_eq_iInf_nonmaximal`,
  `Papers.arxiv_2304_00550.exists_line_of_forall_isMaximalUnitSphereFace`,
  `Papers.arxiv_2304_00550.isNondegenerateSegment_of_not_subsingleton_of_finrank_iInf_le_one`,
  `Papers.arxiv_2304_00550.forall_even_collinear_eq_segment_iff_strictConvexSpace`.

## Source correspondence

Source paper: `main.tex` (`arXiv:2304.00550v1`).

* `\label{thm:oddset}`:
  `Papers.arxiv_2304_00550.forall_even_collinear_eq_segment_iff_strictConvexSpace`.
* Section 3.1 (Def. 3.1 & Rem. 3.4): `Papers.arxiv_2304_00550.IsUnitSphereFace`,
  `Papers.arxiv_2304_00550.IsDimUnitSphereFace`, `Papers.arxiv_2304_00550.IsPointFace`,
  `Papers.arxiv_2304_00550.IsSegmentFace`,
  `Papers.arxiv_2304_00550.IsMaximalUnitSphereFace`,
  `Papers.arxiv_2304_00550.iInf_span_eq_iInf_nonmaximal`,
  `Papers.arxiv_2304_00550.exists_line_of_forall_isMaximalUnitSphereFace`.
* `\label{thm:goodset}`: `Papers.arxiv_2304_00550.IsConsistentFaceFamily`,
  `Papers.arxiv_2304_00550.zero_mem_fermatTorricelliSet_smul_of_isConsistentFaceFamily`,
  `Papers.arxiv_2304_00550.zero_mem_fermatTorricelliSet_of_isConsistentFaceFamily`.
* `\label{thm:criteria}`:
  `Papers.arxiv_2304_00550.exists_finset_not_subsingleton_fermatTorricelli_odd_iff`,
  `Papers.arxiv_2304_00550.exists_tuple_not_subsingleton_fermatTorricelli_odd_iff`,
  `Papers.arxiv_2304_00550.forall_finset_subsingleton_fermatTorricelli_even_iff`,
  `Papers.arxiv_2304_00550.forall_tuple_subsingleton_fermatTorricelli_even_iff`.
* `\label{thm:lemma1}`:
  `Papers.arxiv_2304_00550.pairwise_disjoint_of_isConsistentFaceFamily_fin_three`.

## Formalization Notes

* In `\label{thm:oddset}`, `ft(A) = segment x_k x_{k+1}` holds for all strictly ordered collinear
  `2k`-tuples (`k ≥ 1`) iff `X` is strictly convex.
* In `\label{thm:criteria}`, the reference minimizer `p` in necessity is chosen in the intrinsic
  interior of `ft(A)` outside `A`, and the first equivalence holds for all `n ≥ 1`.
-/

public section
open Function
open scoped Pointwise
namespace Papers.arxiv_2304_00550
open NormedSpace
/-! ### 1. Unit-Sphere Faces and Face Dimension -/
/-- A subset `F ⊆ X` is a *face of the unit sphere* if `F` is nonempty and equals the intersection
of `Metric.sphere (0 : X) 1` with `{x | φ x = 1}` for some `φ : StrongDual ℝ X` with `‖φ‖ = 1`. -/
def IsUnitSphereFace (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] (F : Set X) : Prop :=
  F.Nonempty ∧ ∃ φ : StrongDual ℝ X, ‖φ‖ = 1 ∧ F = Metric.sphere (0 : X) 1 ∩ {x | φ x = 1}
/-- Definitional expansion of `Papers.arxiv_2304_00550.IsUnitSphereFace`. -/
theorem isUnitSphereFace_def (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] (F : Set X) :
    IsUnitSphereFace X F =
      (F.Nonempty ∧ ∃ φ : StrongDual ℝ X, ‖φ‖ = 1 ∧ F = Metric.sphere (0 : X) 1 ∩ {x | φ x = 1}) :=
  by rfl
section UnitSphereFaceSeminormed
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
@[simp, grind =] theorem isUnitSphereFace_iff {F : Set X} :
    IsUnitSphereFace X F ↔
      F.Nonempty ∧ ∃ φ : StrongDual ℝ X, ‖φ‖ = 1 ∧ F = Metric.sphere (0 : X) 1 ∩ {x | φ x = 1} :=
  by rfl
/-- Every face of the unit sphere is nonempty. -/
theorem IsUnitSphereFace.nonempty {F : Set X} (hF : IsUnitSphereFace X F) : F.Nonempty := hF.1
/-- Every face of the unit sphere is contained in `Metric.sphere (0 : X) 1`. -/
theorem IsUnitSphereFace.subset_sphere {F : Set X} (hF : IsUnitSphereFace X F) :
    F ⊆ Metric.sphere (0 : X) 1 := by obtain ⟨-, _, -, rfl⟩ := hF; exact Set.inter_subset_left
private lemma IsUnitSphereFace.norm_eq_one {F : Set X} (hF : IsUnitSphereFace X F) {x : X}
    (hx : x ∈ F) : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hF.subset_sphere hx)
/-- The origin never belongs to a face of the unit sphere. -/
theorem IsUnitSphereFace.zero_notMem {F : Set X} (hF : IsUnitSphereFace X F) : (0 : X) ∉ F :=
  fun h0 ↦ zero_ne_one ((norm_zero (E := X)).symm.trans (hF.norm_eq_one h0))
/-- Every face of the unit sphere in a real seminormed space is convex. -/
theorem IsUnitSphereFace.convex {F : Set X} (hF : IsUnitSphereFace X F) : Convex ℝ F := by
  obtain ⟨-, φ, hφ, rfl⟩ := hF
  rintro x ⟨hx_s, hx_φ⟩ y ⟨hy_s, hy_φ⟩ a b ha hb hab
  rw [mem_sphere_zero_iff_norm] at hx_s hy_s; change φ x = 1 at hx_φ; change φ y = 1 at hy_φ
  have hval : φ (a • x + b • y) = 1 := by simp [map_add, map_smul, hx_φ, hy_φ, hab]
  refine ⟨mem_sphere_zero_iff_norm.mpr (le_antisymm ?_ ?_), hval⟩
  · calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = 1 := by rw [hx_s, hy_s, mul_one, mul_one, hab]
  · exact hval.symm.trans_le
      ((le_abs_self _).trans ((φ.le_opNorm _).trans_eq (by rw [hφ, one_mul])))
/-- Every face of the unit sphere is closed. -/
theorem IsUnitSphereFace.isClosed {F : Set X} (hF : IsUnitSphereFace X F) : IsClosed F := by
  obtain ⟨-, φ, -, rfl⟩ := hF
  exact Metric.isClosed_sphere.inter (isClosed_eq φ.continuous continuous_const)
/-- The antipodal image `-F` of a unit-sphere face `F` is again a unit-sphere face. -/
theorem IsUnitSphereFace.neg {F : Set X} (hF : IsUnitSphereFace X F) : IsUnitSphereFace X (-F) := by
  obtain ⟨hne, φ, hφ, hF_eq⟩ := hF
  exact ⟨hne.neg, -φ, by rw [norm_neg, hφ], by ext x; simp [hF_eq, neg_eq_iff_eq_neg]⟩
/-- For a unit-sphere face `F = Metric.sphere 0 1 ∩ {x | φ x = 1}`, the affine span of `F` agrees
with `{x ∈ Submodule.span ℝ F | φ x = 1}`. -/
theorem IsUnitSphereFace.span_inter_hyperplane_eq_affineSpan {F : Set X}
    (hF : IsUnitSphereFace X F) {φ : StrongDual ℝ X}
    (hF_eq : F = Metric.sphere (0 : X) 1 ∩ {x | φ x = 1}) :
    {x ∈ (Submodule.span ℝ F : Set X) | φ x = 1} = (affineSpan ℝ F : Set X) := by
  obtain ⟨u₀, hu₀⟩ := hF.nonempty
  have hφ_on : ∀ y ∈ F, φ y = 1 := fun y hy ↦ by rw [hF_eq] at hy; exact hy.2
  have hu₀_φ : φ u₀ = 1 := hφ_on u₀ hu₀
  apply Set.Subset.antisymm
  · rintro x ⟨hx_span, hx_φ⟩
    let L : X →ₗ[ℝ] X := LinearMap.id - φ.toLinearMap.smulRight u₀
    have hle : Submodule.span ℝ F ≤ (vectorSpan ℝ F).comap L := Submodule.span_le.mpr fun y hy ↦ by
      change y - φ y • u₀ ∈ vectorSpan ℝ F; rw [hφ_on y hy, one_smul]
      exact vsub_mem_vectorSpan ℝ hy hu₀
    have hx_dir : x - u₀ ∈ (affineSpan ℝ F).direction := by
      rw [direction_affineSpan]; have hmem : L x ∈ vectorSpan ℝ F := hle hx_span
      change x - φ x • u₀ ∈ vectorSpan ℝ F at hmem; rwa [hx_φ, one_smul] at hmem
    simpa [vadd_eq_add, sub_add_cancel] using
      AffineSubspace.vadd_mem_of_mem_direction hx_dir (subset_affineSpan ℝ F hu₀)
  · intro x hx
    have hsub_span : affineSpan ℝ F ≤ (Submodule.span ℝ F).toAffineSubspace :=
      affineSpan_le.mpr Submodule.subset_span
    let H : AffineSubspace ℝ X := AffineSubspace.mk' u₀ (LinearMap.ker φ.toLinearMap)
    have hsub_H : affineSpan ℝ F ≤ H := affineSpan_le.mpr fun y hy ↦ by
      change y ∈ H; rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub]
      change φ y - φ u₀ = 0; rw [hφ_on y hy, hu₀_φ, sub_self]
    have hxH : x ∈ H := hsub_H hx
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub] at hxH
    change φ x - φ u₀ = 0 at hxH
    exact ⟨hsub_span hx, by linarith⟩
/-- An *`m`-dimensional face of the unit sphere* has linear span of dimension `m + 1`. -/
def IsDimUnitSphereFace (m : ℕ) (F : Set X) : Prop :=
  IsUnitSphereFace X F ∧ Module.finrank ℝ (Submodule.span ℝ F) = m + 1
/-- Definitional expansion of `Papers.arxiv_2304_00550.IsDimUnitSphereFace`. -/
theorem isDimUnitSphereFace_def (m : ℕ) (F : Set X) :
    IsDimUnitSphereFace m F =
      (IsUnitSphereFace X F ∧ Module.finrank ℝ (Submodule.span ℝ F) = m + 1) := by rfl
@[simp, grind =] theorem isDimUnitSphereFace_iff {m : ℕ} {F : Set X} :
    IsDimUnitSphereFace m F ↔
      IsUnitSphereFace X F ∧ Module.finrank ℝ (Submodule.span ℝ F) = m + 1 := by rfl
/-- A *point face* (`0`-dimensional face) of the unit sphere. -/
def IsPointFace (F : Set X) : Prop := IsDimUnitSphereFace 0 F
/-- Definitional expansion of `Papers.arxiv_2304_00550.IsPointFace`. -/
theorem isPointFace_def (F : Set X) : IsPointFace F = IsDimUnitSphereFace 0 F := by rfl
@[simp, grind =] theorem isPointFace_iff {F : Set X} :
    IsPointFace F ↔ IsUnitSphereFace X F ∧ Module.finrank ℝ (Submodule.span ℝ F) = 1 := by
  rw [isPointFace_def, isDimUnitSphereFace_iff, zero_add]
/-- A *segment face* (`1`-dimensional face, or flattening on a normed plane) of the unit sphere. -/
def IsSegmentFace (F : Set X) : Prop := IsDimUnitSphereFace 1 F
/-- Definitional expansion of `Papers.arxiv_2304_00550.IsSegmentFace`. -/
theorem isSegmentFace_def (F : Set X) : IsSegmentFace F = IsDimUnitSphereFace 1 F := by rfl
@[simp, grind =] theorem isSegmentFace_iff {F : Set X} :
    IsSegmentFace F ↔ IsUnitSphereFace X F ∧ Module.finrank ℝ (Submodule.span ℝ F) = 2 := by
  rw [isSegmentFace_def, isDimUnitSphereFace_iff]
/-- A *maximal face* of the unit sphere is a unit-sphere face whose linear span is all of `X`. -/
def IsMaximalUnitSphereFace (F : Set X) : Prop := IsUnitSphereFace X F ∧ Submodule.span ℝ F = ⊤
/-- Definitional expansion of `Papers.arxiv_2304_00550.IsMaximalUnitSphereFace`. -/
theorem isMaximalUnitSphereFace_def (F : Set X) :
    IsMaximalUnitSphereFace F = (IsUnitSphereFace X F ∧ Submodule.span ℝ F = ⊤) := by rfl
@[simp, grind =] theorem isMaximalUnitSphereFace_iff {F : Set X} :
    IsMaximalUnitSphereFace F ↔ IsUnitSphereFace X F ∧ Submodule.span ℝ F = ⊤ := by rfl
end UnitSphereFaceSeminormed
section UnitSphereFaceNormed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real normed space is strictly convex iff every unit-sphere face is a subsingleton. -/
theorem strictConvexSpace_iff_forall_isUnitSphereFace_subsingleton :
    StrictConvexSpace ℝ X ↔ ∀ F, IsUnitSphereFace X F → F.Subsingleton := by
  constructor
  · intro _ F hF x hx y hy; by_contra hne
    have hball := combo_mem_ball_of_ne (Metric.sphere_subset_closedBall (hF.subset_sphere hx))
      (Metric.sphere_subset_closedBall (hF.subset_sphere hy)) hne
      one_half_pos one_half_pos (add_halves 1)
    have hnorm := hF.norm_eq_one (hF.convex hx hy one_half_pos.le one_half_pos.le (add_halves 1))
    rw [Metric.mem_ball, dist_zero_right] at hball; linarith
  · intro hsub; refine StrictConvexSpace.of_norm_add_ne_two fun {x y} hx hy hne hsum ↦ hne ?_
    have hxy_ne : x + y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsum; norm_num at hsum
    obtain ⟨φ, hφ⟩ := exists_isNormingFunctional_of_ne_zero hxy_ne
    have hφ_sum : φ x + φ y = 2 := by rw [← map_add, hφ.apply_eq, hsum]
    have hφx : φ x = 1 := by linarith [(hφ.le_norm x).trans_eq hx, (hφ.le_norm y).trans_eq hy]
    let F : Set X := Metric.sphere (0 : X) 1 ∩ {z | φ z = 1}
    have hxF : x ∈ F := ⟨mem_sphere_zero_iff_norm.mpr hx, hφx⟩
    exact hsub F ⟨⟨x, hxF⟩, φ, hφ.norm_eq, rfl⟩ hxF
      ⟨mem_sphere_zero_iff_norm.mpr hy, show φ y = 1 by linarith⟩
/-- `F` is a point face iff `F` is a unit-sphere face of singleton form `{u}` (`‖u‖ = 1`). -/
theorem isPointFace_iff_exists_singleton {F : Set X} :
    IsPointFace F ↔ IsUnitSphereFace X F ∧ ∃ u ∈ Metric.sphere (0 : X) 1, F = {u} := by
  rw [isPointFace_iff]; refine ⟨fun ⟨hface, hfin⟩ ↦ ⟨hface, ?_⟩, ?_⟩
  · obtain ⟨-, φ, -, hF_eq⟩ := isUnitSphereFace_iff.mp hface
    obtain ⟨w, -, hw_span⟩ := finrank_eq_one_iff'.mp hfin; obtain ⟨u, hu⟩ := hface.nonempty
    refine ⟨u, hface.subset_sphere hu, Set.Subset.antisymm (fun y hy ↦ ?_) (by simp [hu])⟩
    obtain ⟨cu, hcu⟩ := hw_span ⟨u, Submodule.subset_span hu⟩
    obtain ⟨cy, hcy⟩ := hw_span ⟨y, Submodule.subset_span hy⟩
    have hu_eq : cu • (w : X) = u := congrArg Subtype.val hcu
    have hy_eq : cy • (w : X) = y := congrArg Subtype.val hcy
    have hcu_φ : cu * φ (w : X) = 1 := by
      have : φ u = 1 := by rw [hF_eq] at hu; exact hu.2
      simpa [map_smul, this] using congrArg φ hu_eq
    have hcy_φ : cy * φ (w : X) = 1 := by
      have : φ y = 1 := by rw [hF_eq] at hy; exact hy.2
      simpa [map_smul, this] using congrArg φ hy_eq
    have hw_φ : φ (w : X) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hcu_φ; exact zero_ne_one hcu_φ
    rw [Set.mem_singleton_iff, ← hy_eq, mul_right_cancel₀ hw_φ (hcy_φ.trans hcu_φ.symm), hu_eq]
  · rintro ⟨hface, u, hu, rfl⟩
    exact ⟨hface, finrank_span_singleton fun h0 ↦ by
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu; exact zero_ne_one hu⟩
section FiniteDimensional
variable [FiniteDimensional ℝ X]
/-- In a finite-dimensional real normed space, every unit-sphere face is compact. -/
theorem IsUnitSphereFace.isCompact {F : Set X} (hF : IsUnitSphereFace X F) : IsCompact F :=
  (isCompact_sphere (0 : X) 1).of_isClosed_subset hF.isClosed hF.subset_sphere
/-- In a finite-dimensional real normed space, `1 ≤ Module.finrank ℝ (Submodule.span ℝ F)`. -/
theorem IsUnitSphereFace.one_le_finrank_span {F : Set X} (hF : IsUnitSphereFace X F) :
    1 ≤ Module.finrank ℝ (Submodule.span ℝ F) := by
  obtain ⟨u, hu⟩ := hF.nonempty
  exact (finrank_span_singleton (fun h0 ↦ hF.zero_notMem (h0 ▸ hu))).symm.trans_le
    (Submodule.finrank_mono
      ((Submodule.span_singleton_le_iff_mem u (Submodule.span ℝ F)).mpr (Submodule.subset_span hu)))
/-- In a finite-dimensional real normed space, the linear span of a unit-sphere face `F` has
dimension `Module.finrank ℝ (vectorSpan ℝ F) + 1`. -/
theorem IsUnitSphereFace.finrank_span_eq_finrank_vectorSpan_add_one {F : Set X}
    (hF : IsUnitSphereFace X F) :
    Module.finrank ℝ (Submodule.span ℝ F) = Module.finrank ℝ (vectorSpan ℝ F) + 1 := by
  obtain ⟨⟨u₀, hu₀⟩, φ, -, hF_eq⟩ := hF
  have hφ_on : ∀ y ∈ F, φ y = 1 := fun y hy ↦ by rw [hF_eq] at hy; exact hy.2
  have hu₀_φ : φ u₀ = 1 := hφ_on u₀ hu₀
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hu₀_φ; exact zero_ne_one hu₀_φ
  have hsup : vectorSpan ℝ F ⊔ (ℝ ∙ u₀) = Submodule.span ℝ F := by
    apply le_antisymm
    · refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem u₀ (Submodule.span ℝ F)).mpr
        (Submodule.subset_span hu₀))
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
      exact sub_mem (Submodule.subset_span hx) (Submodule.subset_span hy)
    · rw [Submodule.span_le]; intro y hy
      simpa [sub_add_cancel] using Submodule.add_mem_sup (vsub_mem_vectorSpan ℝ hy hu₀)
        (Submodule.mem_span_singleton_self u₀)
  have hker : vectorSpan ℝ F ≤ LinearMap.ker φ.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩; dsimp only
    rw [vsub_eq_sub, SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    change φ x - φ y = 0; rw [hφ_on x hx, hφ_on y hy, sub_self]
  have hinf : vectorSpan ℝ F ⊓ (ℝ ∙ u₀) = ⊥ := by
    rw [eq_bot_iff]; intro w ⟨hw_vec, hw_u⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw_u
    have hk := hker hw_vec; rw [LinearMap.mem_ker] at hk
    have hc0 : c * φ u₀ = 0 := by simpa [map_smul] using hk
    rw [hu₀_φ, mul_one] at hc0; simp [hc0]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ F) (ℝ ∙ u₀)
  rwa [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hu₀_ne] at hadd
/-- In a finite-dimensional real normed space, every `φ : StrongDual ℝ X` of norm `1` attains `1`
on the unit sphere and hence cuts out a unit-sphere face. -/
theorem isUnitSphereFace_of_norm_eq_one {φ : StrongDual ℝ X} (hφ : ‖φ‖ = 1) :
    IsUnitSphereFace X (Metric.sphere (0 : X) 1 ∩ {x | φ x = 1}) := by
  have hnt : Nontrivial X := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hφ0 : φ = 0 := by ext x; rw [Subsingleton.elim x 0, map_zero]; rfl
    rw [hφ0, norm_zero] at hφ; exact zero_ne_one hφ
  obtain ⟨u, hu_s, hu_max⟩ := (isCompact_sphere (0 : X) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) φ.continuous.continuousOn
  have hu_nonneg : 0 ≤ φ u := by
    have hneg : -u ∈ Metric.sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp hu_s
    have hle := isMaxOn_iff.mp hu_max (-u) hneg; rw [map_neg] at hle; linarith
  have hbound : ∀ x : X, ‖φ x‖ ≤ φ u * ‖x‖ := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      have hneg_unit : -(‖x‖⁻¹ • x) ∈ Metric.sphere (0 : X) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp hunit
      have h2 : -φ (‖x‖⁻¹ • x) ≤ φ u := by simpa [map_neg] using isMaxOn_iff.mp hu_max _ hneg_unit
      have habs : |φ (‖x‖⁻¹ • x)| ≤ φ u := abs_le.mpr ⟨by linarith, isMaxOn_iff.mp hu_max _ hunit⟩
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at habs
      rw [Real.norm_eq_abs, ← mul_inv_cancel_left₀ hpos.ne' |φ x|, mul_comm]
      exact mul_le_mul_of_nonneg_right habs hpos.le
  have h1_le : 1 ≤ φ u := hφ ▸ φ.opNorm_le_bound hu_nonneg hbound
  have hu_le_1 : φ u ≤ 1 := by
    have h := φ.le_opNorm u
    rw [hφ, one_mul, mem_sphere_zero_iff_norm.mp hu_s, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  exact ⟨⟨u, hu_s, le_antisymm hu_le_1 h1_le⟩, φ, hφ, rfl⟩
/-- In a finite-dimensional real normed space, a unit-sphere face is maximal if and only if its
linear span has dimension `Module.finrank ℝ X`. -/
theorem isMaximalUnitSphereFace_iff_finrank_eq {F : Set X} :
    IsMaximalUnitSphereFace F ↔
      IsUnitSphereFace X F ∧ Module.finrank ℝ (Submodule.span ℝ F) = Module.finrank ℝ X := by
  rw [isMaximalUnitSphereFace_iff, Submodule.eq_top_iff_finrank_eq]

end FiniteDimensional
end UnitSphereFaceNormed
/-! ### 2. Non-degenerate Segments, Polygons, and 1D Compact Convex Sets -/
section NondegenerateSegmentModule
variable {X : Type*} [AddCommGroup X] [Module ℝ X]
/-- A subset `S ⊆ X` is a *non-degenerate segment* if `S = segment ℝ a b` for `a ≠ b`. -/
def IsNondegenerateSegment (S : Set X) : Prop := ∃ a b : X, a ≠ b ∧ S = segment ℝ a b
/-- Definitional expansion of `Papers.arxiv_2304_00550.IsNondegenerateSegment`. -/
theorem isNondegenerateSegment_def (S : Set X) :
    IsNondegenerateSegment S = ∃ a b : X, a ≠ b ∧ S = segment ℝ a b := by rfl
@[simp, grind =] theorem isNondegenerateSegment_iff {S : Set X} :
    IsNondegenerateSegment S ↔ ∃ a b : X, a ≠ b ∧ S = segment ℝ a b := by rfl
/-- No non-degenerate segment is a subsingleton. -/
theorem IsNondegenerateSegment.not_subsingleton {S : Set X} (hS : IsNondegenerateSegment S) :
    ¬ S.Subsingleton := by
  obtain ⟨a, b, hab, rfl⟩ := hS
  exact fun hsub ↦ hab (hsub (left_mem_segment ℝ a b) (right_mem_segment ℝ a b))
/-- The `vectorSpan` of any non-degenerate segment has `ℝ`-dimension `1`. -/
theorem IsNondegenerateSegment.finrank_vectorSpan_eq_one {S : Set X}
    (hS : IsNondegenerateSegment S) : Module.finrank ℝ (vectorSpan ℝ S) = 1 := by
  obtain ⟨a, b, hab, rfl⟩ := hS
  rw [← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
    vectorSpan_pair_rev]
  exact finrank_span_singleton (sub_ne_zero.mpr hab.symm)
end NondegenerateSegmentModule
section NondegenerateSegmentAndPolygonNormed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Compact convex sets whose `vectorSpan` has dimension `1` are non-degenerate segments. -/
theorem isNondegenerateSegment_of_isCompact_convex_finrank_eq_one {S : Set X}
    (hcomp : IsCompact S) (hconv : Convex ℝ S) (hfin : Module.finrank ℝ (vectorSpan ℝ S) = 1) :
    IsNondegenerateSegment S := by
  have hne : S.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hfin; exact zero_ne_one hfin
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨w, hw_ne, hw_span⟩ := finrank_eq_one_iff'.mp hfin
  have hw_val_ne : (w : X) ≠ 0 := fun h0 ↦ hw_ne (Subtype.ext h0)
  obtain ⟨φ, hφ⟩ := exists_isNormingFunctional_of_ne_zero hw_val_ne
  let ψ : StrongDual ℝ X := ‖(w : X)‖⁻¹ • φ
  have hψw : ψ (w : X) = 1 := by
    simp [ψ, hφ.apply_eq, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_val_ne)]
  have hparam : ∀ z ∈ affineSpan ℝ S, z = x₀ + (ψ z - ψ x₀) • (w : X) := fun z hz ↦ by
    have hdir : z - x₀ ∈ vectorSpan ℝ S :=
      direction_affineSpan ℝ S ▸ AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℝ S hx₀)
    obtain ⟨c, hc⟩ := hw_span ⟨z - x₀, hdir⟩
    have hzc : c • (w : X) = z - x₀ := congrArg Subtype.val hc
    have hc_eq : c = ψ z - ψ x₀ := by simpa [map_smul, map_sub, hψw] using congrArg ψ hzc
    rw [← hc_eq, hzc, add_sub_cancel]
  obtain ⟨a, haS, hamin⟩ := hcomp.exists_isMinOn ⟨x₀, hx₀⟩ ψ.continuous.continuousOn
  obtain ⟨b, hbS, hbmax⟩ := hcomp.exists_isMaxOn ⟨x₀, hx₀⟩ ψ.continuous.continuousOn
  have hab : a ≠ b := fun heq ↦ by
    have hsub : S.Subsingleton := fun y hy z hz ↦ by
      have hy_eq := le_antisymm
        ((isMaxOn_iff.mp hbmax y hy).trans_eq (heq ▸ rfl)) (isMinOn_iff.mp hamin y hy)
      have hz_eq := le_antisymm
        ((isMaxOn_iff.mp hbmax z hz).trans_eq (heq ▸ rfl)) (isMinOn_iff.mp hamin z hz)
      rw [hparam y (subset_affineSpan ℝ S hy), hparam z (subset_affineSpan ℝ S hz), hy_eq, hz_eq]
    have hbot : vectorSpan ℝ S = ⊥ := by
      rw [eq_bot_iff, vectorSpan_def, Submodule.span_le]; rintro _ ⟨y, hy, z, hz, rfl⟩
      simp [hsub hy hz]
    rw [hbot, finrank_bot] at hfin; exact zero_ne_one hfin
  refine ⟨a, b, hab, Set.Subset.antisymm (fun x hx ↦ ?_) (hconv.segment_subset haS hbS)⟩
  have hle₁ := isMinOn_iff.mp hamin x hx; have hle₂ := isMaxOn_iff.mp hbmax x hx
  have hlt : ψ a < ψ b := lt_of_le_of_ne (hle₁.trans hle₂) fun hψab ↦ hab <| by
    rw [hparam a (subset_affineSpan ℝ S haS), hparam b (subset_affineSpan ℝ S hbS), hψab]
  let θ : ℝ := (ψ x - ψ a) / (ψ b - ψ a)
  have hθ₁ : 0 ≤ 1 - θ := by
    rw [sub_nonneg, div_le_one (sub_pos.mpr hlt)]; exact sub_le_sub_right hle₂ _
  let z : X := (1 - θ) • a + θ • b
  have hz_seg : z ∈ segment ℝ a b :=
    ⟨1 - θ, θ, hθ₁, div_nonneg (sub_nonneg.mpr hle₁) (sub_nonneg.mpr hlt.le),
      sub_add_cancel 1 θ, rfl⟩
  have hz_aff := subset_affineSpan ℝ S (hconv.segment_subset haS hbS hz_seg)
  have hψz : ψ z = ψ x := by
    simp only [z, map_add, map_smul, smul_eq_mul, θ]
    have : ψ b - ψ a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp; ring
  exact (by rw [hparam z hz_aff, hparam x (subset_affineSpan ℝ S hx), hψz] : z = x) ▸ hz_seg
/-- In finite dimension, `F` is a segment face iff `F` is a non-degenerate segment face. -/
theorem isSegmentFace_iff_isNondegenerateSegment [FiniteDimensional ℝ X] {F : Set X} :
    IsSegmentFace F ↔ IsUnitSphereFace X F ∧ IsNondegenerateSegment F := by
  rw [isSegmentFace_iff]; refine ⟨fun ⟨hF, hfin⟩ ↦ ⟨hF, ?_⟩, fun ⟨hF, hseg⟩ ↦ ⟨hF, ?_⟩⟩
  · exact isNondegenerateSegment_of_isCompact_convex_finrank_eq_one hF.isCompact hF.convex
      (by have := hF.finrank_span_eq_finrank_vectorSpan_add_one; omega)
  · rw [hF.finrank_span_eq_finrank_vectorSpan_add_one, hseg.finrank_vectorSpan_eq_one]
/-- A *non-degenerate polygon* is a convex polytope with nonempty interior. -/
def IsNondegeneratePolygon (P : Set X) : Prop := Convex.IsPolytope P ∧ (interior P).Nonempty
/-- Definitional expansion of `Papers.arxiv_2304_00550.IsNondegeneratePolygon`. -/
theorem isNondegeneratePolygon_def (P : Set X) :
    IsNondegeneratePolygon P = (Convex.IsPolytope P ∧ (interior P).Nonempty) := by rfl
@[simp, grind =] theorem isNondegeneratePolygon_iff {P : Set X} :
    IsNondegeneratePolygon P ↔ Convex.IsPolytope P ∧ (interior P).Nonempty := by rfl
end NondegenerateSegmentAndPolygonNormed
/-! ### 3. Consistent Face Families and Pairwise Disjointness -/
section ConsistentFaceFamily
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
/-- A finite family `F : ι → Set X` is a *consistent face family* if each `F i` is a unit-sphere
face and there exist norm-one functionals `φ i` with `F i = Metric.sphere 0 1 ∩ {x | φ i x = 1}`
satisfying `∑ i, φ i = 0`. -/
def IsConsistentFaceFamily {ι : Type*} [Fintype ι] (F : ι → Set X) : Prop :=
  (∀ i, IsUnitSphereFace X (F i)) ∧
    ∃ φ : ι → StrongDual ℝ X,
      (∀ i, ‖φ i‖ = 1 ∧ F i = Metric.sphere (0 : X) 1 ∩ {x | φ i x = 1}) ∧ ∑ i, φ i = 0
/-- Definitional expansion of `Papers.arxiv_2304_00550.IsConsistentFaceFamily`. -/
theorem isConsistentFaceFamily_def {ι : Type*} [Fintype ι] (F : ι → Set X) :
    IsConsistentFaceFamily F =
      ((∀ i, IsUnitSphereFace X (F i)) ∧
        ∃ φ : ι → StrongDual ℝ X,
          (∀ i, ‖φ i‖ = 1 ∧ F i = Metric.sphere (0 : X) 1 ∩ {x | φ i x = 1}) ∧ ∑ i, φ i = 0) :=
  by rfl
@[simp, grind =] theorem isConsistentFaceFamily_iff {ι : Type*} [Fintype ι] {F : ι → Set X} :
    IsConsistentFaceFamily F ↔
      (∀ i, IsUnitSphereFace X (F i)) ∧
        ∃ φ : ι → StrongDual ℝ X,
          (∀ i, ‖φ i‖ = 1 ∧ F i = Metric.sphere (0 : X) 1 ∩ {x | φ i x = 1}) ∧ ∑ i, φ i = 0 :=
  by rfl
/-- If `F` is a consistent face family, `u i ∈ F i`, and `0 < r i`, then `0` belongs to
`fermatTorricelliSet (fun i ↦ r i • u i)`. -/
theorem zero_mem_fermatTorricelliSet_smul_of_isConsistentFaceFamily {ι : Type*} [Fintype ι]
    {F : ι → Set X} (hF : IsConsistentFaceFamily F) {u : ι → X} (hu : ∀ i, u i ∈ F i)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    0 ∈ fermatTorricelliSet (fun i ↦ r i • u i) := by
  obtain ⟨-, φ, hφ, hsum⟩ := hF
  refine mem_fermatTorricelliSet_of_norming (fun i ↦ (hφ i).1.le) (fun i ↦ ?_) hsum
  have hui := hu i; rw [(hφ i).2] at hui; rcases hui with ⟨hu_s, hu_φ⟩
  rw [mem_sphere_zero_iff_norm] at hu_s; change φ i (u i) = 1 at hu_φ
  rw [sub_zero, map_smul, smul_eq_mul, hu_φ, mul_one, norm_smul,
    Real.norm_of_nonneg (hr i).le, hu_s, mul_one]
/-- If `F` is a consistent face family and `u i ∈ F i` for every `i`, then `0` belongs to
`fermatTorricelliSet u`. -/
theorem zero_mem_fermatTorricelliSet_of_isConsistentFaceFamily {ι : Type*} [Fintype ι]
    {F : ι → Set X} (hF : IsConsistentFaceFamily F) {u : ι → X} (hu : ∀ i, u i ∈ F i) :
    0 ∈ fermatTorricelliSet u := by
  simpa using zero_mem_fermatTorricelliSet_smul_of_isConsistentFaceFamily hF hu
    (r := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
/-- Any three unit-sphere faces forming a consistent family are pairwise disjoint. -/
theorem pairwise_disjoint_of_isConsistentFaceFamily_fin_three {F : Fin 3 → Set X}
    (hF : IsConsistentFaceFamily F) : Pairwise (Disjoint on F) := by
  obtain ⟨hfaces, φ, hφ, hsum⟩ := hF
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
  have hsum_x : φ 0 x + φ 1 x + φ 2 x = 0 := by
    simpa [Fin.sum_univ_three] using DFunLike.congr_fun hsum x
  have hx_norm : ‖x‖ = 1 := (hfaces i).norm_eq_one hxi
  have hφi : φ i x = 1 := by rw [(hφ i).2] at hxi; exact hxi.2
  have hφj : φ j x = 1 := by rw [(hφ j).2] at hxj; exact hxj.2
  have hbound : ∀ k : Fin 3, -1 ≤ φ k x := fun k ↦ by
    have h := (φ k).le_opNorm x
    rw [(hφ k).1, one_mul, hx_norm, Real.norm_eq_abs] at h
    linarith [neg_abs_le (φ k x)]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hφi hφj
  all_goals first | linarith [hbound 0] | linarith [hbound 1] | linarith [hbound 2]

end ConsistentFaceFamily

/-! ### 4. Fermat Cone Bridges, Uniqueness Criteria, Segment Rigidity, and Sharpness -/

section ConeBridgesAndRemark
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma inv_norm_smul_mem_sphere_inter {φ : StrongDual ℝ X} {z : X} (hz : 0 < ‖z‖)
    (hφz : φ z = ‖z‖) : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : X) 1 ∩ {x | φ x = 1} :=
  ⟨by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le),
      inv_mul_cancel₀ hz.ne'],
    by change φ (‖z‖⁻¹ • z) = 1; rw [map_smul, smul_eq_mul, hφz, inv_mul_cancel₀ hz.ne']⟩

/-- If `F = Metric.sphere 0 1 ∩ {x | φ x = 1}` with `‖φ‖ = 1`, `u ∈ intrinsicInterior ℝ F`, `0 < r`,
and `v ∈ Submodule.span ℝ F`, then `t • v ∈ fermatCone (r • u) φ` eventually near `0`. -/
theorem eventually_smul_mem_fermatCone_of_mem_intrinsicInterior {F : Set X} {φ : StrongDual ℝ X}
    {u v : X} {r : ℝ} (hφ : ‖φ‖ = 1) (hF_eq : F = Metric.sphere (0 : X) 1 ∩ {x | φ x = 1})
    (hu : u ∈ intrinsicInterior ℝ F) (hr : 0 < r) (hv : v ∈ Submodule.span ℝ F) :
    ∀ᶠ t : ℝ in nhds 0, t • v ∈ fermatCone (r • u) φ := by
  have huF : u ∈ F := intrinsicInterior_subset hu
  have hF : IsUnitSphereFace X F := ⟨⟨u, huF⟩, φ, hφ, hF_eq⟩
  have hu_span : u ∈ Submodule.span ℝ F := Submodule.subset_span huF
  have hu_φ : φ u = 1 := by rw [hF_eq] at huF; exact huF.2
  let c : ℝ → ℝ := fun t ↦ 1 - (t / r) * φ v
  have hc_cont : Continuous c := by fun_prop
  have hc0 : c 0 = 1 := by simp [c]
  have hc_pos := (hc_cont.tendsto' 0 1 hc0).eventually (lt_mem_nhds zero_lt_one)
  let z : ℝ → X := fun t ↦ (c t)⁻¹ • (u - (t / r) • v)
  have hz_cont : ContinuousAt z 0 := (hc_cont.continuousAt.inv₀ (hc0 ▸ one_ne_zero)).smul
    (continuousAt_const.sub ((continuousAt_id.div_const r).smul continuousAt_const))
  have hz0 : z 0 = u := by simp [z, hc0]
  have hz_ev := (hz0 ▸ hz_cont.tendsto).eventually
    (TauCeti.mem_intrinsicInterior_iff_eventually.mp hu).2
  filter_upwards [hc_pos, hz_ev] with t hct hzt_imp
  have hzt_span : z t ∈ Submodule.span ℝ F :=
    Submodule.smul_mem _ _ (sub_mem hu_span (Submodule.smul_mem _ _ hv))
  have hzt_φ : φ (z t) = 1 := by
    simp only [z, map_smul, map_sub, smul_eq_mul, hu_φ]; exact inv_mul_cancel₀ hct.ne'
  have hzt_aff : z t ∈ affineSpan ℝ F := by
    have hmem : z t ∈ {x ∈ (Submodule.span ℝ F : Set X) | φ x = 1} := ⟨hzt_span, hzt_φ⟩
    rwa [hF.span_inter_hyperplane_eq_affineSpan hF_eq] at hmem
  have hdecomp : r • u - t • v = (r * c t) • z t := by
    simp only [z, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hct.ne', mul_one, smul_sub, smul_smul, mul_div_cancel₀ t hr.ne']
  rw [mem_fermatCone_iff, hdecomp, map_smul, smul_eq_mul, hzt_φ, mul_one, norm_smul,
    Real.norm_of_nonneg (mul_pos hr hct).le, hF.norm_eq_one (hzt_imp hzt_aff), mul_one]
/-- If both `v` and `-v` belong to `fermatCone y φ` with `‖v‖ < ‖y‖`, then `v` belongs to the
linear span of `Metric.sphere 0 1 ∩ {x | φ x = 1}`. -/
theorem mem_span_face_of_mem_fermatCone_neg_and_pos {φ : StrongDual ℝ X} {y v : X}
    (hv : ‖v‖ < ‖y‖) (hv_pos : v ∈ fermatCone y φ) (hv_neg : -v ∈ fermatCone y φ) :
    v ∈ Submodule.span ℝ (Metric.sphere (0 : X) 1 ∩ {x | φ x = 1}) := by
  rw [mem_fermatCone_iff] at hv_pos hv_neg; rw [sub_neg_eq_add] at hv_neg
  let F : Set X := Metric.sphere (0 : X) 1 ∩ {x | φ x = 1}
  have hpos₁ : 0 < ‖y - v‖ := by
    linarith [show ‖y‖ ≤ ‖y - v‖ + ‖v‖ by simpa [sub_add_cancel] using norm_add_le (y - v) v]
  have hpos₂ : 0 < ‖y + v‖ := by
    linarith [show ‖y‖ ≤ ‖y + v‖ + ‖v‖ by
      simpa [add_sub_cancel_right, norm_neg] using norm_add_le (y + v) (-v)]
  have hu₁ := inv_norm_smul_mem_sphere_inter hpos₁ hv_pos
  have hu₂ := inv_norm_smul_mem_sphere_inter hpos₂ hv_neg
  have hyv₁ : y - v ∈ Submodule.span ℝ F :=
    smul_inv_smul₀ hpos₁.ne' (y - v) ▸ Submodule.smul_mem _ ‖y - v‖ (Submodule.subset_span hu₁)
  have hyv₂ : y + v ∈ Submodule.span ℝ F :=
    smul_inv_smul₀ hpos₂.ne' (y + v) ▸ Submodule.smul_mem _ ‖y + v‖ (Submodule.subset_span hu₂)
  have hident : (1 / 2 : ℝ) • ((y + v) - (y - v)) = v := by
    rw [add_sub_sub_cancel, ← two_smul ℝ v, smul_smul]; norm_num
  exact hident ▸ Submodule.smul_mem _ _ (sub_mem hyv₂ hyv₁)
/-- Since maximal unit-sphere faces have linear span `⊤`, the intersection of the linear spans of a
family of faces coincides with the intersection over its non-maximal faces. -/
theorem iInf_span_eq_iInf_nonmaximal {ι : Type*} (F : ι → Set X) :
    (⨅ i, Submodule.span ℝ (F i)) =
      ⨅ (i : ι) (_ : ¬ IsMaximalUnitSphereFace (F i)), Submodule.span ℝ (F i) := by
  refine le_antisymm (le_iInf₂ fun i _ ↦ iInf_le _ i) (le_iInf fun i ↦ ?_)
  by_cases hi : IsMaximalUnitSphereFace (F i) <;> [ (rw [hi.2]; exact le_top); exact iInf₂_le i hi ]
/-- For any nonempty family consisting entirely of maximal unit-sphere faces, there exists a
one-dimensional subspace contained in the linear span of every face in the family. -/
theorem exists_line_of_forall_isMaximalUnitSphereFace {ι : Type*} [Nonempty ι] {F : ι → Set X}
    (hmax : ∀ i, IsMaximalUnitSphereFace (F i)) :
    ∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧ ∀ i, L ≤ Submodule.span ℝ (F i) := by
  let i₀ : ι := Classical.arbitrary ι; obtain ⟨u, hu⟩ := (hmax i₀).1.nonempty
  have hu_ne : u ≠ 0 := fun h0 ↦ (hmax i₀).1.zero_notMem (h0 ▸ hu)
  exact ⟨ℝ ∙ u, finrank_span_singleton hu_ne, fun i ↦ by rw [(hmax i).2]; exact le_top⟩
end ConeBridgesAndRemark
section UniquenessEvenAndSharpness
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private lemma exists_mem_openSegment_notMem_range {ι : Type*} [Finite ι] (p : ι → X)
    {a b : X} (hab : a ≠ b) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, (1 - θ) • a + θ • b ∉ Set.range p := by
  let f : ℝ → X := fun θ ↦ (1 - θ) • a + θ • b
  have hinj : Function.Injective f := fun θ₁ θ₂ hθ ↦ by
    have hsub : (θ₁ - θ₂) • (b - a) = 0 :=
      (by simp only [f]; module : (θ₁ - θ₂) • (b - a) = f θ₁ - f θ₂).trans (sub_eq_zero.mpr hθ)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hab.symm))
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hz⟩ :=
    (((Set.Ioo_infinite zero_lt_one).image hinj.injOn).sdiff (Set.finite_range p)).nonempty
  exact ⟨θ, hθ, hz⟩
private lemma mem_fermatCone_of_sub_eq_pos_smul {F : Set X} (hF : IsUnitSphereFace X F)
    {φ : StrongDual ℝ X} (hF_eq : F = Metric.sphere (0 : X) 1 ∩ {x | φ x = 1})
    {x y z : X} {r : ℝ} (hr : 0 ≤ r) (hz : z ∈ F) (hsub : x - y = r • z) :
    y ∈ fermatCone x φ := by
  have hφz : φ z = 1 := by rw [hF_eq] at hz; exact hz.2
  rw [mem_fermatCone_iff, hsub, map_smul, smul_eq_mul, hφz, mul_one, norm_smul,
    Real.norm_of_nonneg hr, hF.norm_eq_one hz, mul_one]
private lemma mem_fermatCone_neg_of_sub_eq_neg_pos_smul {F : Set X} (hF : IsUnitSphereFace X F)
    {φ : StrongDual ℝ X} (hF_eq : F = Metric.sphere (0 : X) 1 ∩ {x | φ x = 1})
    {x y z : X} {r : ℝ} (hr : 0 ≤ r) (hz : z ∈ F) (hsub : x - y = -(r • z)) :
    y ∈ fermatCone x (-φ) := by
  have hφz : φ z = 1 := by rw [hF_eq] at hz; exact hz.2
  rw [mem_fermatCone_iff, hsub]; change -φ (-(r • z)) = ‖-(r • z)‖
  rw [map_neg, neg_neg, map_smul, smul_eq_mul, hφz, mul_one, norm_neg, norm_smul,
    Real.norm_of_nonneg hr, hF.norm_eq_one hz, mul_one]

/-- In a strictly convex real normed space, every non-collinear finite family `p : ι → X` has at
most one Fermat--Torricelli point. -/
theorem subsingleton_fermatTorricelliSet_of_not_collinear [StrictConvexSpace ℝ X]
    {ι : Type*} [Fintype ι] {p : ι → X} (hcol : ¬ Collinear ℝ (Set.range p)) :
    (fermatTorricelliSet p).Subsingleton := by
  intro a ha b hb; by_contra hab; have hab_ne : a ≠ b := hab
  obtain ⟨θ, hθ, hx₀_notMem⟩ := exists_mem_openSegment_notMem_range p hab_ne
  let x₀ : X := (1 - θ) • a + θ • b
  have hx₀_ft : x₀ ∈ fermatTorricelliSet p := (convex_fermatTorricelliSet p) ha hb
    (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
  have hx₀_ne : ∀ i, x₀ ≠ p i := fun i h ↦ hx₀_notMem ⟨i, h.symm⟩
  have hax₀ : a ≠ x₀ := fun h ↦ by
    have hsmul : θ • (b - a) = 0 :=
      (by simp only [x₀]; module : θ • (b - a) = x₀ - a).trans (sub_eq_zero.mpr h.symm)
    exact hθ.1.ne' ((smul_eq_zero.mp hsmul).resolve_right (sub_ne_zero.mpr hab_ne.symm))
  obtain ⟨φ, hφ, hsum⟩ := (mem_fermatTorricelliSet_iff_exists_norming hx₀_ne).mp hx₀_ft
  have hcone := fermatTorricelliSet_eq_iInter_fermatCone hx₀_ft hφ hsum
  have ha_cone : ∀ i, φ i (p i - a) = ‖p i - a‖ := fun i ↦
    mem_fermatCone_iff.mp (Set.mem_iInter.mp (hcone ▸ ha) i)
  apply hcol; rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨x₀, a - x₀, ?_⟩
  rintro _ ⟨i, rfl⟩; have hpi_pos : 0 < ‖p i - x₀‖ := norm_sub_pos_iff.mpr (hx₀_ne i).symm
  let u : X := ‖p i - x₀‖⁻¹ • (p i - x₀)
  let Fi : Set X := Metric.sphere (0 : X) 1 ∩ {z | φ i z = 1}
  have hu_Fi : u ∈ Fi := inv_norm_smul_mem_sphere_inter hpi_pos (hφ i).apply_eq
  have hF_sub : Fi.Subsingleton := strictConvexSpace_iff_forall_isUnitSphereFace_subsingleton.mp
    inferInstance Fi ⟨⟨u, hu_Fi⟩, φ i, (hφ i).norm_eq, rfl⟩
  have hpia_eq : p i - a = ‖p i - a‖ • u := by
    rcases eq_or_ne (p i - a) 0 with h0 | hne
    · simp [h0]
    · have hpos : 0 < ‖p i - a‖ := norm_pos_iff.mpr hne
      have hw_Fi := inv_norm_smul_mem_sphere_inter hpos (ha_cone i)
      exact (smul_inv_smul₀ hpos.ne' (p i - a)).symm.trans
        (congrArg (‖p i - a‖ • ·) (hF_sub hw_Fi hu_Fi))
  have hpix₀_eq : p i - x₀ = ‖p i - x₀‖ • u := (smul_inv_smul₀ hpi_pos.ne' (p i - x₀)).symm
  have hdiff : a - x₀ = (‖p i - x₀‖ - ‖p i - a‖) • u :=
    (by abel : a - x₀ = (p i - x₀) - (p i - a)).trans
      ((congrArg₂ (· - ·) hpix₀_eq hpia_eq).trans (sub_smul _ _ _).symm)
  have hc_ne : ‖p i - x₀‖ - ‖p i - a‖ ≠ 0 := fun hc0 ↦ by
    rw [hc0, zero_smul] at hdiff; exact hax₀ (sub_eq_zero.mp hdiff)
  refine ⟨‖p i - x₀‖ * (‖p i - x₀‖ - ‖p i - a‖)⁻¹, ?_⟩
  rw [vadd_eq_add, hdiff, smul_smul, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one, ← hpix₀_eq,
    sub_add_cancel]
private lemma exists_injective_even_not_collinear_not_subsingleton {n : ℕ}
    (hn : 4 ≤ n) (heven : Even n) (hnot : ¬ StrictConvexSpace ℝ X) :
    ∃ p : Fin n → X, Function.Injective p ∧ ¬ Collinear ℝ (Set.range p) ∧
      ¬ (fermatTorricelliSet p).Subsingleton := by
  rw [strictConvexSpace_iff_forall_isUnitSphereFace_subsingleton] at hnot; push Not at hnot
  obtain ⟨F, hF, a, ha, b, hb, hab⟩ := hnot
  obtain ⟨-, φ, hφ_norm, hF_eq⟩ := isUnitSphereFace_iff.mp hF
  obtain ⟨m, rfl⟩ := heven; have hm : 2 ≤ m := by omega
  let mR : ℝ := (m : ℝ) + 1; have hmR_pos : 0 < mR := by positivity
  let t : Fin m → ℝ := fun j ↦ ((j : ℝ) + 1) / mR
  let u : Fin m → X := fun j ↦ (1 - t j) • a + t j • b
  have hu_mem : ∀ j, u j ∈ F := fun j ↦ by
    have hj2 : 0 ≤ 1 - t j := by
      rw [sub_nonneg, div_le_one hmR_pos]
      have hlt_m : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
      dsimp [mR]; linarith
    exact hF.convex ha hb hj2 (div_nonneg (by positivity) hmR_pos.le) (sub_add_cancel 1 (t j))
  have hu_φ : ∀ j, φ (u j) = 1 := fun j ↦ by have h := hu_mem j; rw [hF_eq] at h; exact h.2
  have hu_inj : Function.Injective u := fun j k hjk ↦ by
    have hsub : (t j - t k) • (b - a) = 0 :=
      (by simp only [u]; module : (t j - t k) • (b - a) = u j - u k).trans (sub_eq_zero.mpr hjk)
    have htk := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hab.symm))
    exact Fin.ext (Nat.cast_injective (add_right_cancel ((div_left_inj₀ hmR_pos.ne').mp htk)))
  let q : Fin m ⊕ Fin m → X := Sum.elim u (fun j ↦ -u j)
  let ψ : Fin m ⊕ Fin m → StrongDual ℝ X := Sum.elim (fun _ ↦ φ) (fun _ ↦ -φ)
  have hq_inj : Function.Injective q := by
    rintro (j | j) (k | k) hjk
    · exact congrArg Sum.inl (hu_inj hjk)
    · have h1 := congrArg φ hjk; simp only [q, Sum.elim_inl, Sum.elim_inr, map_neg, hu_φ] at h1
      linarith
    · have h1 := congrArg φ hjk; simp only [q, Sum.elim_inl, Sum.elim_inr, map_neg, hu_φ] at h1
      linarith
    · exact congrArg Sum.inr (hu_inj (neg_injective hjk))
  let e : Fin (m + m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm; let p : Fin (m + m) → X := q ∘ e
  have hnot_col : ¬ Collinear ℝ (Set.range p) := by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ,
      collinear_iff_exists_forall_eq_smul_vadd]
    rintro ⟨p₀, v, hline⟩; let j₀ : Fin m := ⟨0, by omega⟩; let j₁ : Fin m := ⟨1, by omega⟩
    obtain ⟨r₁, hr₁⟩ := hline (u j₀) ⟨Sum.inl j₀, rfl⟩
    obtain ⟨r₂, hr₂⟩ := hline (-u j₀) ⟨Sum.inr j₀, rfl⟩
    obtain ⟨r₃, hr₃⟩ := hline (u j₁) ⟨Sum.inl j₁, rfl⟩
    have hφ₁ : r₁ * φ v + φ p₀ = 1 := by
      simpa [vadd_eq_add, map_add, map_smul, hu_φ] using (congrArg φ hr₁).symm
    have hφ₂ : r₂ * φ v + φ p₀ = -1 := by
      simpa [vadd_eq_add, map_add, map_smul, map_neg, hu_φ] using (congrArg φ hr₂).symm
    have hφ₃ : r₃ * φ v + φ p₀ = 1 := by
      simpa [vadd_eq_add, map_add, map_smul, hu_φ] using (congrArg φ hr₃).symm
    have hφv_ne : φ v ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hφ₁ hφ₂; linarith
    have hr_eq : r₃ = r₁ := sub_eq_zero.mp
      ((mul_eq_zero.mp (show (r₃ - r₁) * φ v = 0 by linarith)).resolve_right hφv_ne)
    exact absurd (congrArg Fin.val (hu_inj (by rw [hr₃, hr_eq, ← hr₁] : u j₁ = u j₀)))
      (by simp [j₀, j₁])
  have hψ_norm : ∀ s, IsNormingFunctional (ψ s) (q s - 0) := by
    rintro (j | j) <;> rw [isNormingFunctional_iff]
    · exact ⟨hφ_norm, by dsimp [ψ, q]; rw [sub_zero, hu_φ, hF.norm_eq_one (hu_mem j)]⟩
    · refine ⟨by dsimp [ψ]; rw [norm_neg, hφ_norm], ?_⟩; change -φ (-u j - 0) = ‖-u j - 0‖
      rw [sub_zero, map_neg, neg_neg, hu_φ, norm_neg, hF.norm_eq_one (hu_mem j)]
  have hψ_sum : ∑ s, ψ s = 0 := by simp [ψ, Fintype.sum_sum_type]
  have h0_mem : 0 ∈ fermatTorricelliSet q := mem_fermatTorricelliSet_of_norming
    (fun s ↦ (hψ_norm s).norm_eq.le) (fun s ↦ (hψ_norm s).apply_eq) hψ_sum
  have hcone_q := fermatTorricelliSet_eq_iInter_fermatCone h0_mem hψ_norm hψ_sum
  let δ : ℝ := 1 / (2 * mR); have hδ_pos : 0 < δ := by positivity
  let y : X := δ • (b - a); have hy_ne : y ≠ 0 := smul_ne_zero hδ_pos.ne' (sub_ne_zero.mpr hab.symm)
  have hy_mem : y ∈ fermatTorricelliSet q := by
    rw [hcone_q, Set.mem_iInter]; rintro (j | j) <;> dsimp [ψ, q]
    · have hid : u j - y = (1 - (t j - δ)) • a + (t j - δ) • b := by simp only [u, y]; module
      have h1 : 0 ≤ t j - δ := by
        dsimp [t, δ]; rw [sub_nonneg, div_le_div_iff₀ (by positivity) hmR_pos]
        nlinarith [Nat.cast_nonneg (α := ℝ) j.1, hmR_pos]
      have h2 : 0 ≤ 1 - (t j - δ) := by
        have hlt_m : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
        linarith [(div_le_one hmR_pos).mpr (by dsimp [mR]; linarith : (j : ℝ) + 1 ≤ mR), hδ_pos]
      exact mem_fermatCone_of_sub_eq_pos_smul hF hF_eq zero_le_one
        (hid ▸ hF.convex ha hb h2 h1 (sub_add_cancel 1 (t j - δ))) (one_smul ℝ _).symm
    · have hid : u j + y = (1 - (t j + δ)) • a + (t j + δ) • b := by simp only [u, y]; module
      have h1 : 0 ≤ t j + δ := add_nonneg (div_nonneg (by positivity) hmR_pos.le) hδ_pos.le
      have h2 : 0 ≤ 1 - (t j + δ) := by
        rw [sub_nonneg]
        have hlt_m : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
        calc t j + δ = (2 * ((j : ℝ) + 1) + 1) / (2 * mR) := by dsimp [t, δ]; field_simp
          _ ≤ (2 * mR) / (2 * mR) :=
            div_le_div_of_nonneg_right (by dsimp [mR]; linarith) (by positivity)
          _ = 1 := div_self (by positivity)
      exact mem_fermatCone_neg_of_sub_eq_neg_pos_smul hF hF_eq zero_le_one
        (hid ▸ hF.convex ha hb h2 h1 (sub_add_cancel 1 (t j + δ))) (by rw [one_smul]; abel)
  refine ⟨p, hq_inj.comp e.injective, hnot_col, ?_⟩
  rw [fermatTorricelliSet_comp_equiv q e]; exact fun hsub ↦ hy_ne (hsub hy_mem h0_mem)
/-- For any even `n ≥ 4`, every non-collinear `n`-tuple in `X` has at most one Fermat--Torricelli
point if and only if `X` is strictly convex. -/
theorem forall_tuple_subsingleton_fermatTorricelli_even_iff {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (∀ p : Fin n → X, ¬ Collinear ℝ (Set.range p) → (fermatTorricelliSet p).Subsingleton) ↔
      StrictConvexSpace ℝ X := by
  refine ⟨fun h ↦ ?_, fun _ p hp ↦ subsingleton_fermatTorricelliSet_of_not_collinear hp⟩
  by_contra hnot
  obtain ⟨p, -, hcol, hsub⟩ := exists_injective_even_not_collinear_not_subsingleton hn heven hnot
  exact hsub (h p hcol)
/-- For any even `n ≥ 4`, every non-collinear `n`-element `Finset` in `X` has at most one
Fermat--Torricelli point if and only if `X` is strictly convex. -/
theorem forall_finset_subsingleton_fermatTorricelli_even_iff {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (∀ A : Finset X, A.card = n → ¬ Collinear ℝ (A : Set X) →
      (fermatTorricelliFinset A).Subsingleton) ↔ StrictConvexSpace ℝ X := by
  refine ⟨fun h ↦ ?_, fun _ A _ hcol ↦ ?_⟩
  · by_contra hnot
    obtain ⟨p, hp_inj, hcol, hsub⟩ :=
      exists_injective_even_not_collinear_not_subsingleton hn heven hnot
    let emb : Fin n ↪ X := ⟨p, hp_inj⟩; let A : Finset X := Finset.univ.map emb
    have hcoe : (A : Set X) = Set.range p := by ext x; simp [A, emb]
    exact hsub ((fermatTorricelliFinset_map_eq emb) ▸ h A (by simp [A]) (hcoe ▸ hcol))
  · rw [fermatTorricelliFinset_def]
    exact subsingleton_fermatTorricelliSet_of_not_collinear
      (by simpa [Subtype.range_coe_subtype] using hcol)
/-- For `k > 0`, every strictly ordered collinear `2k`-tuple `p` has `fermatTorricelliSet p` equal
to `segment ℝ (p ⟨k - 1, _⟩) (p ⟨k, _⟩)` iff `X` is strictly convex. -/
theorem forall_even_collinear_eq_segment_iff_strictConvexSpace {k : ℕ} (hk : 0 < k) :
    (∀ p : Fin (2 * k) → X, IsStrictlyOrderedAlongLine p →
      fermatTorricelliSet p = segment ℝ (p ⟨k - 1, by omega⟩) (p ⟨k, by omega⟩)) ↔
      StrictConvexSpace ℝ X := by
  refine ⟨fun hall ↦ ?_,
    fun _ p hp ↦ fermatTorricelliSet_even_collinear_of_strictConvexSpace hp.isOrderedAlongLine hk⟩
  by_contra hnot; rw [strictConvexSpace_iff_forall_isUnitSphereFace_subsingleton] at hnot
  push Not at hnot; obtain ⟨F, hF, a, ha, b, hb, hab⟩ := hnot
  obtain ⟨-, φ, hφ_norm, hF_eq⟩ := isUnitSphereFace_iff.mp hF
  have ha_φ : φ a = 1 := by rw [hF_eq] at ha; exact ha.2
  have hb_φ : φ b = 1 := by rw [hF_eq] at hb; exact hb.2
  let u : X := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hu_F : u ∈ F := hF.convex ha hb one_half_pos.le one_half_pos.le (add_halves 1)
  have hu_norm : ‖u‖ = 1 := hF.norm_eq_one hu_F
  have hu_φ : φ u = 1 := by rw [hF_eq] at hu_F; exact hu_F.2
  have hu_ne : u ≠ 0 := fun h0 ↦ hF.zero_notMem (h0 ▸ hu_F)
  let t : Fin (2 * k) → ℝ := fun i ↦ if i.1 < k then (i.1 : ℝ) - k else (i.1 : ℝ) - k + 1
  let p : Fin (2 * k) → X := fun i ↦ 0 + t i • u
  have ht_strict : StrictMono t := fun i j hij ↦ by
    change i.1 < j.1 at hij; have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    dsimp [t]; split_ifs <;> linarith
  have hp_strict := isStrictlyOrderedAlongLine_iff.mpr ⟨0, u, t, hu_ne, ht_strict, fun _ ↦ rfl⟩
  let ψ : Fin (2 * k) → StrongDual ℝ X := fun i ↦ if i.1 < k then -φ else φ
  have hψ_norm : ∀ i, IsNormingFunctional (ψ i) (p i - 0) := fun i ↦ by
    rw [isNormingFunctional_iff]; dsimp [ψ, p, t]; split_ifs with hi
    · have hR : (i.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hi
      refine ⟨by rw [norm_neg, hφ_norm], ?_⟩
      change -φ (0 + ((i.1 : ℝ) - k) • u - 0) = ‖0 + ((i.1 : ℝ) - k) • u - 0‖
      rw [zero_add, sub_zero, map_smul, smul_eq_mul, hu_φ, mul_one, norm_smul, Real.norm_eq_abs,
        hu_norm, mul_one, abs_of_neg (by linarith)]
    · have hR : (k : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.le_of_not_lt hi
      exact ⟨hφ_norm, by rw [zero_add, sub_zero, map_smul, smul_eq_mul, hu_φ, mul_one, norm_smul,
        Real.norm_of_nonneg (by linarith), hu_norm, mul_one]⟩
  have hψ_sum : ∑ i, ψ i = 0 := by
    let e := finSumFinEquiv.trans (Fin.castOrderIso (two_mul k).symm).toEquiv
    rw [← Equiv.sum_comp e ψ, Fintype.sum_sum_type]
    have hleft : ∀ j : Fin k, ψ (e (Sum.inl j)) = -φ := fun j ↦ by
      have hj : (e (Sum.inl j)).1 = j.1 := by simp [e]
      dsimp [ψ]; split_ifs with h <;> [rfl; omega]
    have hright : ∀ j : Fin k, ψ (e (Sum.inr j)) = φ := fun j ↦ by
      have hj : (e (Sum.inr j)).1 = j.1 + k := by simp [e]
      dsimp [ψ]; split_ifs with h <;> [omega; rfl]
    simp [hleft, hright]
  have h0_mem := mem_fermatTorricelliSet_of_norming
    (fun i ↦ (hψ_norm i).norm_eq.le) (fun i ↦ (hψ_norm i).apply_eq) hψ_sum
  have hcone := fermatTorricelliSet_eq_iInter_fermatCone h0_mem hψ_norm hψ_sum
  let w : X := (1 / 2 : ℝ) • (b - a)
  have hcombo : ∀ {c : X}, c ∈ F → ∀ {r : ℝ}, 1 ≤ r → ((r - 1) / r) • u + (1 / r) • c ∈ F :=
    fun {c} hc {r} hr ↦ hF.convex hu_F hc (div_nonneg (by linarith) (by linarith))
      (div_nonneg zero_le_one (by linarith))
      (by have : (0 : ℝ) < r := by linarith
          field_simp; ring)
  have hw_ft : w ∈ fermatTorricelliSet p := by
    rw [hcone, Set.mem_iInter]; intro i; dsimp [ψ, p, t]; split_ifs with hi
    · let r : ℝ := (k : ℝ) - i.1; have hR : (i.1 : ℝ) + 1 ≤ k := by exact_mod_cast hi
      have hr1 : 1 ≤ r := by dsimp [r]; linarith
      have hr_pos : 0 < r := by linarith
      refine mem_fermatCone_neg_of_sub_eq_neg_pos_smul hF hF_eq hr_pos.le (hcombo hb hr1) ?_
      exact (by dsimp [r]; simp only [u, w]; module :
        0 + ((i.1 : ℝ) - k) • u - w = -((r - 1) • u + b)).trans
        (by simp only [smul_add, smul_smul, mul_div_cancel₀ _ hr_pos.ne', one_smul])
    · let r : ℝ := (i.1 : ℝ) - k + 1
      have hR : (k : ℝ) ≤ i.1 := by exact_mod_cast Nat.le_of_not_lt hi
      have hr1 : 1 ≤ r := by dsimp [r]; linarith
      have hr_pos : 0 < r := by linarith
      refine mem_fermatCone_of_sub_eq_pos_smul hF hF_eq hr_pos.le (hcombo ha hr1) ?_
      exact (by dsimp [r]; simp only [u, w]; module :
        0 + ((i.1 : ℝ) - k + 1) • u - w = (r - 1) • u + a).trans
        (by simp only [smul_add, smul_smul, mul_div_cancel₀ _ hr_pos.ne', one_smul])
  have hw_not_seg : w ∉ segment ℝ (p ⟨k - 1, by omega⟩) (p ⟨k, by omega⟩) := by
    have hp₁ : p ⟨k - 1, by omega⟩ = -u := by
      dsimp [p, t]; split_ifs with h <;> [(rw [zero_add, Nat.cast_sub hk]; module); omega]
    have hp₂ : p ⟨k, by omega⟩ = u := by
      dsimp [p, t]; split_ifs with h <;> [omega; (rw [zero_add]; module)]
    rw [hp₁, hp₂, segment_eq_image]; rintro ⟨θ, -, hθ⟩
    have hφw : φ w = 0 := by dsimp [w]; rw [map_smul, map_sub, hb_φ, ha_φ, sub_self, smul_zero]
    have h := congrArg φ hθ; dsimp only at h
    have hθ_half : θ = 1 / 2 := by
      rw [show φ ((1 - θ) • (-u) + θ • u) = 2 * θ - 1 by
        simp [map_add, map_smul, map_neg, hu_φ]; ring, hφw] at h; linarith
    dsimp only at hθ; rw [hθ_half] at hθ
    exact hab (sub_eq_zero.mp
      ((smul_eq_zero.mp (hθ.symm.trans (by module))).resolve_left (by norm_num))).symm
  exact hw_not_seg (hall p hp_strict ▸ hw_ft)
end UniquenessEvenAndSharpness
section UniquenessOddAndSegmentRigidity
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- If `fermatTorricelliSet p` is not a subsingleton in a finite-dimensional real normed space,
then there exists a consistent face family `F : ι → Set X` such that
`vectorSpan ℝ (fermatTorricelliSet p) ≤ ⨅ i, Submodule.span ℝ (F i)`. -/
theorem exists_isConsistentFaceFamily_vectorSpan_le_iInf {ι : Type*} [Fintype ι] {p : ι → X}
    (hp : ¬ (fermatTorricelliSet p).Subsingleton) :
    ∃ F : ι → Set X, IsConsistentFaceFamily F ∧
      vectorSpan ℝ (fermatTorricelliSet p) ≤ ⨅ i, Submodule.span ℝ (F i) := by
  let K : Set X := fermatTorricelliSet p; have hK_conv : Convex ℝ K := convex_fermatTorricelliSet p
  obtain ⟨c, hc⟩ := (fermatTorricelliSet_nonempty p).intrinsicInterior hK_conv
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hp
  have hy_ex : ∃ y ∈ K, y ≠ c := by
    by_cases hac : a = c <;> [exact ⟨b, hb, hac ▸ hab.symm⟩; exact ⟨a, ha, hac⟩]
  obtain ⟨y, hyK, hyc⟩ := hy_ex; let g : ℝ → X := fun θ ↦ (1 - θ) • c + θ • y
  have hg_inj : Function.Injective g := fun θ₁ θ₂ hθ ↦ by
    have hsub : (θ₁ - θ₂) • (y - c) = 0 :=
      (by simp only [g]; module : (θ₁ - θ₂) • (y - c) = g θ₁ - g θ₂).trans (sub_eq_zero.mpr hθ)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hyc))
  have hg_sub : g '' Set.Ioo (0 : ℝ) 1 ⊆ intrinsicInterior ℝ K := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hK_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hc
      (subset_intrinsicClosure hyK) ⟨1 - θ, θ, sub_pos.mpr hθ.2, hθ.1, sub_add_cancel 1 θ, rfl⟩
  obtain ⟨x₀, hx₀_img, hx₀_notMem⟩ :=
    (((Set.Ioo_infinite zero_lt_one).image hg_inj.injOn).sdiff (Set.finite_range p)).nonempty
  have hx₀_int : x₀ ∈ intrinsicInterior ℝ K := hg_sub hx₀_img
  have hx₀_ne : ∀ i, x₀ ≠ p i := fun i h ↦ hx₀_notMem ⟨i, h.symm⟩
  let q : ι → X := fun i ↦ p i - x₀
  have h0_q := zero_mem_fermatTorricelliSet_sub_iff.mpr (intrinsicInterior_subset hx₀_int)
  have hq_ne : ∀ i, (0 : X) ≠ q i := fun i h ↦ hx₀_ne i (sub_eq_zero.mp h.symm).symm
  obtain ⟨φ, hφ_q, hsum⟩ := (mem_fermatTorricelliSet_iff_exists_norming hq_ne).mp h0_q
  have hφ : ∀ i, IsNormingFunctional (φ i) (q i - 0) := fun i ↦ by simpa using hφ_q i
  have hcone := fermatTorricelliSet_eq_iInter_fermatCone h0_q hφ hsum
  let F : ι → Set X := fun i ↦ Metric.sphere (0 : X) 1 ∩ {x | φ i x = 1}
  refine ⟨F, ⟨fun i ↦ isUnitSphereFace_of_norm_eq_one (hφ i).norm_eq, φ,
    fun i ↦ ⟨(hφ i).norm_eq, rfl⟩, hsum⟩, le_iInf fun i w hw ↦ ?_⟩
  have hw_dir : w ∈ (affineSpan ℝ K).direction := by rwa [direction_affineSpan]
  have hev_pos := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₀_int hw_dir
  have hev_neg := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₀_int (neg_mem hw_dir)
  have hcont_norm : Continuous (fun ε : ℝ ↦ ‖ε • w‖) := by fun_prop
  have hev_norm : ∀ᶠ ε : ℝ in nhds 0, ‖ε • w‖ < ‖q i‖ :=
    (hcont_norm.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds (norm_pos_iff.mpr (hq_ne i).symm))
  obtain ⟨ε, ⟨⟨hposK, hnegK, hlt⟩, hε_pos⟩⟩ :=
    ((((hev_pos.and (hev_neg.and hev_norm)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi 0)))).exists
  have hpos_q : ε • w ∈ fermatTorricelliSet q := by
    rw [mem_fermatTorricelliSet_sub_const_iff, add_comm]; exact hposK
  have hneg_q : -(ε • w) ∈ fermatTorricelliSet q := by
    rw [mem_fermatTorricelliSet_sub_const_iff, add_comm, ← smul_neg]; exact hnegK
  have hmem_span := mem_span_face_of_mem_fermatCone_neg_and_pos hlt
    (Set.mem_iInter.mp (hcone ▸ hpos_q) i) (Set.mem_iInter.mp (hcone ▸ hneg_q) i)
  simpa [inv_smul_smul₀ hε_pos.ne'] using Submodule.smul_mem _ ε⁻¹ hmem_span
private lemma exists_injective_tuple_not_subsingleton_of_consistent_line {n : ℕ}
    {F : Fin n → Set X} (hF : IsConsistentFaceFamily F) {L : Submodule ℝ X}
    (hL : Module.finrank ℝ L = 1) (hsub : ∀ i, L ≤ Submodule.span ℝ (F i)) :
    ∃ p : Fin n → X, Function.Injective p ∧ ¬ (fermatTorricelliSet p).Subsingleton := by
  obtain ⟨hfaces, φ, hφ, hsum⟩ := isConsistentFaceFamily_iff.mp hF
  obtain ⟨v, hv_ne, -⟩ := finrank_eq_one_iff'.mp hL
  have hv_val_ne : (v : X) ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
  have hint : ∀ i, (intrinsicInterior ℝ (F i)).Nonempty :=
    fun i ↦ (hfaces i).nonempty.intrinsicInterior (hfaces i).convex
  let u : Fin n → X := fun i ↦ (hint i).some
  have hu_int : ∀ i, u i ∈ intrinsicInterior ℝ (F i) := fun i ↦ (hint i).some_mem
  have hu_F : ∀ i, u i ∈ F i := fun i ↦ intrinsicInterior_subset (hu_int i)
  let r : Fin n → ℝ := fun i ↦ (i.1 : ℝ) + 1
  have hr_pos : ∀ i, 0 < r i := fun i ↦ by dsimp [r]; positivity
  let p : Fin n → X := fun i ↦ r i • u i
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    have hnorm := congrArg norm hij
    simp only [p, norm_smul, Real.norm_of_nonneg (hr_pos _).le,
      (hfaces _).norm_eq_one (hu_F _), mul_one, r] at hnorm
    exact Fin.ext (Nat.cast_injective (add_right_cancel hnorm))
  have h0_mem := zero_mem_fermatTorricelliSet_smul_of_isConsistentFaceFamily hF hu_F hr_pos
  have hφ_norm : ∀ i, IsNormingFunctional (φ i) (p i - 0) := fun i ↦ by
    rw [isNormingFunctional_iff]; refine ⟨(hφ i).1, ?_⟩
    have hui := hu_F i; rw [(hφ i).2] at hui; rcases hui with ⟨hu_s, hu_φ⟩
    rw [mem_sphere_zero_iff_norm] at hu_s; change φ i (u i) = 1 at hu_φ
    rw [sub_zero, map_smul, smul_eq_mul, hu_φ, mul_one, norm_smul,
      Real.norm_of_nonneg (hr_pos i).le, hu_s, mul_one]
  have hcone := fermatTorricelliSet_eq_iInter_fermatCone h0_mem hφ_norm hsum
  have hev_i : ∀ i : Fin n, ∀ᶠ t : ℝ in nhds 0, t • (v : X) ∈ fermatCone (p i) (φ i) := fun i ↦
    eventually_smul_mem_fermatCone_of_mem_intrinsicInterior (hφ i).1 (hφ i).2 (hu_int i)
      (hr_pos i) (hsub i v.2)
  obtain ⟨t, ht_cones, ht_pos⟩ :=
    ((((Filter.eventually_all.mpr hev_i).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi 0)))).exists
  have ht_mem : t • (v : X) ∈ fermatTorricelliSet p := by rw [hcone, Set.mem_iInter]; exact ht_cones
  exact ⟨p, hp_inj, fun hsub_ft ↦ smul_ne_zero ht_pos.ne' hv_val_ne (hsub_ft ht_mem h0_mem)⟩
/-- For any `n ≥ 1`, there exists `p : Fin n → X` with non-unique Fermat--Torricelli solution if and
only if `X` admits a consistent `n`-face family whose face spans share a one-dimensional line. -/
theorem exists_tuple_not_subsingleton_fermatTorricelli_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (∃ p : Fin n → X, ¬ (fermatTorricelliSet p).Subsingleton) ↔
      ∃ F : Fin n → Set X, IsConsistentFaceFamily F ∧
        ∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧ ∀ i, L ≤ Submodule.span ℝ (F i) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; constructor
  · rintro ⟨p, hp⟩
    obtain ⟨F, hF, hle⟩ := exists_isConsistentFaceFamily_vectorSpan_le_iInf hp
    obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hp
    have hba_mem : b - a ∈ vectorSpan ℝ (fermatTorricelliSet p) := vsub_mem_vectorSpan ℝ hb ha
    refine ⟨F, hF, ℝ ∙ (b - a), finrank_span_singleton (sub_ne_zero.mpr hab.symm), fun i ↦ ?_⟩
    exact ((Submodule.span_singleton_le_iff_mem _ _).mpr hba_mem).trans (hle.trans (iInf_le _ i))
  · rintro ⟨F, hF, L, hL, hsub⟩
    obtain ⟨p, -, hp⟩ := exists_injective_tuple_not_subsingleton_of_consistent_line hF hL hsub
    exact ⟨p, hp⟩
/-- For any `n ≥ 1`, there exists an `n`-element `Finset` `A ⊆ X` with non-unique Fermat--Torricelli
solution if and only if `X` admits a consistent `n`-face family whose face spans share a line. -/
theorem exists_finset_not_subsingleton_fermatTorricelli_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (∃ A : Finset X, A.card = n ∧ ¬ (fermatTorricelliFinset A).Subsingleton) ↔
      ∃ F : Fin n → Set X, IsConsistentFaceFamily F ∧
        ∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧ ∀ i, L ≤ Submodule.span ℝ (F i) := by
  constructor
  · rintro ⟨A, hcard, hA⟩
    let e : Fin n ≃ A := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    have hft : fermatTorricelliSet (fun i ↦ (e i : X)) = fermatTorricelliFinset A :=
      (fermatTorricelliSet_comp_equiv (fun a : A ↦ (a : X)) e).trans
        (fermatTorricelliFinset_def A).symm
    exact (exists_tuple_not_subsingleton_fermatTorricelli_iff_of_one_le hn).mp ⟨_, hft.symm ▸ hA⟩
  · rintro ⟨F, hF, L, hL, hsub⟩; let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨p, hp_inj, hp⟩ := exists_injective_tuple_not_subsingleton_of_consistent_line hF hL hsub
    let emb : Fin n ↪ X := ⟨p, hp_inj⟩
    exact ⟨Finset.univ.map emb, by simp, (fermatTorricelliFinset_map_eq emb).symm ▸ hp⟩
/-- For odd `n ≥ 3`, there exists `p : Fin n → X` with non-unique Fermat--Torricelli solution if and
only if `X` admits a consistent `n`-face family whose face spans share a one-dimensional line. -/
theorem exists_tuple_not_subsingleton_fermatTorricelli_odd_iff {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (∃ p : Fin n → X, ¬ (fermatTorricelliSet p).Subsingleton) ↔
      ∃ F : Fin n → Set X, IsConsistentFaceFamily F ∧
        ∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧ ∀ i, L ≤ Submodule.span ℝ (F i) := by
  obtain ⟨k, rfl⟩ := hodd; have hk : 1 ≤ k := by omega
  exact exists_tuple_not_subsingleton_fermatTorricelli_iff_of_one_le (by linarith [hk])
/-- For odd `n ≥ 3`, there exists an `n`-element `Finset` `A ⊆ X` with non-unique Fermat--Torricelli
solution if and only if `X` admits a consistent `n`-face family whose face spans share a line. -/
theorem exists_finset_not_subsingleton_fermatTorricelli_odd_iff {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) :
    (∃ A : Finset X, A.card = n ∧ ¬ (fermatTorricelliFinset A).Subsingleton) ↔
      ∃ F : Fin n → Set X, IsConsistentFaceFamily F ∧
        ∃ L : Submodule ℝ X, Module.finrank ℝ L = 1 ∧ ∀ i, L ≤ Submodule.span ℝ (F i) := by
  obtain ⟨k, rfl⟩ := hodd; have hk : 1 ≤ k := by omega
  exact exists_finset_not_subsingleton_fermatTorricelli_iff_of_one_le (by linarith [hk])
/-- If `n ≥ 1` and every consistent `n`-face family in `X` has face-span intersection of dimension
at most `1`, then every non-unique `fermatTorricelliSet p` (`p : Fin n → X`) is a non-degenerate
segment. -/
theorem isNondegenerateSegment_of_not_subsingleton_of_finrank_iInf_le_one {n : ℕ} {p : Fin n → X}
    (hn : 1 ≤ n) (hspan : ∀ F : Fin n → Set X, IsConsistentFaceFamily F →
      Module.finrank ℝ ↥(⨅ i, Submodule.span ℝ (F i)) ≤ 1)
    (hp : ¬ (fermatTorricelliSet p).Subsingleton) :
    IsNondegenerateSegment (fermatTorricelliSet p) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨F, hF, hle⟩ := exists_isConsistentFaceFamily_vectorSpan_le_iInf hp
  have hupper := (Submodule.finrank_mono hle).trans (hspan F hF)
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hp
  have hba_mem : b - a ∈ vectorSpan ℝ (fermatTorricelliSet p) := vsub_mem_vectorSpan ℝ hb ha
  have hlower : 1 ≤ Module.finrank ℝ (vectorSpan ℝ (fermatTorricelliSet p)) :=
    (finrank_span_singleton (sub_ne_zero.mpr hab.symm)).symm.trans_le
      (Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hba_mem))
  exact isNondegenerateSegment_of_isCompact_convex_finrank_eq_one
    (isCompact_fermatTorricelliSet p) (convex_fermatTorricelliSet p) (le_antisymm hupper hlower)
/-- `Finset` form of segment rigidity: if `n ≥ 1` and every consistent `n`-face family in `X` has
face-span intersection of dimension at most `1`, then every non-unique `fermatTorricelliFinset A`
with `A.card = n` is a non-degenerate segment. -/
theorem isNondegenerateSegment_fermatTorricelliFinset_of_not_subsingleton_of_finrank_iInf_le_one
    {n : ℕ} {A : Finset X} (hn : 1 ≤ n)
    (hspan : ∀ F : Fin n → Set X, IsConsistentFaceFamily F →
      Module.finrank ℝ ↥(⨅ i, Submodule.span ℝ (F i)) ≤ 1)
    (hcard : A.card = n) (hA : ¬ (fermatTorricelliFinset A).Subsingleton) :
    IsNondegenerateSegment (fermatTorricelliFinset A) := by
  let e : Fin n ≃ A := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  have hft : fermatTorricelliSet (fun i ↦ (e i : X)) = fermatTorricelliFinset A :=
    (fermatTorricelliSet_comp_equiv (fun a : A ↦ (a : X)) e).trans
      (fermatTorricelliFinset_def A).symm
  exact hft ▸ isNondegenerateSegment_of_not_subsingleton_of_finrank_iInf_le_one hn hspan
    (hft.symm ▸ hA)
end UniquenessOddAndSegmentRigidity
end Papers.arxiv_2304_00550
