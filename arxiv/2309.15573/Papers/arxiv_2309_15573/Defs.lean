module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Potapov, Jason Ralph, Theofilos
   Triommatis, "The Maximum Cover with Rotating Field of View", arXiv:2309.15573 (v1),
   https://arxiv.org/abs/2309.15573. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_15573/README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sectors, Maximum Intersection Problem, and the Shoelace Formula (`arXiv:2309.15573v1`)

Foundational geometric definitions and the convex-polygon shoelace area formula for
*The Maximum Cover with Rotating Field of View* (`arXiv:2309.15573v1`):

* **Planar rays and sectors**: `openRay`, `closedRay`, `sectorFromRays`, `openSector`,
  `closedSector`, determinant characterizations for `φ ∈ (0, π)`, openness/closedness,
  convexity, measurability, null boundary `volume (closedSector C θ φ \ openSector C θ φ) = 0`,
  and area preservation `interArea`.
* **Sector--polygon intersection modes & Problem 1**: `sectorContainsPolygon`,
  `sectorFullyIntersectsPolygon`, `sectorPartiallyIntersectsPolygon`,
  `sectorNoBoundaryIntersection`, and `IsMaxIntersectionDirection`.
* **Shoelace formula (`lemma:Shoelace`)**: exact coordinate and determinant forms of the planar
  Lebesgue area of a strictly positively convex polygon in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `openRay`, `closedRay`, `sectorFromRays`, `openSector`, `closedSector`,
  `mem_openSector_iff_areaForm`, `mem_closedSector_iff_areaForm`,
  `isOpen_openSector`, `isClosed_closedSector`, `measurableSet_openSector`,
  `measurableSet_closedSector`, `volume_openRay_eq_zero`, `volume_closedRay_eq_zero`,
  `volume_closedSector_sdiff_openSector`.
* `interArea`, `interArea_eq_measureReal_closedSector`, `interArea_nonneg`,
  `interArea_le_measureReal`, `interArea_mono_angle`, `interArea_add_two_pi`,
  `sectorContainsPolygon`, `sectorFullyIntersectsPolygon`,
  `sectorPartiallyIntersectsPolygon`, `sectorNoBoundaryIntersection`,
  `IsMaxIntersectionDirection`, `isMaxIntersectionDirection_iff_forall`.
* `shoelace_hull_volume_eq_det_sum`, `shoelace_hull_volume_eq_split_det_sum`,
  `shoelace_hull_volume_eq_coord_sum`.

## Source correspondence

* `archive.tex` (`arXiv:2309.15573v1`):
  - Section 2 (`sec:Problem_Analysis`, Definitions 1 & 2, L178-192): `sectorFromRays`,
    `openSector`, `closedSector`, `sectorFromRays_eq_openSector`.
  - Section 2 (`prob:Max_Inter_Prob`, L308-315): `sectorContainsPolygon`,
    `sectorFullyIntersectsPolygon`, `sectorPartiallyIntersectsPolygon`,
    `sectorNoBoundaryIntersection`, `IsMaxIntersectionDirection`.
  - Section 7 (`lemma:Shoelace`, `eq:Polygon_Area`, L1628-1696):
    `shoelace_hull_volume_eq_det_sum`, `shoelace_hull_volume_eq_split_det_sum`,
    `shoelace_hull_volume_eq_coord_sum`.

## Formalization Notes

None for these definitions and the convex-polygon shoelace identity (`lemma:Shoelace`).
-/

public section

namespace Papers.arxiv_2309_15573

open EuclideanGeometry MeasureTheory Polygon Set
open scoped Real EuclideanGeometry

/-! ### Section 1: Rays and Planar Sectors -/

section RaysAndSectors

/-- The open half-line (semi-line) from `C` in direction `unitDir α`. -/
noncomputable def openRay (C : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ t : ℝ, 0 < t ∧ x = C + t • unitDir α}

/-- Definitional unfolding of `openRay`. -/
theorem openRay_def (C : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    openRay C α = {x | ∃ t : ℝ, 0 < t ∧ x = C + t • unitDir α} := by rfl

/-- Membership characterization for `openRay`. -/
@[simp, grind =] theorem mem_openRay_iff {C x : EuclideanSpace ℝ (Fin 2)} {α : ℝ} :
    x ∈ openRay C α ↔ ∃ t : ℝ, 0 < t ∧ x = C + t • unitDir α := by exact Iff.rfl

/-- The closed half-line (semi-line) from `C` in direction `unitDir α`. -/
noncomputable def closedRay (C : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x = C + t • unitDir α}

/-- Definitional unfolding of `closedRay`. -/
theorem closedRay_def (C : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    closedRay C α = {x | ∃ t : ℝ, 0 ≤ t ∧ x = C + t • unitDir α} := by rfl

/-- Membership characterization for `closedRay`. -/
@[simp, grind =] theorem mem_closedRay_iff {C x : EuclideanSpace ℝ (Fin 2)} {α : ℝ} :
    x ∈ closedRay C α ↔ ∃ t : ℝ, 0 ≤ t ∧ x = C + t • unitDir α := by exact Iff.rfl

/-- Every point of `openRay C α` lies in `closedRay C α`. -/
theorem openRay_subset_closedRay (C : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    openRay C α ⊆ closedRay C α := by
  rintro x ⟨t, ht, rfl⟩
  exact ⟨t, ht.le, rfl⟩

/-- `C` lies on `closedRay C α`. -/
theorem self_mem_closedRay (C : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    C ∈ closedRay C α :=
  ⟨0, le_rfl, by simp⟩

/-- Ray-based open sector `S[C, ε_r, ε_ℓ]` formed by two positively oriented rays
with directions `r` and `l` (Definition 1, `archive.tex:178-180`). -/
def sectorFromRays (C r l : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x - C = a • r + b • l}

/-- Definitional unfolding of `sectorFromRays`. -/
theorem sectorFromRays_def (C r l : EuclideanSpace ℝ (Fin 2)) :
    sectorFromRays C r l = {x | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x - C = a • r + b • l} := by rfl

/-- Membership characterization for `sectorFromRays`. -/
@[simp, grind =] theorem mem_sectorFromRays_iff {C r l x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sectorFromRays C r l ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x - C = a • r + b • l := by
  exact Iff.rfl

/-- Angle-based open sector `S(C, θ, φ)` with center `C`, direction `θ`, and inner angle `φ`
(Definition 2, `archive.tex:183-192`). -/
noncomputable def openSector (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  sectorFromRays C (unitDir θ) (unitDir (θ + φ))

/-- Definitional unfolding of `openSector`. -/
theorem openSector_def (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    openSector C θ φ =
      {x | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x - C = a • unitDir θ + b • unitDir (θ + φ)} := by rfl

/-- Membership characterization for `openSector`. -/
@[simp, grind =] theorem mem_openSector_iff {C x : EuclideanSpace ℝ (Fin 2)} {θ φ : ℝ} :
    x ∈ openSector C θ φ ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x - C = a • unitDir θ + b • unitDir (θ + φ) := by
  exact Iff.rfl

/-- `sectorFromRays C (unitDir θ) (unitDir (θ + φ))` coincides with `openSector C θ φ`. -/
theorem sectorFromRays_eq_openSector (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    sectorFromRays C (unitDir θ) (unitDir (θ + φ)) = openSector C θ φ := by rfl

/-- Angle-based closed sector `S̄(C, θ, φ)` with center `C`, direction `θ`, and inner angle `φ`. -/
noncomputable def closedSector (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x - C = a • unitDir θ + b • unitDir (θ + φ)}

/-- Definitional unfolding of `closedSector`. -/
theorem closedSector_def (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    closedSector C θ φ =
      {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x - C = a • unitDir θ + b • unitDir (θ + φ)} := by rfl

/-- Membership characterization for `closedSector`. -/
@[simp, grind =] theorem mem_closedSector_iff {C x : EuclideanSpace ℝ (Fin 2)} {θ φ : ℝ} :
    x ∈ closedSector C θ φ ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x - C = a • unitDir θ + b • unitDir (θ + φ) := by
  exact Iff.rfl

/-- `openSector C θ φ` is contained in `closedSector C θ φ`. -/
theorem openSector_subset_closedSector (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    openSector C θ φ ⊆ closedSector C θ φ := by
  rintro x ⟨a, b, ha, hb, h⟩
  exact ⟨a, b, ha.le, hb.le, h⟩

/-- `C` lies in `closedSector C θ φ`. -/
theorem self_mem_closedSector (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    C ∈ closedSector C θ φ :=
  ⟨0, 0, le_rfl, le_rfl, by simp⟩

/-- When `φ = 0`, `openSector C θ 0` collapses to `openRay C θ`. -/
theorem openSector_zero (C : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    openSector C θ 0 = openRay C θ := by
  ext x
  simp only [mem_openSector_iff, add_zero, mem_openRay_iff]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨a + b, by positivity, ?_⟩
    rw [← sub_eq_iff_eq_add', h, add_smul]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t / 2, t / 2, by positivity, by positivity, ?_⟩
    rw [add_sub_cancel_left, ← add_smul, add_halves]

/-- When `φ = 0`, `closedSector C θ 0` collapses to `closedRay C θ`. -/
theorem closedSector_zero (C : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    closedSector C θ 0 = closedRay C θ := by
  ext x
  simp only [mem_closedSector_iff, add_zero, mem_closedRay_iff]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨a + b, by positivity, ?_⟩
    rw [← sub_eq_iff_eq_add', h, add_smul]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, 0, ht, le_rfl, ?_⟩
    simp

/-- Determinant identity
`stdPlaneOrientation.areaForm (unitDir θ₁) (unitDir θ₂) = sin (θ₂ - θ₁)`. -/
@[grind =] theorem areaForm_unitDir_unitDir (θ₁ θ₂ : ℝ) :
    stdPlaneOrientation.areaForm (unitDir θ₁) (unitDir θ₂) = Real.sin (θ₂ - θ₁) := by
  simp only [stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one,
    Real.sin_sub]
  ring

private lemma areaForm_unitDir_basis_decomp (θ φ : ℝ) (hsin : Real.sin φ ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (stdPlaneOrientation.areaForm w (unitDir (θ + φ)) / Real.sin φ) • unitDir θ +
      (stdPlaneOrientation.areaForm (unitDir θ) w / Real.sin φ) • unitDir (θ + φ) = w := by
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
      unitDir_apply_zero, stdPlaneOrientation_areaForm_apply, unitDir_apply_one]
    field_simp [hsin]
    have hsinφ : Real.sin φ = Real.sin (θ + φ) * Real.cos θ - Real.cos (θ + φ) * Real.sin θ := by
      simpa [add_sub_cancel_left] using Real.sin_sub (θ + φ) θ
    rw [hsinφ]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue,
      unitDir_apply_one, stdPlaneOrientation_areaForm_apply, unitDir_apply_zero]
    field_simp [hsin]
    have hsinφ : Real.sin φ = Real.sin (θ + φ) * Real.cos θ - Real.cos (θ + φ) * Real.sin θ := by
      simpa [add_sub_cancel_left] using Real.sin_sub (θ + φ) θ
    rw [hsinφ]
    ring

private lemma areaForm_right_of_decomp (θ φ a b : ℝ) (w : EuclideanSpace ℝ (Fin 2))
    (hw : w = a • unitDir θ + b • unitDir (θ + φ)) :
    stdPlaneOrientation.areaForm (unitDir θ) w = b * Real.sin φ := by
  rw [hw, map_add, map_smul, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_zero,
    zero_add, areaForm_unitDir_unitDir, add_sub_cancel_left, smul_eq_mul]

private lemma areaForm_left_of_decomp (θ φ a b : ℝ) (w : EuclideanSpace ℝ (Fin 2))
    (hw : w = a • unitDir θ + b • unitDir (θ + φ)) :
    stdPlaneOrientation.areaForm w (unitDir (θ + φ)) = a * Real.sin φ := by
  rw [hw, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
    LinearMap.smul_apply, stdPlaneOrientation.areaForm_apply_self, smul_zero, add_zero,
    areaForm_unitDir_unitDir, add_sub_cancel_left, smul_eq_mul]

/-- Determinant characterization of `openSector C θ φ` for `0 < φ < π`. -/
theorem mem_openSector_iff_areaForm {C x : EuclideanSpace ℝ (Fin 2)} {θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) :
    x ∈ openSector C θ φ ↔
      0 < stdPlaneOrientation.areaForm (unitDir θ) (x - C) ∧
        0 < stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    rw [areaForm_right_of_decomp θ φ a b (x - C) h, areaForm_left_of_decomp θ φ a b (x - C) h]
    exact ⟨mul_pos hb hsin, mul_pos ha hsin⟩
  · rintro ⟨h1, h2⟩
    refine ⟨stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) / Real.sin φ,
      stdPlaneOrientation.areaForm (unitDir θ) (x - C) / Real.sin φ,
      div_pos h2 hsin, div_pos h1 hsin, ?_⟩
    exact (areaForm_unitDir_basis_decomp θ φ hsin.ne' (x - C)).symm

/-- Determinant characterization of `closedSector C θ φ` for `0 < φ < π`. -/
theorem mem_closedSector_iff_areaForm {C x : EuclideanSpace ℝ (Fin 2)} {θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) :
    x ∈ closedSector C θ φ ↔
      0 ≤ stdPlaneOrientation.areaForm (unitDir θ) (x - C) ∧
        0 ≤ stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    rw [areaForm_right_of_decomp θ φ a b (x - C) h, areaForm_left_of_decomp θ φ a b (x - C) h]
    exact ⟨mul_nonneg hb hsin.le, mul_nonneg ha hsin.le⟩
  · rintro ⟨h1, h2⟩
    refine ⟨stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) / Real.sin φ,
      stdPlaneOrientation.areaForm (unitDir θ) (x - C) / Real.sin φ,
      div_nonneg h2 hsin.le, div_nonneg h1 hsin.le, ?_⟩
    exact (areaForm_unitDir_basis_decomp θ φ hsin.ne' (x - C)).symm

/-- Periodicity of `openSector` in direction `θ`. -/
theorem openSector_add_two_pi (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    openSector C (θ + 2 * π) φ = openSector C θ φ := by
  ext x
  simp only [mem_openSector_iff, unitDir_add_two_pi,
    show θ + 2 * π + φ = θ + φ + 2 * π by ring]

/-- Periodicity of `closedSector` in direction `θ`. -/
theorem closedSector_add_two_pi (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    closedSector C (θ + 2 * π) φ = closedSector C θ φ := by
  ext x
  simp only [mem_closedSector_iff, unitDir_add_two_pi,
    show θ + 2 * π + φ = θ + φ + 2 * π by ring]

/-- Monotonicity of `openSector` in the inner angle `φ` (when `φ₁ ≤ φ₂ < π`). -/
theorem openSector_mono_angle (C : EuclideanSpace ℝ (Fin 2)) {θ φ₁ φ₂ : ℝ}
    (h1 : 0 < φ₁) (h12 : φ₁ ≤ φ₂) (h2 : φ₂ < π) :
    openSector C θ φ₁ ⊆ openSector C θ φ₂ := by
  intro x hx
  rw [mem_openSector_iff_areaForm (h1.trans_le h12) h2]
  rcases (mem_openSector_iff_areaForm h1 (h12.trans_lt h2)).mp hx with ⟨hL, hR⟩
  refine ⟨hL, ?_⟩
  obtain ⟨a, b, ha, hb, h⟩ := hx
  rw [h, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
    LinearMap.smul_apply, areaForm_unitDir_unitDir, areaForm_unitDir_unitDir,
    add_sub_cancel_left]
  have hsin1 : 0 < Real.sin φ₂ := Real.sin_pos_of_pos_of_lt_pi (h1.trans_le h12) h2
  have hsin2 : 0 ≤ Real.sin (φ₂ - φ₁) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h12) ?_
    linarith
  have hadd : θ + φ₂ - (θ + φ₁) = φ₂ - φ₁ := by ring
  rw [hadd, smul_eq_mul, smul_eq_mul]
  positivity

/-- Monotonicity of `closedSector` in the inner angle `φ` (when `0 ≤ φ₁ ≤ φ₂ < π`). -/
theorem closedSector_mono_angle (C : EuclideanSpace ℝ (Fin 2)) {θ φ₁ φ₂ : ℝ}
    (h1 : 0 ≤ φ₁) (h12 : φ₁ ≤ φ₂) (h2 : φ₂ < π) :
    closedSector C θ φ₁ ⊆ closedSector C θ φ₂ := by
  rcases eq_or_lt_of_le h1 with rfl | h1pos
  · intro x hx
    rw [closedSector_zero] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rcases eq_or_lt_of_le (h1.trans h12) with h20 | h2pos
    · rw [← h20, closedSector_zero]; exact ⟨t, ht, rfl⟩
    · rw [mem_closedSector_iff_areaForm h2pos h2, add_sub_cancel_left, map_smul,
        stdPlaneOrientation.areaForm_apply_self, smul_zero]
      refine ⟨le_rfl, ?_⟩
      rw [map_smul, LinearMap.smul_apply, areaForm_unitDir_unitDir, add_sub_cancel_left,
        smul_eq_mul]
      exact mul_nonneg ht (Real.sin_pos_of_pos_of_lt_pi h2pos h2).le
  · intro x hx
    rw [mem_closedSector_iff_areaForm (h1pos.trans_le h12) h2]
    obtain ⟨a, b, ha, hb, h⟩ := hx
    rw [h]
    have hL : 0 ≤ stdPlaneOrientation.areaForm (unitDir θ)
        (a • unitDir θ + b • unitDir (θ + φ₁)) := by
      rw [map_add, map_smul, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_zero,
        zero_add, areaForm_unitDir_unitDir, add_sub_cancel_left, smul_eq_mul]
      exact mul_nonneg hb (Real.sin_pos_of_pos_of_lt_pi h1pos (h12.trans_lt h2)).le
    have hR : 0 ≤ stdPlaneOrientation.areaForm
        (a • unitDir θ + b • unitDir (θ + φ₁)) (unitDir (θ + φ₂)) := by
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
        LinearMap.smul_apply, areaForm_unitDir_unitDir, areaForm_unitDir_unitDir,
        add_sub_cancel_left, show θ + φ₂ - (θ + φ₁) = φ₂ - φ₁ by ring,
        smul_eq_mul, smul_eq_mul]
      have hsin1 : 0 ≤ Real.sin φ₂ := (Real.sin_pos_of_pos_of_lt_pi (h1pos.trans_le h12) h2).le
      have hsin2 : 0 ≤ Real.sin (φ₂ - φ₁) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h12) (by linarith)
      positivity
    exact ⟨hL, hR⟩

private lemma continuous_areaForm_sub (u : EuclideanSpace ℝ (Fin 2))
    (C : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ stdPlaneOrientation.areaForm u (x - C)) :=
  (stdPlaneOrientation.areaForm u).continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const)

private lemma continuous_areaForm_sub_right (C u : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ stdPlaneOrientation.areaForm (x - C) u) := by
  have h : (fun x : EuclideanSpace ℝ (Fin 2) ↦ stdPlaneOrientation.areaForm (x - C) u) =
      fun x ↦ -(stdPlaneOrientation.areaForm u (x - C)) := by
    funext x
    exact stdPlaneOrientation.areaForm_swap _ _
  rw [h]
  exact (continuous_areaForm_sub u C).neg

/-- `openSector C θ φ` is open whenever `0 < φ < π`. -/
theorem isOpen_openSector (C : EuclideanSpace ℝ (Fin 2)) {θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) : IsOpen (openSector C θ φ) := by
  have h_eq : openSector C θ φ =
      {x | 0 < stdPlaneOrientation.areaForm (unitDir θ) (x - C)} ∩
        {x | 0 < stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ))} := by
    ext x; exact mem_openSector_iff_areaForm hφ0 hφπ
  rw [h_eq]
  exact (isOpen_lt continuous_const (continuous_areaForm_sub _ C)).inter
    (isOpen_lt continuous_const (continuous_areaForm_sub_right C _))

/-- `closedSector C θ φ` is closed whenever `0 < φ < π`. -/
theorem isClosed_closedSector (C : EuclideanSpace ℝ (Fin 2)) {θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) : IsClosed (closedSector C θ φ) := by
  have h_eq : closedSector C θ φ =
      {x | 0 ≤ stdPlaneOrientation.areaForm (unitDir θ) (x - C)} ∩
        {x | 0 ≤ stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ))} := by
    ext x; exact mem_closedSector_iff_areaForm hφ0 hφπ
  rw [h_eq]
  exact (isClosed_le continuous_const (continuous_areaForm_sub _ C)).inter
    (isClosed_le continuous_const (continuous_areaForm_sub_right C _))

/-- `openSector C θ φ` is Borel measurable whenever `0 < φ < π`. -/
theorem measurableSet_openSector (C : EuclideanSpace ℝ (Fin 2)) {θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) : MeasurableSet (openSector C θ φ) :=
  (isOpen_openSector C hφ0 hφπ).measurableSet

/-- `closedSector C θ φ` is Borel measurable whenever `0 < φ < π`. -/
theorem measurableSet_closedSector (C : EuclideanSpace ℝ (Fin 2)) {θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) : MeasurableSet (closedSector C θ φ) :=
  (isClosed_closedSector C hφ0 hφπ).measurableSet

/-- `closedSector C θ φ` is convex over `ℝ`. -/
theorem convex_closedSector (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    Convex ℝ (closedSector C θ φ) := by
  rintro x ⟨a₁, b₁, ha₁, hb₁, hx⟩ y ⟨a₂, b₂, ha₂, hb₂, hy⟩ t s ht hs hts
  refine ⟨t * a₁ + s * a₂, t * b₁ + s * b₂, by positivity, by positivity, ?_⟩
  have hdiff : (t • x + s • y) - C = t • (x - C) + s • (y - C) := by
    calc (t • x + s • y) - C
        = (t • x + s • y) - (t + s) • C := by rw [hts, one_smul]
      _ = t • (x - C) + s • (y - C) := by rw [add_smul]; module
  rw [hdiff, hx, hy]
  module

private lemma volume_affineLine_zero (C u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) :
    volume {x : EuclideanSpace ℝ (Fin 2) | stdPlaneOrientation.areaForm u (x - C) = 0} = 0 := by
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {x | stdPlaneOrientation.areaForm u (x - C) = 0}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        change stdPlaneOrientation.areaForm u ((c • (p₁ - p₂) + p₃) - C) = 0
        have heq : (c • (p₁ - p₂) + p₃) - C = c • ((p₁ - C) - (p₂ - C)) + (p₃ - C) := by
          module
        rw [heq, map_add, map_smul, map_sub, smul_eq_mul]
        rw [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃
        rw [hp₁, hp₂, hp₃, sub_self, mul_zero, add_zero] }
  have hA_ne_top : A ≠ ⊤ := by
    intro htop
    let v : EuclideanSpace ℝ (Fin 2) := planarPoint (-u 1) (u 0)
    have hmem : C + v ∈ A := htop.symm ▸ AffineSubspace.mem_top ℝ _ _
    change stdPlaneOrientation.areaForm u ((C + v) - C) = 0 at hmem
    rw [add_sub_cancel_left, stdPlaneOrientation_areaForm_apply] at hmem
    simp only [v, planarPoint_apply_zero, planarPoint_apply_one] at hmem
    have hsq : u 0 * u 0 + u 1 * u 1 = 0 := by linarith
    have hu0 : u 0 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]
    have hu1 : u 1 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]
    exact hu (by ext i; fin_cases i <;> simp [hu0, hu1])
  exact Measure.addHaar_affineSubspace volume A hA_ne_top

private lemma volume_affineLine_zero_left (C u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) :
    volume {x : EuclideanSpace ℝ (Fin 2) | stdPlaneOrientation.areaForm (x - C) u = 0} = 0 := by
  have heq :
      {x : EuclideanSpace ℝ (Fin 2) | stdPlaneOrientation.areaForm (x - C) u = 0} =
        {x : EuclideanSpace ℝ (Fin 2) | stdPlaneOrientation.areaForm u (x - C) = 0} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, stdPlaneOrientation.areaForm_swap, neg_eq_zero]
  rw [heq]
  exact volume_affineLine_zero C u hu

/-- `openRay C α` has zero planar Lebesgue measure. -/
theorem volume_openRay_eq_zero (C : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    volume (openRay C α) = 0 := by
  have hsub : openRay C α ⊆
      {x : EuclideanSpace ℝ (Fin 2) | stdPlaneOrientation.areaForm (unitDir α) (x - C) = 0} := by
    rintro x ⟨t, _, rfl⟩
    rw [Set.mem_ofPred_eq, add_sub_cancel_left, map_smul,
      stdPlaneOrientation.areaForm_apply_self, smul_zero]
  exact measure_mono_null hsub (volume_affineLine_zero C (unitDir α) (unitDir_ne_zero α))

/-- `closedRay C α` has zero planar Lebesgue measure. -/
theorem volume_closedRay_eq_zero (C : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    volume (closedRay C α) = 0 := by
  have hsub : closedRay C α ⊆
      {x : EuclideanSpace ℝ (Fin 2) | stdPlaneOrientation.areaForm (unitDir α) (x - C) = 0} := by
    rintro x ⟨t, _, rfl⟩
    rw [Set.mem_ofPred_eq, add_sub_cancel_left, map_smul,
      stdPlaneOrientation.areaForm_apply_self, smul_zero]
  exact measure_mono_null hsub (volume_affineLine_zero C (unitDir α) (unitDir_ne_zero α))

/-- For `0 < φ < π`, `closedSector C θ φ \ openSector C θ φ` is covered by the two boundary
lines through `C` with directions `unitDir θ` and `unitDir (θ + φ)`. -/
theorem closedSector_sdiff_openSector_subset (C : EuclideanSpace ℝ (Fin 2)) {θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) :
    closedSector C θ φ \ openSector C θ φ ⊆
      {x : EuclideanSpace ℝ (Fin 2) |
        stdPlaneOrientation.areaForm (unitDir θ) (x - C) = 0} ∪
      {x : EuclideanSpace ℝ (Fin 2) |
        stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) = 0} := by
  rintro x ⟨hx_closed, hx_open⟩
  rw [mem_closedSector_iff_areaForm hφ0 hφπ] at hx_closed
  rw [mem_openSector_iff_areaForm hφ0 hφπ] at hx_open
  by_cases h1 : stdPlaneOrientation.areaForm (unitDir θ) (x - C) = 0
  · exact Or.inl h1
  · right
    have h1_pos : 0 < stdPlaneOrientation.areaForm (unitDir θ) (x - C) :=
      lt_of_le_of_ne hx_closed.1 (Ne.symm h1)
    have h2_not_pos : ¬ 0 < stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) :=
      fun h2 ↦ hx_open ⟨h1_pos, h2⟩
    exact le_antisymm (not_lt.mp h2_not_pos) hx_closed.2

/-- For `0 < φ < π`, the boundary `closedSector C θ φ \ openSector C θ φ` has planar Lebesgue
measure zero. -/
theorem volume_closedSector_sdiff_openSector (C : EuclideanSpace ℝ (Fin 2)) {θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) :
    volume (closedSector C θ φ \ openSector C θ φ) = 0 := by
  refine measure_mono_null (closedSector_sdiff_openSector_subset C hφ0 hφπ) ?_
  exact measure_union_null
    (volume_affineLine_zero C (unitDir θ) (unitDir_ne_zero θ))
    (volume_affineLine_zero_left C (unitDir (θ + φ)) (unitDir_ne_zero (θ + φ)))

/-- For `0 < φ < π`, intersecting any set `P` with `closedSector C θ φ` vs `openSector C θ φ`
preserves planar Lebesgue measure. -/
theorem volume_inter_closedSector_eq_openSector (P : Set (EuclideanSpace ℝ (Fin 2)))
    (C : EuclideanSpace ℝ (Fin 2)) {θ φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) :
    volume (P ∩ closedSector C θ φ) = volume (P ∩ openSector C θ φ) := by
  refine le_antisymm ?_ (measure_mono (inter_subset_inter_right P
    (openSector_subset_closedSector C θ φ)))
  have hsub : P ∩ closedSector C θ φ ⊆
      (P ∩ openSector C θ φ) ∪ (closedSector C θ φ \ openSector C θ φ) := by
    intro x ⟨hxP, hxC⟩
    by_cases hxO : x ∈ openSector C θ φ
    · exact Or.inl ⟨hxP, hxO⟩
    · exact Or.inr ⟨hxC, hxO⟩
  calc volume (P ∩ closedSector C θ φ)
      ≤ volume ((P ∩ openSector C θ φ) ∪ (closedSector C θ φ \ openSector C θ φ)) :=
        measure_mono hsub
    _ ≤ volume (P ∩ openSector C θ φ) + volume (closedSector C θ φ \ openSector C θ φ) :=
        measure_union_le _ _
    _ = volume (P ∩ openSector C θ φ) := by
        rw [volume_closedSector_sdiff_openSector C hφ0 hφπ, add_zero]

end RaysAndSectors

/-! ### Section 2: Intersection Area, Intersection Modes, and Problem 1 -/

section ProblemAnalysis

/-- Planar Lebesgue intersection area `Area(P ∩ S(C, θ, φ))` (`volume.real` of `P ∩ openSector`).
Under `0 < φ < π`, `interArea_eq_measureReal_closedSector` equates this to `closedSector`. -/
noncomputable def interArea (P : Set (EuclideanSpace ℝ (Fin 2)))
    (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) : ℝ :=
  volume.real (P ∩ openSector C θ φ)

/-- Definitional unfolding of `interArea`. -/
theorem interArea_def (P : Set (EuclideanSpace ℝ (Fin 2)))
    (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    interArea P C θ φ = volume.real (P ∩ openSector C θ φ) := by rfl

/-- For `0 < φ < π`, `interArea P C θ φ` equals `volume.real (P ∩ closedSector C θ φ)`. -/
theorem interArea_eq_measureReal_closedSector (P : Set (EuclideanSpace ℝ (Fin 2)))
    (C : EuclideanSpace ℝ (Fin 2)) {θ φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) :
    interArea P C θ φ = volume.real (P ∩ closedSector C θ φ) := by
  rw [interArea_def, measureReal_def, measureReal_def,
    volume_inter_closedSector_eq_openSector P C hφ0 hφπ]

/-- `interArea` is always nonnegative. -/
theorem interArea_nonneg (P : Set (EuclideanSpace ℝ (Fin 2)))
    (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) : 0 ≤ interArea P C θ φ :=
  measureReal_nonneg

/-- For sets `P` of finite Lebesgue measure (`volume P ≠ ⊤`), `interArea P C θ φ ≤ volume.real P`.
Note the finiteness guard avoids the `Measure.real ⊤ = 0` totalization. -/
theorem interArea_le_measureReal {P : Set (EuclideanSpace ℝ (Fin 2))} (hfin : volume P ≠ ⊤)
    (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    interArea P C θ φ ≤ volume.real P := by
  rw [interArea_def]
  exact measureReal_mono inter_subset_left hfin

/-- If `P ⊆ closedSector C θ φ` and `0 < φ < π`, then `interArea P C θ φ = volume.real P`. -/
theorem interArea_eq_measureReal_of_subset {P : Set (EuclideanSpace ℝ (Fin 2))}
    {C : EuclideanSpace ℝ (Fin 2)} {θ φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π)
    (hsub : P ⊆ closedSector C θ φ) :
    interArea P C θ φ = volume.real P := by
  rw [interArea_eq_measureReal_closedSector P C hφ0 hφπ, inter_eq_left.mpr hsub]

/-- Monotonicity of `interArea` in the inner angle `φ` on finite-measure targets. -/
theorem interArea_mono_angle {P : Set (EuclideanSpace ℝ (Fin 2))} (hfin : volume P ≠ ⊤)
    (C : EuclideanSpace ℝ (Fin 2)) {θ φ₁ φ₂ : ℝ} (h1 : 0 < φ₁) (h12 : φ₁ ≤ φ₂) (h2 : φ₂ < π) :
    interArea P C θ φ₁ ≤ interArea P C θ φ₂ := by
  rw [interArea_def, interArea_def]
  exact measureReal_mono (inter_subset_inter_right P (openSector_mono_angle C h1 h12 h2))
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))

/-- Periodicity of `interArea` under shifting direction `θ` by `2 * π`. -/
@[simp] theorem interArea_add_two_pi (P : Set (EuclideanSpace ℝ (Fin 2)))
    (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    interArea P C (θ + 2 * π) φ = interArea P C θ φ := by
  rw [interArea_def, interArea_def, openSector_add_two_pi]

/-- Periodicity of `interArea` under shifting direction `θ` by `k * (2 * π)` for `k : ℤ`. -/
theorem interArea_add_zsmul_two_pi (P : Set (EuclideanSpace ℝ (Fin 2)))
    (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) (k : ℤ) :
    interArea P C (θ + (k : ℝ) * (2 * π)) φ = interArea P C θ φ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i hi =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, interArea_add_two_pi, hi]
  | pred i hi =>
    have hshift : θ + ((i : ℝ) - 1) * (2 * π) + 2 * π = θ + (i : ℝ) * (2 * π) := by ring
    calc interArea P C (θ + (((-i - 1 : ℤ) : ℝ) * (2 * π))) φ
        = interArea P C (θ + ((-i : ℝ) - 1) * (2 * π)) φ := by push_cast; rfl
      _ = interArea P C (θ + ((-i : ℝ) - 1) * (2 * π) + 2 * π) φ :=
          (interArea_add_two_pi _ _ _ _).symm
      _ = interArea P C (θ + ((-i : ℤ) : ℝ) * (2 * π)) φ := by
          push_cast
          rw [show θ + ((-i : ℝ) - 1) * (2 * π) + 2 * π = θ + (-i : ℝ) * (2 * π) by ring]
      _ = interArea P C θ φ := hi

/-- Containment mode (`archive.tex:314-315`): `S(C, θ, φ)` contains `poly` when
`poly.hull ℝ ⊆ closedSector C θ φ`. -/
def sectorContainsPolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) : Prop :=
  poly.hull ℝ ⊆ closedSector C θ φ

/-- Equivalence unfolding of `sectorContainsPolygon`. -/
@[simp, grind =] theorem sectorContainsPolygon_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {C : EuclideanSpace ℝ (Fin 2)} {θ φ : ℝ} :
    sectorContainsPolygon poly C θ φ ↔ poly.hull ℝ ⊆ closedSector C θ φ := by
  exact Iff.rfl

/-- Full intersection mode (`archive.tex:314-315`): both bounding semi-lines `closedRay C θ` and
`closedRay C (θ + φ)` intersect `poly.boundary ℝ`. -/
def sectorFullyIntersectsPolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) : Prop :=
  (closedRay C θ ∩ poly.boundary ℝ).Nonempty ∧
    (closedRay C (θ + φ) ∩ poly.boundary ℝ).Nonempty

/-- Equivalence unfolding of `sectorFullyIntersectsPolygon`. -/
@[simp, grind =] theorem sectorFullyIntersectsPolygon_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {C : EuclideanSpace ℝ (Fin 2)} {θ φ : ℝ} :
    sectorFullyIntersectsPolygon poly C θ φ ↔
      (closedRay C θ ∩ poly.boundary ℝ).Nonempty ∧
        (closedRay C (θ + φ) ∩ poly.boundary ℝ).Nonempty := by
  exact Iff.rfl

/-- Partial intersection mode (`archive.tex:314-315`): exactly one of the two bounding semi-lines
intersects `poly.boundary ℝ`. -/
def sectorPartiallyIntersectsPolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) : Prop :=
  Xor (closedRay C θ ∩ poly.boundary ℝ).Nonempty
    (closedRay C (θ + φ) ∩ poly.boundary ℝ).Nonempty

/-- Equivalence unfolding of `sectorPartiallyIntersectsPolygon`. -/
@[simp, grind =] theorem sectorPartiallyIntersectsPolygon_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {C : EuclideanSpace ℝ (Fin 2)} {θ φ : ℝ} :
    sectorPartiallyIntersectsPolygon poly C θ φ ↔
      Xor (closedRay C θ ∩ poly.boundary ℝ).Nonempty
        (closedRay C (θ + φ) ∩ poly.boundary ℝ).Nonempty := by
  exact Iff.rfl

/-- No boundary intersection mode (`archive.tex:314-315`): neither bounding semi-line intersects
`poly.boundary ℝ`. -/
def sectorNoBoundaryIntersection {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) : Prop :=
  ¬ (closedRay C θ ∩ poly.boundary ℝ).Nonempty ∧
    ¬ (closedRay C (θ + φ) ∩ poly.boundary ℝ).Nonempty

/-- Equivalence unfolding of `sectorNoBoundaryIntersection`. -/
@[simp, grind =] theorem sectorNoBoundaryIntersection_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {C : EuclideanSpace ℝ (Fin 2)} {θ φ : ℝ} :
    sectorNoBoundaryIntersection poly C θ φ ↔
      ¬ (closedRay C θ ∩ poly.boundary ℝ).Nonempty ∧
        ¬ (closedRay C (θ + φ) ∩ poly.boundary ℝ).Nonempty := by
  exact Iff.rfl

/-- On an exterior polygon (`C ∉ poly.hull ℝ`), a closed ray meets `poly.hull ℝ` iff its open
ray meets `poly.hull ℝ`. -/
theorem closedRay_inter_hull_iff_openRay {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {C : EuclideanSpace ℝ (Fin 2)}
    (hC : C ∉ poly.hull ℝ) (α : ℝ) :
    (closedRay C α ∩ poly.hull ℝ).Nonempty ↔ (openRay C α ∩ poly.hull ℝ).Nonempty := by
  constructor
  · rintro ⟨x, ⟨t, ht, rfl⟩, hx⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [zero_smul, add_zero] at hx
      exact (hC hx).elim
    · exact ⟨C + t • unitDir α, ⟨t, ht_pos, rfl⟩, hx⟩
  · rintro ⟨x, hxR, hxH⟩
    exact ⟨x, openRay_subset_closedRay C α hxR, hxH⟩

/-- If `C ∉ poly.hull ℝ`, every intersection of `closedRay C α` with `poly.hull ℝ` yields a
boundary intersection in `closedRay C α ∩ poly.boundary ℝ` for strictly positively convex `poly`. -/
theorem nonempty_closedRay_inter_boundary_of_hull {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {C : EuclideanSpace ℝ (Fin 2)} (hC : C ∉ poly.hull ℝ) (α : ℝ)
    (hne : (closedRay C α ∩ poly.hull ℝ).Nonempty) :
    (closedRay C α ∩ poly.boundary ℝ).Nonempty := by
  obtain ⟨x, ⟨t₁, ht₁, rfl⟩, hx⟩ := hne
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ C + t • unitDir α ∈ poly.hull ℝ}
  have hS_ne : S.Nonempty := ⟨t₁, ht₁, hx⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun t : ℝ ↦ C + t • unitDir α) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact isClosed_Ici.inter (poly.isCompact_hull.isClosed.preimage hcont)
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1 ?_
    rintro h0
    have hCmem : C ∈ poly.hull ℝ := by simpa [S, ← h0] using ht₀_mem.2
    exact hC hCmem
  refine ⟨C + t₀ • unitDir α, ⟨t₀, ht₀_pos.le, rfl⟩, ?_⟩
  rw [← hconv.frontier_hull_eq_boundary, frontier_eq_closure_inter_closure,
    poly.isCompact_hull.isClosed.closure_eq]
  refine ⟨ht₀_mem.2, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
  have hcont : ContinuousAt (fun t : ℝ ↦ C + t • unitDir α) t₀ :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hU)
  let t' : ℝ := max 0 (t₀ - δ / 2)
  have ht'_lt : t' < t₀ := max_lt ht₀_pos (by linarith)
  have ht'_dist : dist t' t₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt), neg_sub]
    have hge : t₀ - δ / 2 ≤ t' := le_max_right _ _
    linarith
  have ht'_U : C + t' • unitDir α ∈ U := hδ_ball ht'_dist
  have ht'_not_hull : C + t' • unitDir α ∉ poly.hull ℝ := by
    intro hmem
    have ht'_S : t' ∈ S := ⟨le_max_left _ _, hmem⟩
    exact (csInf_le hS_bdd ht'_S).not_gt ht'_lt
  exact ⟨C + t' • unitDir α, ht'_U, ht'_not_hull⟩

/-- **Problem 1 (`prob:Max_Inter_Prob`, `archive.tex:308-311`)**: `θ_star` is a maximum
intersection direction for convex polygon `poly`, center `C`, and inner angle `φ` iff
`θ_star ∈ [0, 2π]` maximizes `interArea (poly.hull ℝ) C θ φ` over `θ ∈ [0, 2π]`. -/
def IsMaxIntersectionDirection {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (φ θ_star : ℝ) : Prop :=
  θ_star ∈ Icc 0 (2 * π) ∧
    ∀ θ ∈ Icc 0 (2 * π), interArea (poly.hull ℝ) C θ φ ≤ interArea (poly.hull ℝ) C θ_star φ

/-- Equivalence unfolding of `IsMaxIntersectionDirection`. -/
@[simp, grind =] theorem isMaxIntersectionDirection_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {C : EuclideanSpace ℝ (Fin 2)} {φ θ_star : ℝ} :
    IsMaxIntersectionDirection poly C φ θ_star ↔
      θ_star ∈ Icc 0 (2 * π) ∧
        ∀ θ ∈ Icc 0 (2 * π),
          interArea (poly.hull ℝ) C θ φ ≤ interArea (poly.hull ℝ) C θ_star φ := by
  exact Iff.rfl

/-- By `2π`-periodicity of `openSector`, maximizing over `[0, 2π]` in `IsMaxIntersectionDirection`
is equivalent to maximizing over all `θ : ℝ`. -/
theorem isMaxIntersectionDirection_iff_forall {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {C : EuclideanSpace ℝ (Fin 2)} {φ θ_star : ℝ} :
    IsMaxIntersectionDirection poly C φ θ_star ↔
      θ_star ∈ Icc 0 (2 * π) ∧
        ∀ θ : ℝ, interArea (poly.hull ℝ) C θ φ ≤ interArea (poly.hull ℝ) C θ_star φ := by
  constructor
  · rintro ⟨hθs, hmax⟩
    refine ⟨hθs, fun θ ↦ ?_⟩
    let k : ℤ := Int.floor (θ / (2 * π))
    let θ₀ : ℝ := θ - (k : ℝ) * (2 * π)
    have hk_le : (k : ℝ) ≤ θ / (2 * π) := Int.floor_le (θ / (2 * π))
    have hlt_k1 : θ / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one (θ / (2 * π))
    have h2π : (0 : ℝ) < 2 * π := by positivity
    have hθ₀_mem : θ₀ ∈ Icc 0 (2 * π) := by
      constructor
      · have : (k : ℝ) * (2 * π) ≤ θ := (le_div_iff₀ h2π).mp hk_le
        linarith [show θ₀ = θ - (k : ℝ) * (2 * π) from rfl]
      · have : θ < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2π).mp hlt_k1
        linarith [show θ₀ = θ - (k : ℝ) * (2 * π) from rfl]
    have hper : interArea (poly.hull ℝ) C θ φ = interArea (poly.hull ℝ) C θ₀ φ := by
      have hsub : θ = θ₀ + (k : ℝ) * (2 * π) := by ring
      conv_lhs => rw [hsub, interArea_add_zsmul_two_pi]
    rw [hper]
    exact hmax θ₀ hθ₀_mem
  · rintro ⟨hθs, hmax⟩
    exact ⟨hθs, fun θ _ ↦ hmax θ⟩

end ProblemAnalysis

/-! ### Section 3: The Convex Polygon Shoelace Formula (`lemma:Shoelace`) -/

section ShoelaceFormula

private lemma sum_fin_eq_last_add_sum_castSucc {M : Type*} [AddCommMonoid M]
    {n : ℕ} (hn : 0 < n) (f : Fin n → M) :
    ∑ i : Fin n, f i = f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ +
      ∑ i : Fin (n - 1), f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.sum_univ_castSucc, add_comm]
  rfl

private lemma finRotate_last_eq_zero {n : ℕ} (hn : 0 < n) :
    finRotate n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = ⟨0, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hlast : (⟨m.succ - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin m.succ) = Fin.last m :=
    Fin.ext (by simp)
  rw [hlast, finRotate_last]
  rfl

private lemma finRotate_castSucc_eq_succ {n : ℕ} (hn : 0 < n) (i : Fin (n - 1)) :
    finRotate n ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ =
      ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  ext
  have hi : i.1 < m := Nat.lt_of_lt_of_eq i.isLt (Nat.succ_sub_one m)
  exact Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)

/-- **Shoelace formula (`lemma:Shoelace`, determinant form)**: for any strictly positively convex
polygon `poly` in `EuclideanSpace ℝ (Fin 2)`, the planar Lebesgue area of `poly.hull ℝ` equals
half the cyclic sum of `2 × 2` vertex determinants. -/
theorem shoelace_hull_volume_eq_det_sum {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    volume.real (poly.hull ℝ) =
      2⁻¹ * ∑ i : Fin n, stdPlaneOrientation.areaForm (poly i) (poly (finRotate n i)) := by
  rw [hconv.measureReal_hull_eq_signedArea, Polygon.signedArea_def,
    Polygon.shoelace_stdPlaneOrientation_eq_sum_det]
  refine congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact (stdPlaneOrientation_areaForm_apply _ _).symm

/-- **Shoelace formula (`lemma:Shoelace`, split determinant form matching `eq:Polygon_Area`)**:
for any strictly positively convex polygon with `n > 0` vertices, separating the closing edge
`(P_{n-1}, P_0)` from edges `(P_i, P_{i+1})`. -/
theorem shoelace_hull_volume_eq_split_det_sum {n : ℕ} (hn : 0 < n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    volume.real (poly.hull ℝ) =
      2⁻¹ *
        (stdPlaneOrientation.areaForm
            (poly ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) (poly ⟨0, hn⟩) +
          ∑ i : Fin (n - 1),
            stdPlaneOrientation.areaForm
              (poly ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩)
              (poly ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)) := by
  rw [shoelace_hull_volume_eq_det_sum hconv, sum_fin_eq_last_add_sum_castSucc hn,
    finRotate_last_eq_zero hn]
  refine congrArg (2⁻¹ * ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [finRotate_castSucc_eq_succ hn i]

/-- **Shoelace formula (`lemma:Shoelace`, coordinate form matching `eq:Polygon_Area`)**:
`area(P) = (1/2) * (x_n y_1 + ∑_{i=1}^{n-1} x_i y_{i+1} - x_1 y_n - ∑_{i=1}^{n-1} x_{i+1} y_i)`
(with `0`-indexed Lean vertices `0 .. n-1`). -/
theorem shoelace_hull_volume_eq_coord_sum {n : ℕ} (hn : 0 < n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    volume.real (poly.hull ℝ) =
      2⁻¹ *
        (poly ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ 0 * poly ⟨0, hn⟩ 1 +
          (∑ i : Fin (n - 1),
            poly ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ 0 *
              poly ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ 1) -
          poly ⟨0, hn⟩ 0 * poly ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ 1 -
          ∑ i : Fin (n - 1),
            poly ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ 0 *
              poly ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ 1) := by
  rw [shoelace_hull_volume_eq_split_det_sum hn hconv]
  simp only [stdPlaneOrientation_areaForm_apply]
  rw [Finset.sum_sub_distrib]
  have hcomm :
      (∑ i : Fin (n - 1),
        poly ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ 1 *
          poly ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ 0) =
      ∑ i : Fin (n - 1),
        poly ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ 0 *
          poly ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ 1 :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcomm]
  refine congrArg (2⁻¹ * ·) ?_
  ring

end ShoelaceFormula

end Papers.arxiv_2309_15573
