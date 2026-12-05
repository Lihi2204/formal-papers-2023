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

public import Papers.arxiv_2309_15573.Defs
public import PaperLib.Geometry.Polygon.InteriorSector

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Set Partitions, Exterior Separation, and Vertex Partitioning (`arXiv:2309.15573v1`)

Formalization of the first half of Section 4 (`Partitioning P into finite LMR cells`,
`archive.tex:1160-1375`) of *The Maximum Cover with Rotating Field of View* (`arXiv:2309.15573v1`):

* **Set partitions & exterior separation**: `IsSetPartition`, `exists_separating_dir`,
  `exteriorRefAngle`, and `sortedVertexAngles`.
* **Vertex partitioning (`archive.tex:1170-1176`)**: disproof `swappedVertexSection_empty_witness`
  of swapped rays, and repaired `closedVertexSection` / `openVertexSection` with exhaustive
  covering `iUnion_closedVertexSection_eq` and area additivity `volume_real_hull_eq_sum_sections`.

## Main declarations

* `IsSetPartition`, `isSetPartition_iff_sUnion_eq_and_pairwiseDisjoint`.
* `exists_separating_dir`, `exteriorRefAngle`, `ccwAngle_exteriorRefAngle_mem_Ioo`,
  `sortedVertexAngles`, `sortedLT_sortedVertexAngles`, `sortedVertexAngles_length_le`,
  `two_le_sortedVertexAngles_length`, `sortedVertexAngles_sectionCount_bounds`.
* `swappedAngleWedge`, `swapped_sector_disjoint_openSector`,
  `swappedVertexSection_empty_witness`.
* `closedVertexSection`, `openVertexSection`, `iUnion_closedVertexSection_eq`,
  `openVertexSection_disjoint`, `volume_inter_closedVertexSection_eq_zero`,
  `volume_real_hull_eq_sum_sections`, `volume_openVertexSection_pos`,
  `volume_real_closedVertexSection_pos`, `nonempty_closedVertexSection`.

## Source correspondence

* `archive.tex` (`arXiv:2309.15573v1`):
  - Section 4 (`L1160-1162`): `IsSetPartition`.
  - Section 4 (`Notation`, L1164-1168): `exteriorRefAngle`, `sortedVertexAngles`.
  - Section 4 (`Definition 4`, L1170-1176): `swappedAngleWedge`,
    `swappedVertexSection_empty_witness`, `closedVertexSection`, `openVertexSection`.

## Formalization Notes

* `archive.tex:1174` writes `S_i = S[C, CP_{k_{i+1}}, CP_{k_i}] ∩ P`, swapping right and left
  semi-lines so the sweep angle exceeds `π` and yields a wedge disjoint from the intended
  open sector (empty on `unitSquarePolygon`, `swappedVertexSection_empty_witness`).
-/

public section

namespace Papers.arxiv_2309_15573

open EuclideanGeometry MeasureTheory Polygon Set
open scoped Real EuclideanGeometry

/-! ### Section 1: Set Partitions, Exterior Separation, and CCW Vertex Ordering -/

section SetPartitionAndOrdering

/-- `𝒞` is a partition of `S` (`archive.tex:1160-1162`): nonempty cells, unique membership, and
`⋃₀ 𝒞 ⊆ S`. -/
def IsSetPartition {α : Type*} (S : Set α) (𝒞 : Set (Set α)) : Prop :=
  (∀ A ∈ 𝒞, A.Nonempty) ∧ (∀ x ∈ S, ∃! A ∈ 𝒞, x ∈ A) ∧ ⋃₀ 𝒞 ⊆ S

/-- Definitional unfolding of `IsSetPartition`. -/
theorem isSetPartition_def {α : Type*} (S : Set α) (𝒞 : Set (Set α)) : IsSetPartition S 𝒞 ↔
    (∀ A ∈ 𝒞, A.Nonempty) ∧ (∀ x ∈ S, ∃! A ∈ 𝒞, x ∈ A) ∧ ⋃₀ 𝒞 ⊆ S := by rfl

/-- Characterization of `IsSetPartition`. -/
@[simp, grind =] theorem isSetPartition_iff {α : Type*} {S : Set α} {𝒞 : Set (Set α)} :
    IsSetPartition S 𝒞 ↔
      (∀ A ∈ 𝒞, A.Nonempty) ∧ (∀ x ∈ S, ∃! A ∈ 𝒞, x ∈ A) ∧ ∀ A ∈ 𝒞, A ⊆ S := by
  simp only [isSetPartition_def, Set.sUnion_subset_iff]

/-- Equivalence between `IsSetPartition` and nonempty pairwise-disjoint covering cells. -/
theorem isSetPartition_iff_sUnion_eq_and_pairwiseDisjoint {α : Type*}
    {S : Set α} {𝒞 : Set (Set α)} : IsSetPartition S 𝒞 ↔
      (∀ A ∈ 𝒞, A.Nonempty) ∧ 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = S := by
  rw [isSetPartition_def]
  exact ⟨fun ⟨hne, hu, hsub⟩ ↦ ⟨hne, fun A hA B hB hAB ↦ Set.disjoint_left.mpr fun x h1 h2 ↦
      hAB <| let ⟨_, _, u⟩ := hu x (hsub (mem_sUnion.mpr ⟨A, hA, h1⟩))
        (u A ⟨hA, h1⟩).trans (u B ⟨hB, h2⟩).symm,
      Subset.antisymm hsub fun x hx ↦
        let ⟨A, ⟨hA, hxA⟩, _⟩ := hu x hx; mem_sUnion.mpr ⟨A, hA, hxA⟩⟩,
    fun ⟨hne, hd, hu⟩ ↦ ⟨hne, fun x hx ↦ let ⟨A, hA, hxA⟩ := mem_sUnion.mp (hu ▸ hx)
      ⟨A, ⟨hA, hxA⟩, fun B hB ↦ by_contra fun h ↦ Set.disjoint_left.mp (hd hB.1 hA h) hB.2 hxA⟩,
      hu.subset⟩⟩

private lemma im_planeToComplexL2_div_unitDir (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    (planeToComplexL2 v / planeToComplexL2 (unitDir θ)).im =
      stdPlaneOrientation.areaForm (unitDir θ) v := by
  rw [Complex.div_im, stdPlaneOrientation_areaForm_apply]
  simp [Complex.normSq_apply, show Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 by
    simpa [sq] using Real.cos_sq_add_sin_sq θ]; ring

/-- Complex image of `unitDir θ` under `planeToComplexL2` is nonzero. -/
theorem planeToComplexL2_unitDir_ne_zero (θ : ℝ) : planeToComplexL2 (unitDir θ) ≠ 0 :=
  fun h ↦ by have hn := congrArg norm h; simp at hn

/-- Points in `poly.hull ℝ` are distinct from exterior points `C ∉ poly.hull ℝ`. -/
theorem ne_of_mem_hull {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {C x : EuclideanSpace ℝ (Fin 2)} (hC : C ∉ poly.hull ℝ) (hx : x ∈ poly.hull ℝ) : x ≠ C :=
  fun he ↦ hC (he ▸ hx)

/-- For strictly positively convex `poly` and `C ∉ poly.hull ℝ`, some direction `θ₀` puts
all of `poly.hull ℝ` in the open upper half-plane relative to `unitDir θ₀`. -/
theorem exists_separating_dir {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {C : EuclideanSpace ℝ (Fin 2)} (hC : C ∉ poly.hull ℝ) :
    ∃ θ₀ : ℝ, ∀ x ∈ poly.hull ℝ,
      0 < (planeToComplexL2 (x - C) / planeToComplexL2 (unitDir θ₀)).im := by
  obtain ⟨f, w, hfc, hfb⟩ := geometric_hahn_banach_point_closed (poly.convex_hull ℝ)
    poly.isCompact_hull.isClosed hC
  let a := f (planarPoint 1 0); let b := f (planarPoint 0 1)
  have hfa : ∀ v : EuclideanSpace ℝ (Fin 2), f v = a * v 0 + b * v 1 := fun v ↦ by
    have hv : v = v 0 • planarPoint 1 0 + v 1 • planarPoint 0 1 := by ext i; fin_cases i <;> simp
    rw [hv]; simp [a, b, smul_eq_mul]; ring
  have hne : a ≠ 0 ∨ b ≠ 0 := by_contra fun hab ↦ by
    push Not at hab
    have h0 := hfb (poly ⟨0, by linarith [hconv.three_le]⟩) (poly.apply_mem_hull ℝ _)
    rw [hfa, hab.1, hab.2] at hfc h0; linarith
  have hR : 0 < Real.sqrt (b ^ 2 + (-a) ^ 2) := Real.sqrt_pos.mpr <| by
    rcases hne with h | h <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_pos_of_ne_zero h]
  refine ⟨Real.arctan2 (-a) b, fun x hx ↦ ?_⟩
  rw [im_planeToComplexL2_div_unitDir, stdPlaneOrientation_areaForm_apply,
    unitDir_apply_zero, unitDir_apply_one]
  refine (mul_pos_iff_of_pos_left hR).mp ?_
  calc Real.sqrt (b ^ 2 + (-a) ^ 2) * (Real.cos (Real.arctan2 (-a) b) * (x - C) 1 -
        Real.sin (Real.arctan2 (-a) b) * (x - C) 0)
      = f (x - C) := by rw [hfa, mul_sub, ← mul_assoc, ← mul_assoc,
          Real.norm_mul_cos_arctan2, Real.norm_mul_sin_arctan2]; ring
    _ > 0 := by rw [map_sub]; linarith [hfb x hx]

/-- Canonical reference direction `θ₀` placing `poly.hull ℝ` in `(0, π)` when `C ∉ poly.hull ℝ`. -/
noncomputable def exteriorRefAngle {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) : ℝ := Classical.choose (exists_separating_dir poly hconv hC)

/-- Definitional unfolding of `exteriorRefAngle`. -/
theorem exteriorRefAngle_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) : exteriorRefAngle poly C hconv hC =
      Classical.choose (exists_separating_dir poly hconv hC) := by rfl

/-- Every `x ∈ poly.hull ℝ` has positive imaginary ratio relative to `exteriorRefAngle`. -/
theorem exteriorRefAngle_spec {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ poly.hull ℝ) :
    0 < (planeToComplexL2 (x - C) /
      planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC))).im :=
  Classical.choose_spec (exists_separating_dir poly hconv hC) x hx

/-- Every `x ∈ poly.hull ℝ` has CCW ray angle from `C` relative to `exteriorRefAngle` in
`(0, π)`. -/
theorem ccwAngle_exteriorRefAngle_mem_Ioo {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ poly.hull ℝ) :
    ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
      (planeToComplexL2 (x - C)) ∈ Ioo 0 π :=
  (ccwAngle_mem_Ioo_pi_iff _ _).mpr (exteriorRefAngle_spec poly C hconv hC hx)

/-- Polar representation of `x - C` in terms of `unitDir (θ₀ + ccwAngle ...)`. -/
theorem sub_eq_norm_smul_unitDir (C x : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    x - C = ‖x - C‖ •
      unitDir (θ₀ + ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C))) := by
  let u₀ := planeToComplexL2 (unitDir θ₀); let v := planeToComplexL2 (x - C)
  have hn := norm_mul_exp_ccwAngle_mul_I u₀ v
  simp only [u₀, v, norm_div, LinearIsometryEquiv.norm_map, norm_unitDir, div_one] at hn
  refine planeToComplexL2.injective ?_
  rw [map_smul, planeToComplexL2_unitDir, Complex.real_smul, Complex.ofReal_add, add_mul,
    Complex.exp_add, ← planeToComplexL2_unitDir]
  calc v = (v / u₀) * u₀ := (div_mul_cancel₀ v (planeToComplexL2_unitDir_ne_zero θ₀)).symm
    _ = ((‖x - C‖ : ℂ) * Complex.exp ((ccwAngle u₀ v : ℂ) * Complex.I)) * u₀ := by rw [hn]
    _ = (‖x - C‖ : ℂ) * (u₀ * Complex.exp ((ccwAngle u₀ v : ℂ) * Complex.I)) := by ring

/-- On `(-π, π)`, `0 < sin t ↔ 0 < t`. -/
theorem sin_pos_iff_pos_of_mem_Ioo_neg_pi_pi {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    0 < Real.sin t ↔ 0 < t :=
  ⟨fun _ ↦ by_contra fun h ↦ by
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr (not_lt.mp h))
      (by linarith [ht.1])
    rw [Real.sin_neg] at hn; linarith, (Real.sin_pos_of_pos_of_lt_pi · ht.2)⟩

private lemma sin_nonneg_iff_nonneg_of_mem_Ioo_neg_pi_pi {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    0 ≤ Real.sin t ↔ 0 ≤ t :=
  ⟨fun _ ↦ by_contra fun h ↦ by
    have hn := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr (not_le.mp h)) (by linarith [ht.1])
    rw [Real.sin_neg] at hn; linarith, (Real.sin_nonneg_of_nonneg_of_le_pi · ht.2.le)⟩

/-- Characterization of closed and open subsector membership in `(0, π)` via `ccwAngle`. -/
theorem mem_sector_rel_iff_ccwAngle {C x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ C)
    {θ₀ α β : ℝ} (hα : α ∈ Ioo 0 π) (hβ : β ∈ Ioo 0 π) (hαβ : α < β)
    (hψ : ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) ∈ Ioo 0 π) :
    (x ∈ closedSector C (θ₀ + α) (β - α) ↔
      ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) ∈ Icc α β) ∧
    (x ∈ openSector C (θ₀ + α) (β - α) ↔
      ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) ∈ Ioo α β) := by
  set ψ := ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C))
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hI1 : ψ - α ∈ Ioo (-π) π := ⟨by linarith [hψ.1, hα.2], by linarith [hψ.2, hα.1]⟩
  have hI2 : β - ψ ∈ Ioo (-π) π := ⟨by linarith [hβ.1, hψ.2], by linarith [hβ.2, hψ.1]⟩
  have h1 : stdPlaneOrientation.areaForm (unitDir (θ₀ + α)) (x - C) =
      ‖x - C‖ * Real.sin (ψ - α) := by
    conv_lhs => rw [sub_eq_norm_smul_unitDir C x θ₀]
    rw [map_smul, areaForm_unitDir_unitDir, smul_eq_mul, show θ₀ + ψ - (θ₀ + α) = ψ - α by ring]
  have h2 : stdPlaneOrientation.areaForm (x - C) (unitDir (θ₀ + β)) =
      ‖x - C‖ * Real.sin (β - ψ) := by
    conv_lhs => rw [sub_eq_norm_smul_unitDir C x θ₀]
    rw [map_smul, LinearMap.smul_apply, areaForm_unitDir_unitDir, smul_eq_mul,
      show θ₀ + β - (θ₀ + ψ) = β - ψ by ring]
  simp only [mem_closedSector_iff_areaForm (sub_pos.mpr hαβ) (by linarith [hα.1, hβ.2]),
    mem_openSector_iff_areaForm (sub_pos.mpr hαβ) (by linarith [hα.1, hβ.2]), add_assoc,
    add_sub_cancel, h1, h2, mul_nonneg_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr,
    sin_nonneg_iff_nonneg_of_mem_Ioo_neg_pi_pi hI1, sin_nonneg_iff_nonneg_of_mem_Ioo_neg_pi_pi hI2,
    sin_pos_iff_pos_of_mem_Ioo_neg_pi_pi hI1, sin_pos_iff_pos_of_mem_Ioo_neg_pi_pi hI2,
    sub_nonneg, sub_pos, mem_Icc, mem_Ioo, and_self]

/-- Deduplicated strictly increasing list of vertex ray angles in `(0, π)` relative to
`exteriorRefAngle` (`archive.tex:1164-1168`). -/
noncomputable def sortedVertexAngles {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) : List ℝ :=
  (Finset.univ.image fun k : Fin n ↦ ccwAngle
    (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
    (planeToComplexL2 (poly k - C))).sort (· ≤ ·)

/-- Definitional unfolding of `sortedVertexAngles`. -/
theorem sortedVertexAngles_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) : sortedVertexAngles poly C hconv hC =
      (Finset.univ.image fun k : Fin n ↦ ccwAngle
        (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (poly k - C))).sort (· ≤ ·) := by rfl

/-- Membership characterization for `sortedVertexAngles`. -/
@[simp, grind =] theorem mem_sortedVertexAngles_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {C : EuclideanSpace ℝ (Fin 2)}
    {hconv : poly.IsStrictlyPosConvex stdPlaneOrientation} {hC : C ∉ poly.hull ℝ} {ψ : ℝ} :
    ψ ∈ sortedVertexAngles poly C hconv hC ↔ ∃ k : Fin n, ccwAngle
      (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
      (planeToComplexL2 (poly k - C)) = ψ := by
  rw [sortedVertexAngles_def, Finset.mem_sort, Finset.mem_image]; simp

/-- `sortedVertexAngles` is strictly increasing (`List.SortedLT`). -/
theorem sortedLT_sortedVertexAngles {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) : (sortedVertexAngles poly C hconv hC).SortedLT := Finset.sortedLT_sort _

/-- Pairwise strict monotonicity of `sortedVertexAngles`. -/
theorem pairwise_lt_sortedVertexAngles {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) : (sortedVertexAngles poly C hconv hC).Pairwise (· < ·) :=
  (sortedLT_sortedVertexAngles poly C hconv hC).pairwise

/-- Every element of `sortedVertexAngles` lies strictly in `(0, π)`. -/
theorem sortedVertexAngles_mem_Ioo {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {ψ : ℝ} (hψ : ψ ∈ sortedVertexAngles poly C hconv hC) : ψ ∈ Ioo 0 π :=
  let ⟨k, hk⟩ := mem_sortedVertexAngles_iff.mp hψ
  hk ▸ ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC (poly.apply_mem_hull ℝ k)

/-- `sortedVertexAngles` has at most `n` entries. -/
theorem sortedVertexAngles_length_le {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) : (sortedVertexAngles poly C hconv hC).length ≤ n := by
  rw [sortedVertexAngles_def, Finset.length_sort]
  exact Finset.card_image_le.trans_eq (Finset.card_fin n)

/-- Strict convexity gives `2 ≤ (sortedVertexAngles poly C hconv hC).length`. -/
theorem two_le_sortedVertexAngles_length {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) : 2 ≤ (sortedVertexAngles poly C hconv hC).length := by
  by_contra hlt; have hn3 : 3 ≤ n := hconv.three_le
  have hcard : (Finset.univ.image fun k : Fin n ↦
      ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (poly k - C))).card ≤ 1 := by
    rw [sortedVertexAngles_def, Finset.length_sort] at hlt; omega
  let θ₀ := exteriorRefAngle poly C hconv hC
  let k₀ : Fin n := ⟨0, by omega⟩; let k₁ : Fin n := ⟨1, by omega⟩; let k₂ : Fin n := ⟨2, by omega⟩
  have hd : ∀ k : Fin n, poly k - poly k₀ = (‖poly k - C‖ - ‖poly k₀ - C‖) • unitDir (θ₀ +
      ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (poly k₀ - C))) := fun k ↦ by
    have heq := Finset.card_le_one.mp hcard _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      _ (Finset.mem_image_of_mem _ (Finset.mem_univ k₀))
    conv_lhs => rw [← sub_sub_sub_cancel_right (poly k) (poly k₀) C,
      sub_eq_norm_smul_unitDir C (poly k) θ₀, sub_eq_norm_smul_unitDir C (poly k₀) θ₀, heq,
      ← sub_smul]
  have hrot : finRotate n k₀ = k₁ := Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp [k₀]; omega))
  have hpos := mem_openEdgeHalfPlane_iff.mp (hconv.vertex_mem_openEdgeHalfPlane k₀ k₂
    (by simp [k₂, k₀, Fin.ext_iff]) (by rw [hrot]; simp [k₂, k₁, Fin.ext_iff]))
  rw [edgeVec_def, vsub_eq_sub, vsub_eq_sub, hrot, hd k₁, hd k₂] at hpos
  simp [stdPlaneOrientation.areaForm_apply_self] at hpos

/-- The vertex section count `m := (sortedVertexAngles ...).length - 1` satisfies `1 ≤ m ≤ n - 1`
(`archive.tex:1171`). -/
theorem sortedVertexAngles_sectionCount_bounds {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) : 1 ≤ (sortedVertexAngles poly C hconv hC).length - 1 ∧
      (sortedVertexAngles poly C hconv hC).length - 1 ≤ n - 1 := by
  have := two_le_sortedVertexAngles_length poly C hconv hC
  have := sortedVertexAngles_length_le poly C hconv hC; omega

end SetPartitionAndOrdering

/-! ### Section 2: Vertex Partitioning — Disproof of Swapped Rays and Repaired Sections -/

section VertexPartitioning

/-- Symmetry of `sectorFromRays`: reversing `r` and `l` yields the same unordered cone. -/
theorem sectorFromRays_symm (C r l : EuclideanSpace ℝ (Fin 2)) :
    sectorFromRays C r l = sectorFromRays C l r := by
  ext x; simp only [mem_sectorFromRays_iff]
  exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, h.trans (add_comm _ _)⟩,
    fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, h.trans (add_comm _ _)⟩⟩

/-- Swapped-ray half-plane wedge reversing arguments in `mem_openSector_iff_areaForm`
(`archive.tex:1174`). -/
noncomputable def swappedAngleWedge (C : EuclideanSpace ℝ (Fin 2)) (α₁ α₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < stdPlaneOrientation.areaForm (unitDir α₁) (x - C) ∧
    0 < stdPlaneOrientation.areaForm (x - C) (unitDir α₀)}

/-- Definitional unfolding of `swappedAngleWedge`. -/
theorem swappedAngleWedge_def (C : EuclideanSpace ℝ (Fin 2)) (α₁ α₀ : ℝ) :
    swappedAngleWedge C α₁ α₀ = {x | 0 < stdPlaneOrientation.areaForm (unitDir α₁) (x - C) ∧
      0 < stdPlaneOrientation.areaForm (x - C) (unitDir α₀)} := by rfl

/-- Membership characterization for `swappedAngleWedge`. -/
@[simp, grind =] theorem mem_swappedAngleWedge_iff {C x : EuclideanSpace ℝ (Fin 2)} {α₁ α₀ : ℝ} :
    x ∈ swappedAngleWedge C α₁ α₀ ↔ 0 < stdPlaneOrientation.areaForm (unitDir α₁) (x - C) ∧
      0 < stdPlaneOrientation.areaForm (x - C) (unitDir α₀) := by exact Iff.rfl

/-- For `0 < α₁ - α₀ < π`, the swapped `InOpenCCWSector` has sweep angle `> π` and is disjoint
from `openSector C α₀ (α₁ - α₀)`, as is `swappedAngleWedge C α₁ α₀`. -/
theorem swapped_sector_disjoint_openSector (C : EuclideanSpace ℝ (Fin 2)) {α₀ α₁ : ℝ}
    (h0 : 0 < α₁ - α₀) (hπ : α₁ - α₀ < π) :
    π < ccwAngle (planeToComplexL2 (unitDir α₁)) (planeToComplexL2 (unitDir α₀)) ∧
      Disjoint (openSector C α₀ (α₁ - α₀))
        {x | InOpenCCWSector (planeToComplexL2 (unitDir α₁))
          (planeToComplexL2 (unitDir α₀)) (planeToComplexL2 (x - C))} ∧
      Disjoint (openSector C α₀ (α₁ - α₀)) (swappedAngleWedge C α₁ α₀) := by
  set u₀ := planeToComplexL2 (unitDir α₀); set u₁ := planeToComplexL2 (unitDir α₁)
  have h0ne := planeToComplexL2_unitDir_ne_zero α₀; have h1ne := planeToComplexL2_unitDir_ne_zero α₁
  have him : (u₀ / u₁).im < 0 := by
    rw [im_planeToComplexL2_div_unitDir, areaForm_unitDir_unitDir,
      show α₀ - α₁ = -(α₁ - α₀) by ring, Real.sin_neg]
    linarith [Real.sin_pos_of_pos_of_lt_pi h0 hπ]
  refine ⟨(pi_lt_ccwAngle_iff _ _).mpr him, Set.disjoint_left.mpr fun x hxO hxS ↦ ?_,
    Set.disjoint_left.mpr fun x hxO hxW ↦ ?_⟩
  · rw [mem_openSector_iff_areaForm h0 hπ, show α₀ + (α₁ - α₀) = α₁ by ring] at hxO
    rw [Set.mem_ofPred_eq, inOpenCCWSector_iff] at hxS
    have h01 := (ccwAngle_mem_Ioo_pi_iff u₀ u₁).mpr <| by
      rw [im_planeToComplexL2_div_unitDir, areaForm_unitDir_unitDir]
      exact Real.sin_pos_of_pos_of_lt_pi h0 hπ
    have h0x := (ccwAngle_mem_Ioo_pi_iff u₀ (planeToComplexL2 (x - C))).mpr <| by
      rw [im_planeToComplexL2_div_unitDir]; exact hxO.1
    have hpi_x : π < ccwAngle u₁ (planeToComplexL2 (x - C)) := (pi_lt_ccwAngle_iff _ _).mpr <| by
      rw [im_planeToComplexL2_div_unitDir, stdPlaneOrientation.areaForm_swap]; linarith [hxO.2]
    have := ccwAngle_add_symm h0ne h1ne h01.1.ne'
    have := ccwAngle_add_symm h1ne hxS.1 (by linarith [hpi_x, Real.pi_pos])
    have hx_le : ccwAngle u₀ (planeToComplexL2 (x - C)) ≤ ccwAngle u₀ u₁ := le_of_not_gt fun hgt ↦
      by have := ccwAngle_add_ccwAngle h0ne hxS.1 h1ne hgt.le
         linarith [ccwAngle_nonneg u₁ (planeToComplexL2 (x - C)), h0x.2]
    have := ccwAngle_add_ccwAngle h0ne h1ne hxS.1 hx_le; linarith [hxS.2.2, h0x.1]
  · rw [mem_openSector_iff_areaForm h0 hπ, show α₀ + (α₁ - α₀) = α₁ by ring] at hxO
    rw [mem_swappedAngleWedge_iff, stdPlaneOrientation.areaForm_swap] at hxW
    linarith [hxO.2, hxW.1]

/-- Identity `sin (arctan s) = s * cos (arctan s)`. -/
theorem sin_arctan_eq (s : ℝ) : Real.sin (Real.arctan s) = s * Real.cos (Real.arctan s) := by
  have h := Real.tan_arctan s
  rwa [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos s).ne'] at h

/-- Area form evaluation for `unitDir (arctan s)`. -/
theorem areaForm_unitDir_arctan (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (unitDir (Real.arctan s)) v =
      Real.cos (Real.arctan s) * (v 1 - s * v 0) := by
  rw [stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one,
    sin_arctan_eq]; ring

/-- **Disproof of swapped vertex section (`archive.tex:1174`)**: on `unitSquarePolygon` with
`C = !₂[-2, 1 / 2]`, `α₀ = arctan (-1 / 4)`, `α₁ = arctan (-1 / 6)`,
`swappedAngleWedge C α₁ α₀ ∩ unitSquarePolygon.hull ℝ = ∅`. -/
theorem swappedVertexSection_empty_witness :
    let C : EuclideanSpace ℝ (Fin 2) := !₂[-2, 1 / 2]
    let α₀ : ℝ := Real.arctan (-1 / 4)
    let α₁ : ℝ := Real.arctan (-1 / 6)
    0 < α₁ - α₀ ∧ α₁ - α₀ < π ∧ swappedAngleWedge C α₁ α₀ ∩ unitSquarePolygon.hull ℝ = ∅ ∧
      Disjoint (openSector C α₀ (α₁ - α₀))
        {x | InOpenCCWSector (planeToComplexL2 (unitDir α₁))
          (planeToComplexL2 (unitDir α₀)) (planeToComplexL2 (x - C))} := by
  intro C α₀ α₁
  have h0 : 0 < α₁ - α₀ := sub_pos.mpr (Real.arctan_strictMono (by norm_num))
  have hπ : α₁ - α₀ < π := by
    dsimp [α₀, α₁]
    linarith [Real.neg_pi_div_two_lt_arctan (-1 / 4), Real.arctan_lt_pi_div_two (-1 / 6)]
  refine ⟨h0, hπ, eq_empty_iff_forall_notMem.mpr ?_,
    (swapped_sector_disjoint_openSector C h0 hπ).2.1⟩
  rintro x ⟨hxW, hxH⟩
  rw [mem_swappedAngleWedge_iff, stdPlaneOrientation.areaForm_swap (x - C),
    areaForm_unitDir_arctan, areaForm_unitDir_arctan] at hxW
  have h1 := (mul_pos_iff_of_pos_left (Real.cos_arctan_pos (-1 / 6))).mp hxW.1
  have h2 := (mul_pos_iff_of_pos_left (Real.cos_arctan_pos (-1 / 4))).mp
    (by linarith [hxW.2] : 0 < Real.cos (Real.arctan (-1 / 4)) * -((x - C) 1 - -1 / 4 * (x - C) 0))
  have hx0 : 0 ≤ x 0 := by
    have h := mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp
      (Polygon.hull_subset_iInter_closedEdgeHalfPlane
        isStrictlyPosConvex_unitSquarePolygon.isWeaklyPosConvex hxH) 3)
    simp [edgeVec_def, show finRotate 4 3 = 0 by decide,
      stdPlaneOrientation_areaForm_apply] at h; linarith
  simp only [C, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2; linarith

/-- Repaired closed vertex section `closedSector C (θ₀ + ψ_i) (ψ_{i+1} - ψ_i) ∩ poly.hull ℝ`. -/
noncomputable def closedVertexSection {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  closedSector C (exteriorRefAngle poly C hconv hC +
      (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)))
    ((sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
      (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))) ∩
    poly.hull ℝ

/-- Definitional unfolding of `closedVertexSection`. -/
theorem closedVertexSection_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    closedVertexSection poly C hconv hC i = closedSector C (exteriorRefAngle poly C hconv hC +
        (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)))
      ((sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
        (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))) ∩
      poly.hull ℝ := by rfl

/-- Membership characterization for `closedVertexSection`. -/
@[grind =] theorem mem_closedVertexSection_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {C x : EuclideanSpace ℝ (Fin 2)}
    {hconv : poly.IsStrictlyPosConvex stdPlaneOrientation} {hC : C ∉ poly.hull ℝ}
    {i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)} :
    x ∈ closedVertexSection poly C hconv hC i ↔
      x ∈ closedSector C (exteriorRefAngle poly C hconv hC +
          (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)))
        ((sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
          (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))) ∧
        x ∈ poly.hull ℝ := by exact Iff.rfl

/-- Repaired open vertex section `openSector C (θ₀ + ψ_i) (ψ_{i+1} - ψ_i) ∩ poly.hull ℝ`. -/
noncomputable def openVertexSection {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  openSector C (exteriorRefAngle poly C hconv hC +
      (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)))
    ((sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
      (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))) ∩
    poly.hull ℝ

/-- Definitional unfolding of `openVertexSection`. -/
theorem openVertexSection_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    openVertexSection poly C hconv hC i = openSector C (exteriorRefAngle poly C hconv hC +
        (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)))
      ((sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
        (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))) ∩
      poly.hull ℝ := by rfl

/-- Membership characterization for `openVertexSection`. -/
@[grind =] theorem mem_openVertexSection_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {C x : EuclideanSpace ℝ (Fin 2)}
    {hconv : poly.IsStrictlyPosConvex stdPlaneOrientation} {hC : C ∉ poly.hull ℝ}
    {i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)} :
    x ∈ openVertexSection poly C hconv hC i ↔
      x ∈ openSector C (exteriorRefAngle poly C hconv hC +
          (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)))
        ((sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
          (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))) ∧
        x ∈ poly.hull ℝ := by exact Iff.rfl

/-- Angular bounds for the `i`-th vertex section in `(0, π)`. -/
theorem sortedVertexAngles_section_bounds {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) ∈ Ioo 0 π ∧
      (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈ Ioo 0 π ∧
      (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) <
        (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∧
      0 < (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
        (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) ∧
      (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
        (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) < π :=
  let h0 := sortedVertexAngles_mem_Ioo poly C hconv hC
    (List.getElem_mem (lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)))
  let h1 := sortedVertexAngles_mem_Ioo poly C hconv hC
    (List.getElem_mem (Nat.add_lt_of_lt_sub i.isLt))
  let hlt := ((sortedLT_sortedVertexAngles poly C hconv hC).getElem_lt_getElem_iff
    (hi := lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))
    (hj := Nat.add_lt_of_lt_sub i.isLt)).mpr (Nat.lt_succ_self i.1)
  ⟨h0, h1, hlt, sub_pos.mpr hlt, by linarith [h0.1, h1.2]⟩

/-- Every point `x ∈ poly.hull ℝ` has ray angle between the minimum and maximum entries of
`sortedVertexAngles`. -/
theorem ccwAngle_hull_mem_Icc_first_last {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ poly.hull ℝ) :
    have h2 : 2 ≤ (sortedVertexAngles poly C hconv hC).length :=
      two_le_sortedVertexAngles_length poly C hconv hC
    ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
      (planeToComplexL2 (x - C)) ∈
      Icc ((sortedVertexAngles poly C hconv hC)[0]'(by omega))
        ((sortedVertexAngles poly C hconv hC)[(sortedVertexAngles poly C hconv hC).length -
          1]'(by omega)) := by
  have h2 := two_le_sortedVertexAngles_length poly C hconv hC
  have hm0 := sortedVertexAngles_mem_Ioo poly C hconv hC
    (List.getElem_mem (show 0 < (sortedVertexAngles poly C hconv hC).length by omega))
  have hml := sortedVertexAngles_mem_Ioo poly C hconv hC
    (List.getElem_mem (show (sortedVertexAngles poly C hconv hC).length - 1 <
      (sortedVertexAngles poly C hconv hC).length by omega))
  have hslt := sortedLT_sortedVertexAngles poly C hconv hC
  have h0l : (sortedVertexAngles poly C hconv hC)[0]'(by omega) <
      (sortedVertexAngles poly C hconv hC)[(sortedVertexAngles poly C hconv hC).length -
        1]'(by omega) :=
    (hslt.getElem_lt_getElem_iff (hi := by omega) (hj := by omega)).mpr (by omega)
  dsimp only
  rw [← (mem_sector_rel_iff_ccwAngle (ne_of_mem_hull hC hx) hm0 hml h0l
    (ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hx)).1]
  refine convexHull_min ?_ (convex_closedSector C _ _) (Polygon.hull_def ℝ poly ▸ hx)
  rintro _ ⟨k, rfl⟩
  rw [(mem_sector_rel_iff_ccwAngle (ne_of_mem_hull hC (poly.apply_mem_hull ℝ k)) hm0 hml h0l
    (ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC (poly.apply_mem_hull ℝ k))).1]
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (mem_sortedVertexAngles_iff.mpr ⟨k, rfl⟩)
  rw [← hj_eq]; exact ⟨hslt.getElem_le_getElem_iff.mpr (Nat.zero_le j),
    hslt.getElem_le_getElem_iff.mpr (Nat.le_sub_one_of_lt hj)⟩

/-- Exhaustive covering: `⋃ i, closedVertexSection poly C hconv hC i = poly.hull ℝ`. -/
theorem iUnion_closedVertexSection_eq {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) : ⋃ i : Fin ((sortedVertexAngles poly C hconv hC).length - 1),
      closedVertexSection poly C hconv hC i = poly.hull ℝ := by
  refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_right) fun x hx ↦ ?_
  have h2 := two_le_sortedVertexAngles_length poly C hconv hC
  have hccw := ccwAngle_hull_mem_Icc_first_last poly C hconv hC hx
  let S := Finset.univ.filter fun k : Fin ((sortedVertexAngles poly C hconv hC).length - 1) ↦
    (sortedVertexAngles poly C hconv hC)[k.1]'(lt_of_lt_of_le k.isLt (Nat.sub_le _ 1)) ≤
      ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (x - C))
  have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hccw.1⟩⟩
  let i := S.max' hSne; have hb := sortedVertexAngles_section_bounds poly C hconv hC i
  refine mem_iUnion.mpr ⟨i, (mem_sector_rel_iff_ccwAngle (ne_of_mem_hull hC hx)
    hb.1 hb.2.1 hb.2.2.1 (ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hx)).1.mpr
    ⟨(Finset.mem_filter.mp (S.max'_mem hSne)).2, ?_⟩, hx⟩
  by_cases hlast : i.1 + 1 = (sortedVertexAngles poly C hconv hC).length - 1
  · convert hccw.2 using 2
  · exact le_of_not_gt fun hgt ↦ Nat.not_succ_le_self i.1
      (S.le_max' ⟨i.1 + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩))

/-- Angular bounds for points in `closedVertexSection poly C hconv hC i`. -/
theorem mem_closedVertexSection_ccw {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {C x : EuclideanSpace ℝ (Fin 2)} {hconv : poly.IsStrictlyPosConvex stdPlaneOrientation}
    {hC : C ∉ poly.hull ℝ} {i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)}
    (hx : x ∈ closedVertexSection poly C hconv hC i) :
    ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
      (planeToComplexL2 (x - C)) ∈
      Icc ((sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)))
        ((sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)) :=
  have hb := sortedVertexAngles_section_bounds poly C hconv hC i
  (mem_sector_rel_iff_ccwAngle (ne_of_mem_hull hC (mem_closedVertexSection_iff.mp hx).2) hb.1
    hb.2.1 hb.2.2.1 (ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC
      (mem_closedVertexSection_iff.mp hx).2)).1.mp (mem_closedVertexSection_iff.mp hx).1

/-- Open vertex sections are pairwise disjoint. -/
theorem openVertexSection_disjoint {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {i j : Fin ((sortedVertexAngles poly C hconv hC).length - 1)}
    (hij : i ≠ j) :
    Disjoint (openVertexSection poly C hconv hC i) (openVertexSection poly C hconv hC j) := by
  suffices hmain : ∀ {a b : Fin ((sortedVertexAngles poly C hconv hC).length - 1)}, a < b →
      Disjoint (openVertexSection poly C hconv hC a) (openVertexSection poly C hconv hC b) from
    (lt_or_gt_of_ne hij).elim hmain (hmain · |>.symm)
  intro a b hlt; refine Set.disjoint_left.mpr fun x hxa hxb ↦ ?_
  rw [mem_openVertexSection_iff] at hxa hxb
  have hba := sortedVertexAngles_section_bounds poly C hconv hC a
  have hbb := sortedVertexAngles_section_bounds poly C hconv hC b
  have hψ := ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hxa.2
  have hma :=
    (mem_sector_rel_iff_ccwAngle (ne_of_mem_hull hC hxa.2) hba.1 hba.2.1 hba.2.2.1 hψ).2.mp hxa.1
  have hmb :=
    (mem_sector_rel_iff_ccwAngle (ne_of_mem_hull hC hxa.2) hbb.1 hbb.2.1 hbb.2.2.1 hψ).2.mp hxb.1
  linarith [hma.2, hmb.1, ((sortedLT_sortedVertexAngles poly C hconv hC).getElem_le_getElem_iff
    (hi := Nat.add_lt_of_lt_sub a.isLt) (hj := lt_of_lt_of_le b.isLt (Nat.sub_le _ 1))).mpr hlt]

/-- Distinct closed vertex sections intersect in a set of planar Lebesgue measure zero. -/
theorem volume_inter_closedVertexSection_eq_zero {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    {i j : Fin ((sortedVertexAngles poly C hconv hC).length - 1)} (hij : i ≠ j) :
    volume (closedVertexSection poly C hconv hC i ∩
      closedVertexSection poly C hconv hC j) = 0 := by
  suffices hmain : ∀ {a b : Fin ((sortedVertexAngles poly C hconv hC).length - 1)}, a < b →
      volume (closedVertexSection poly C hconv hC a ∩
        closedVertexSection poly C hconv hC b) = 0 from
    (lt_or_gt_of_ne hij).elim hmain fun h ↦ by rw [inter_comm]; exact hmain h
  intro a b hlt
  rcases eq_or_lt_of_le (show a.1 + 1 ≤ b.1 from hlt) with heq | hlt'
  · refine measure_mono_null (fun x ⟨hxa, hxb⟩ ↦ ?_) (volume_closedRay_eq_zero C
      (exteriorRefAngle poly C hconv hC +
        (sortedVertexAngles poly C hconv hC)[b.1]'(lt_of_lt_of_le b.isLt (Nat.sub_le _ 1))))
    have hψ_eq : ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (x - C)) =
        (sortedVertexAngles poly C hconv hC)[b.1]'(lt_of_lt_of_le b.isLt (Nat.sub_le _ 1)) :=
      le_antisymm (by
          have ha := (mem_closedVertexSection_ccw hxa).2; simp only [heq] at ha; exact ha)
        (mem_closedVertexSection_ccw hxb).1
    have hvec := sub_eq_norm_smul_unitDir C x (exteriorRefAngle poly C hconv hC)
    rw [hψ_eq] at hvec
    exact mem_closedRay_iff.mpr ⟨‖x - C‖, norm_nonneg _, eq_add_of_sub_eq' hvec⟩
  · refine measure_mono_null (fun x ⟨hxa, hxb⟩ ↦ False.elim ?_) measure_empty
    linarith [(mem_closedVertexSection_ccw hxa).2, (mem_closedVertexSection_ccw hxb).1,
      ((sortedLT_sortedVertexAngles poly C hconv hC).getElem_lt_getElem_iff (hi :=
        Nat.add_lt_of_lt_sub a.isLt) (hj := lt_of_lt_of_le b.isLt (Nat.sub_le _ 1))).mpr hlt']

/-- Every closed vertex section is measurable. -/
theorem measurableSet_closedVertexSection {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    MeasurableSet (closedVertexSection poly C hconv hC i) :=
  have hb := sortedVertexAngles_section_bounds poly C hconv hC i
  closedVertexSection_def _ _ _ _ _ ▸ (measurableSet_closedSector C hb.2.2.2.1 hb.2.2.2.2).inter
    poly.isCompact_hull.isClosed.measurableSet

/-- Every closed vertex section has finite planar Lebesgue measure. -/
theorem measure_closedVertexSection_ne_top {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    volume (closedVertexSection poly C hconv hC i) ≠ ⊤ :=
  ((measure_mono fun _ hx ↦ (mem_closedVertexSection_iff.mp hx).2).trans_lt
    poly.isCompact_hull.measure_lt_top).ne

/-- Exact planar area additivity over `closedVertexSection`. -/
theorem volume_real_hull_eq_sum_sections {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) : volume.real (poly.hull ℝ) =
      ∑ i : Fin ((sortedVertexAngles poly C hconv hC).length - 1),
        volume.real (closedVertexSection poly C hconv hC i) := by
  rw [← iUnion_closedVertexSection_eq poly C hconv hC,
    show ⋃ i, closedVertexSection poly C hconv hC i =
      ⋃ i ∈ (Finset.univ : Finset (Fin ((sortedVertexAngles poly C hconv hC).length - 1))),
        closedVertexSection poly C hconv hC i by ext x; simp,
    measureReal_biUnion_finset₀
      (fun i _ j _ hij ↦ volume_inter_closedVertexSection_eq_zero poly C hconv hC hij)
      (fun i _ ↦ (measurableSet_closedVertexSection poly C hconv hC i).nullMeasurableSet)
      fun i _ ↦ measure_closedVertexSection_ne_top poly C hconv hC i]

/-- Every ray strictly between the minimum and maximum vertex ray angles meets `interior
(poly.hull ℝ)`. -/
theorem exists_mem_interior_hull_on_ray {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ) {α : ℝ}
    (hlo : (sortedVertexAngles poly C hconv hC)[0]'(by
      have := two_le_sortedVertexAngles_length poly C hconv hC; omega) < α)
    (hhi : α < (sortedVertexAngles poly C hconv hC)[(sortedVertexAngles poly C hconv hC).length -
      1]'(by have := two_le_sortedVertexAngles_length poly C hconv hC; omega)) :
    ∃ x ∈ interior (poly.hull ℝ),
      ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (x - C)) = α := by
  have h2 := two_le_sortedVertexAngles_length poly C hconv hC
  let θ₀ := exteriorRefAngle poly C hconv hC
  have h0m := List.getElem_mem (l := sortedVertexAngles poly C hconv hC) (n := 0) (by omega)
  have hlm := List.getElem_mem (l := sortedVertexAngles poly C hconv hC)
    (n := (sortedVertexAngles poly C hconv hC).length - 1) (by omega)
  have hα : α ∈ Ioo 0 π := ⟨(sortedVertexAngles_mem_Ioo poly C hconv hC h0m).1.trans hlo,
    hhi.trans (sortedVertexAngles_mem_Ioo poly C hconv hC hlm).2⟩
  obtain ⟨k₁, hk₁⟩ := mem_sortedVertexAngles_iff.mp h0m
  obtain ⟨k₂, hk₂⟩ := mem_sortedVertexAngles_iff.mp hlm
  let g := (Finset.univ : Finset (Fin n)).centroid ℝ poly
  have hg := hconv.centroid_mem_interior_hull
  let d : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ stdPlaneOrientation.areaForm (unitDir (θ₀ + α)) (x - C)
  have hd_sgn : ∀ x ∈ poly.hull ℝ,
      (0 < d x ↔ α < ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C))) ∧
      (d x < 0 ↔ ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) < α) := by
    intro x hx; have hr := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_hull hC hx))
    have hψ := ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hx
    have hdx : d x = ‖x - C‖ * Real.sin
        (ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) - α) := by
      dsimp [d]; conv_lhs => rw [sub_eq_norm_smul_unitDir C x θ₀]
      simp only [map_smul, areaForm_unitDir_unitDir, smul_eq_mul]; ring_nf
    have hdx' : -d x = ‖x - C‖ * Real.sin
        (α - ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C))) := by
      rw [hdx, ← mul_neg, ← Real.sin_neg]; congr 2; ring
    have hdI : ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) - α ∈
        Ioo (-π) π := ⟨by linarith [hψ.1, hα.2], by linarith [hψ.2, hα.1]⟩
    have hdI' : α - ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) ∈
        Ioo (-π) π := ⟨by linarith [hψ.2, hα.1], by linarith [hψ.1, hα.2]⟩
    exact ⟨by rw [hdx, mul_pos_iff_of_pos_left hr, sin_pos_iff_pos_of_mem_Ioo_neg_pi_pi hdI,
        sub_pos],
      by rw [← neg_pos, hdx', mul_pos_iff_of_pos_left hr,
        sin_pos_iff_pos_of_mem_Ioo_neg_pi_pi hdI', sub_pos]⟩
  have d_eq : ∀ x ∈ poly.hull ℝ, d x = 0 →
      ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) = α := fun x hx h0 ↦
    le_antisymm (not_lt.mp ((hd_sgn x hx).1.not.mp h0.not_gt))
      (not_lt.mp ((hd_sgn x hx).2.not.mp h0.not_lt))
  have hseg : ∀ {p : EuclideanSpace ℝ (Fin 2)}, p ∈ poly.hull ℝ →
      (d g < 0 ∧ 0 < d p ∨ 0 < d g ∧ d p < 0) → ∃ x ∈ interior (poly.hull ℝ),
        ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C)) = α := by
    intro p hp hs; let t := d g / (d g - d p)
    have hne : d g - d p ≠ 0 := by rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have ht : 0 < t ∧ t < 1 := hs.elim
      (fun ⟨_, _⟩ ↦ ⟨div_pos_of_neg_of_neg ‹_› (by linarith),
        (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩)
      (fun ⟨_, _⟩ ↦ ⟨div_pos ‹_› (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩)
    have hx_int := (poly.convex_hull ℝ).openSegment_interior_self_subset_interior hg hp
      ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, by ring, rfl⟩
    refine ⟨_, hx_int, d_eq _ (interior_subset hx_int) ?_⟩
    have hsub : (1 - t) • g + t • p - C = (1 - t) • (g - C) + t • (p - C) := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    dsimp [d]; rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change (1 - t) * d g + t * d p = 0; dsimp [t]; field_simp [hne]; ring
  rcases lt_trichotomy (d g) 0 with hdg | hdg | hdg
  · exact hseg (poly.apply_mem_hull ℝ k₂)
      (Or.inl ⟨hdg, (hd_sgn _ (poly.apply_mem_hull ℝ k₂)).1.mpr (hk₂ ▸ hhi)⟩)
  · exact ⟨g, hg, d_eq g (interior_subset hg) hdg⟩
  · exact hseg (poly.apply_mem_hull ℝ k₁)
      (Or.inr ⟨hdg, (hd_sgn _ (poly.apply_mem_hull ℝ k₁)).2.mpr (hk₁ ▸ hlo)⟩)

/-- Every open vertex section `openVertexSection poly C hconv hC i` has positive measure. -/
theorem volume_openVertexSection_pos {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    0 < volume (openVertexSection poly C hconv hC i) := by
  have h2 := two_le_sortedVertexAngles_length poly C hconv hC
  have hb := sortedVertexAngles_section_bounds poly C hconv hC i
  let α := ((sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) +
    (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)) / 2
  have hslt := sortedLT_sortedVertexAngles poly C hconv hC
  have hlo : (sortedVertexAngles poly C hconv hC)[0]'(by omega) < α := by
    have := (hslt.getElem_le_getElem_iff (hi := by omega)
      (hj := lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))).mpr (Nat.zero_le i.1)
    dsimp only [α]; linarith [hb.2.2.1]
  have hhi : α < (sortedVertexAngles poly C hconv hC)[(sortedVertexAngles poly C hconv hC).length -
      1]'(by omega) := by
    have := (hslt.getElem_le_getElem_iff (hi := Nat.add_lt_of_lt_sub i.isLt)
      (hj := by omega)).mpr (Nat.le_sub_one_of_lt (Nat.add_lt_of_lt_sub i.isLt))
    dsimp only [α]; linarith [hb.2.2.1]
  obtain ⟨x, hx_int, hx_ang⟩ := exists_mem_interior_hull_on_ray poly C hconv hC hlo hhi
  have hx_sec : x ∈ openSector C (exteriorRefAngle poly C hconv hC +
        (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)))
      ((sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
        (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))) := by
    rw [(mem_sector_rel_iff_ccwAngle (ne_of_mem_hull hC (interior_subset hx_int))
      hb.1 hb.2.1 hb.2.2.1 (ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC
      (interior_subset hx_int))).2, hx_ang]
    exact ⟨by dsimp [α]; linarith [hb.2.2.1], by dsimp [α]; linarith [hb.2.2.1]⟩
  exact ((isOpen_openSector C hb.2.2.2.1 hb.2.2.2.2).inter isOpen_interior |>.measure_pos
    volume ⟨x, hx_sec, hx_int⟩).trans_le
    (measure_mono (openVertexSection_def _ _ _ _ _ ▸ inter_subset_inter_right _ interior_subset))

/-- Every closed vertex section has strictly positive planar real area. -/
theorem volume_real_closedVertexSection_pos {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    0 < volume.real (closedVertexSection poly C hconv hC i) :=
  measureReal_def _ _ ▸ ENNReal.toReal_pos
    ((volume_openVertexSection_pos poly C hconv hC i).trans_le (measure_mono fun _ hx ↦
      mem_closedVertexSection_iff.mpr ⟨openSector_subset_closedSector _ _ _
        (mem_openVertexSection_iff.mp hx).1, (mem_openVertexSection_iff.mp hx).2⟩)).ne'
    (measure_closedVertexSection_ne_top poly C hconv hC i)

/-- Every closed vertex section is nonempty. -/
theorem nonempty_closedVertexSection {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) :
    (closedVertexSection poly C hconv hC i).Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  have hpos := volume_real_closedVertexSection_pos poly C hconv hC i
  rw [h, measureReal_empty] at hpos; linarith

end VertexPartitioning

end Papers.arxiv_2309_15573
