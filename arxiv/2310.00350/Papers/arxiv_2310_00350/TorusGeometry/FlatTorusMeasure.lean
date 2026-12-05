module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Torus.HausdorffDimension
public import PaperLib.Probability.StochasticGeometry.BooleanPercolation.Subcritical

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Flat Torus Haar Measure and Local Euclidean Change of Variables

Translation invariance, atomlessness, exact and upper-bounded ball volumes, and local-to-Euclidean
Lebesgue integral change of variables for `Dynamics.flatTorusHaarMeasure d` on `Dynamics.FlatTorus
d`, supporting the Poisson random geometric graph analysis in Section 6 and Appendices A–B of
Bobrowski–Skraba (`arXiv:2310.00350v1`).

## Main declarations

- `Papers.arxiv_2310_00350.measurePreserving_add_left_flatTorusHaarMeasure`,
  `Papers.arxiv_2310_00350.flatTorusHaarMeasure_add_left`,
  `Papers.arxiv_2310_00350.flatTorusHaarMeasure_image_add_left`: translation invariance of
  normalized Haar measure on `FlatTorus d`.
- `Papers.arxiv_2310_00350.flatTorusHaarMeasure_singleton_eq_zero`: atomlessness for `1 ≤ d`.
- `Papers.arxiv_2310_00350.flatTorusHaarMeasure_image_flatTorusQuotient_of_injOn`,
  `Papers.arxiv_2310_00350.flatTorusHaarMeasure_image_flatTorusQuotient`,
  `Papers.arxiv_2310_00350.flatTorusHaarMeasure_image_flatTorusQuotient_le`: measure preservation
  and upper bound under `Dynamics.flatTorusQuotient d`.
- `Papers.arxiv_2310_00350.volume_ball_eq_unitBallVolume`,
  `Papers.arxiv_2310_00350.flatTorusHaarMeasure_closedBall`,
  `Papers.arxiv_2310_00350.flatTorusHaarMeasure_ball`,
  `Papers.arxiv_2310_00350.flatTorusHaarMeasure_closedBall_le`: exact and universal ball volumes.
- `Papers.arxiv_2310_00350.measurePreserving_add_flatTorusQuotient_closedBall`,
  `Papers.arxiv_2310_00350.lintegral_flatTorus_closedBall_eq`: local-to-Euclidean change of
  variables on closed balls of radius `r < 1 / 2`.

## Source correspondence

- `main.tex` Section 6.1 & 6.3, Appendices A–B (lines 475–714): flat torus $\mathbb{T}^d$ Haar
  measure and local Euclidean integration.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal

section FlatTorusMeasure

/-- Left translation `y ↦ x + y` preserves `Dynamics.flatTorusHaarMeasure d`. -/
theorem measurePreserving_add_left_flatTorusHaarMeasure (d : ℕ) (x : FlatTorus d) :
    MeasurePreserving (x + ·) (flatTorusHaarMeasure d) (flatTorusHaarMeasure d) := by
  let e := flatTorusContinuousAddEquivUnitAddTorus d
  have hmp : MeasurePreserving e (flatTorusHaarMeasure d)
      (volume : Measure (UnitAddTorus (Fin d))) :=
    measurePreserving_flatTorusContinuousAddEquivUnitAddTorus d
  have hmp_symm : MeasurePreserving e.symm (volume : Measure (UnitAddTorus (Fin d)))
      (flatTorusHaarMeasure d) :=
    hmp.symm e.toHomeomorph.toMeasurableEquiv
  have hadd : MeasurePreserving (e x + ·) (volume : Measure (UnitAddTorus (Fin d)))
      (volume : Measure (UnitAddTorus (Fin d))) :=
    MeasureTheory.measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin d))) (e x)
  have hcomp : (x + · : FlatTorus d → FlatTorus d) = e.symm ∘ (e x + ·) ∘ e := by
    ext y
    simp only [Function.comp_apply, ← map_add]
    exact (e.symm_apply_apply (x + y)).symm
  rw [hcomp]
  exact hmp_symm.comp (hadd.comp hmp)

/-- Scoped left translation invariance of `Dynamics.flatTorusHaarMeasure d`. -/
scoped instance instIsAddLeftInvariantFlatTorusHaarMeasure (d : ℕ) :
    (flatTorusHaarMeasure d).IsAddLeftInvariant :=
  ⟨fun x ↦ (measurePreserving_add_left_flatTorusHaarMeasure d x).map_eq⟩

/-- Scoped right translation invariance of `Dynamics.flatTorusHaarMeasure d`. -/
scoped instance instIsAddRightInvariantFlatTorusHaarMeasure (d : ℕ) :
    (flatTorusHaarMeasure d).IsAddRightInvariant :=
  ⟨fun x ↦ by
    have h : (· + x : FlatTorus d → FlatTorus d) = (x + ·) := funext fun y ↦ add_comm y x
    rw [h]
    exact (measurePreserving_add_left_flatTorusHaarMeasure d x).map_eq⟩

/-- Left-translation preimage invariance of `flatTorusHaarMeasure d`. -/
theorem flatTorusHaarMeasure_add_left (d : ℕ) (x : FlatTorus d) (s : Set (FlatTorus d)) :
    flatTorusHaarMeasure d ((x + ·) ⁻¹' s) = flatTorusHaarMeasure d s :=
  measure_preimage_add (flatTorusHaarMeasure d) x s

/-- Left-translation image invariance of `flatTorusHaarMeasure d`. -/
theorem flatTorusHaarMeasure_image_add_left (d : ℕ) (x : FlatTorus d) (s : Set (FlatTorus d)) :
    flatTorusHaarMeasure d ((x + ·) '' s) = flatTorusHaarMeasure d s := by
  have heq : (x + ·) '' s = (-x + ·) ⁻¹' s := by
    ext y
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy, neg_add_cancel_left]; exact hz,
      fun hy ↦ ⟨-x + y, hy, add_neg_cancel_left x y⟩⟩
  rw [heq, flatTorusHaarMeasure_add_left]

/-- Fundamental half-open cell `(k i, k i + 1]` in `EuclideanSpace ℝ (Fin d)`. -/
private def torusCell (d : ℕ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, (k i : ℝ) < x.ofLp i ∧ x.ofLp i ≤ (k i : ℝ) + 1}

private lemma measurableSet_torusCell (d : ℕ) (k : Fin d → ℤ) :
    MeasurableSet (torusCell d k) := by
  have heq : torusCell d k = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
      (Set.pi Set.univ fun i : Fin d ↦ Set.Ioc (k i : ℝ) ((k i : ℝ) + 1)) := by
    ext x
    simp [torusCell]
  rw [heq]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)

private lemma pairwise_disjoint_torusCell (d : ℕ) : Pairwise (Disjoint on torusCell d) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  wlog hlt : k₁ i < k₂ i generalizing k₁ k₂
  · exact this hne.symm hx₂ hx₁ hi.symm (lt_of_le_of_ne (not_lt.mp hlt) hi.symm)
  have h1 := hx₁ i
  have h2 := hx₂ i
  have hle : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
  linarith

private lemma iUnion_torusCell (d : ℕ) : (⋃ k : Fin d → ℤ, torusCell d k) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨fun i ↦ ⌈x.ofLp i⌉ - 1, fun i ↦ ?_⟩
  push_cast
  have h1 : x.ofLp i ≤ (⌈x.ofLp i⌉ : ℝ) := Int.le_ceil (x.ofLp i)
  have h2 : (⌈x.ofLp i⌉ : ℝ) - 1 < x.ofLp i := by linarith [Int.ceil_lt_add_one (x.ofLp i)]
  exact ⟨h2, by linarith⟩

private lemma flatTorusQuotient_eq_iff_sub_mem {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} :
    flatTorusQuotient d x = flatTorusQuotient d y ↔ x - y ∈ intLatticeSubgroup d := by
  rw [← QuotientAddGroup.eq_zero_iff]
  change flatTorusQuotient d x = flatTorusQuotient d y ↔ flatTorusQuotient d (x - y) = 0
  rw [map_sub, sub_eq_zero]

private lemma injOn_flatTorusQuotient_torusCell_zero (d : ℕ) :
    Set.InjOn (flatTorusQuotient d) (torusCell d 0) := by
  intro x hx y hy hxy
  rcases mem_intLatticeSubgroup_iff.mp (flatTorusQuotient_eq_iff_sub_mem.mp hxy) with ⟨m, hm⟩
  ext i
  have hxi := hx i
  have hyi := hy i
  simp only [Pi.zero_apply, Int.cast_zero, zero_add] at hxi hyi
  have hm_i : x.ofLp i - y.ofLp i = (m i : ℝ) := by
    simpa [intCastVec_ofLp_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hm.symm
  have hlt1 : (m i : ℝ) < 1 := by linarith
  have hgt1 : (-1 : ℝ) < (m i : ℝ) := by linarith
  have hm0 : m i = 0 := by
    have h1 : m i < 1 := by exact_mod_cast hlt1
    have h2 : -1 < m i := by exact_mod_cast hgt1
    omega
  rw [hm0, Int.cast_zero] at hm_i
  linarith

private lemma measurableSet_and_measure_image_torusCell_zero {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBm : MeasurableSet B) (hB : B ⊆ torusCell d 0) :
    MeasurableSet (flatTorusQuotient d '' B) ∧
      flatTorusHaarMeasure d (flatTorusQuotient d '' B) = volume B := by
  have : StandardBorelSpace (torusCell d 0) := (measurableSet_torusCell d 0).standardBorel
  let q : torusCell d 0 → FlatTorus d := fun x ↦ flatTorusQuotient d x.1
  have hq_meas : Measurable q :=
    (lipschitzWith_one_flatTorusQuotient d).continuous.measurable.comp measurable_subtype_coe
  have hq_inj : Function.Injective q := fun x y hxy ↦
    Subtype.ext (injOn_flatTorusQuotient_torusCell_zero d x.2 y.2 hxy)
  have hq_emb : MeasurableEmbedding q := hq_meas.measurableEmbedding hq_inj
  have himg_eq : flatTorusQuotient d '' B = q '' (Subtype.val ⁻¹' B) := by
    ext z
    simp only [mem_image, mem_preimage, Subtype.exists, q]
    exact ⟨fun ⟨x, hxB, hxz⟩ ↦ ⟨x, hB hxB, hxB, hxz⟩, fun ⟨x, _, hxB, hxz⟩ ↦ ⟨x, hxB, hxz⟩⟩
  have hmeas_img : MeasurableSet (flatTorusQuotient d '' B) := by
    rw [himg_eq]
    exact hq_emb.measurableSet_image.mpr (measurable_subtype_coe hBm)
  refine ⟨hmeas_img, ?_⟩
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have hcomp_meas : Measurable (flatTorusQuotient d ∘ e.symm) :=
    ((lipschitzWith_one_flatTorusQuotient d).continuous.comp e.symm.continuous).measurable
  rw [flatTorusHaarMeasure_def, Measure.map_apply hcomp_meas hmeas_img,
    Measure.restrict_apply (hcomp_meas hmeas_img)]
  have hpre : (flatTorusQuotient d ∘ e.symm) ⁻¹' (flatTorusQuotient d '' B) ∩
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) = e.symm ⁻¹' B := by
    ext u
    simp only [mem_inter_iff, mem_preimage, Function.comp_apply, mem_image, Set.mem_pi,
      mem_univ, forall_true_left, mem_Ioc]
    refine ⟨fun ⟨⟨x, hxB, hxq⟩, hu⟩ ↦ ?_, fun huB ↦ ⟨⟨e.symm u, huB, rfl⟩, fun i ↦ ?_⟩⟩
    · have hu_cell : e.symm u ∈ torusCell d 0 := fun i ↦ by simpa [e] using hu i
      have hxe : x = e.symm u :=
        injOn_flatTorusQuotient_torusCell_zero d (hB hxB) hu_cell hxq
      rwa [← hxe]
    · simpa [e] using hB huB i
  rw [hpre]
  exact (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hBm.nullMeasurableSet

private lemma flatTorusQuotient_intCastVec (d : ℕ) (k : Fin d → ℤ) :
    flatTorusQuotient d (intCastVec d k) = 0 := by
  have h : intCastVec d k ∈ intLatticeSubgroup d := mem_intLatticeSubgroup_iff.mpr ⟨k, rfl⟩
  exact (QuotientAddGroup.eq_zero_iff (intCastVec d k)).mpr h

private lemma measurableSet_and_measure_image_torusCell {d : ℕ} (k : Fin d → ℤ)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBm : MeasurableSet B) (hB : B ⊆ torusCell d k) :
    MeasurableSet (flatTorusQuotient d '' B) ∧
      flatTorusHaarMeasure d (flatTorusQuotient d '' B) = volume B := by
  let B₀ : Set (EuclideanSpace ℝ (Fin d)) := (-intCastVec d k + ·) '' B
  have hB₀_eq : B₀ = (intCastVec d k + ·) ⁻¹' B := by
    ext x
    simp only [B₀, mem_image, mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, add_neg_cancel_left]; exact hy,
      fun hx ↦ ⟨intCastVec d k + x, hx, neg_add_cancel_left _ _⟩⟩
  have hB₀m : MeasurableSet B₀ := by
    rw [hB₀_eq]
    exact (measurable_const_add _) hBm
  have hB₀_sub : B₀ ⊆ torusCell d 0 := by
    rintro x ⟨y, hyB, rfl⟩ i
    have hyk := hB hyB i
    simp only [Pi.zero_apply, Int.cast_zero, zero_add]
    have hcoord : (-intCastVec d k + y).ofLp i = -(k i : ℝ) + y.ofLp i := by
      simp [intCastVec_ofLp_apply]
    rw [hcoord]
    exact ⟨by linarith, by linarith⟩
  have himg_eq : flatTorusQuotient d '' B = flatTorusQuotient d '' B₀ := by
    ext z
    simp only [B₀, mem_image]
    refine ⟨fun ⟨y, hyB, hyz⟩ ↦ ⟨-intCastVec d k + y, ⟨y, hyB, rfl⟩, ?_⟩,
      fun ⟨x, ⟨y, hyB, hxy⟩, hxz⟩ ↦ ⟨y, hyB, ?_⟩⟩
    · rw [map_add, map_neg, flatTorusQuotient_intCastVec, neg_zero, zero_add, hyz]
    · rw [← hxy, map_add, map_neg, flatTorusQuotient_intCastVec, neg_zero, zero_add] at hxz
      exact hxz
  have hvol : volume B₀ = volume B := by
    rw [hB₀_eq]
    exact measure_preimage_add volume (intCastVec d k) B
  rw [himg_eq, ← hvol]
  exact measurableSet_and_measure_image_torusCell_zero hB₀m hB₀_sub

/-- The image of any Borel set in `EuclideanSpace ℝ (Fin d)` under `flatTorusQuotient d` is
Borel measurable. -/
theorem measurableSet_image_flatTorusQuotient {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) : MeasurableSet (flatTorusQuotient d '' A) := by
  have hcov : flatTorusQuotient d '' A =
      ⋃ k : Fin d → ℤ, flatTorusQuotient d '' (A ∩ torusCell d k) := by
    rw [← image_iUnion, ← inter_iUnion, iUnion_torusCell, inter_univ]
  rw [hcov]
  exact MeasurableSet.iUnion fun k ↦
    (measurableSet_and_measure_image_torusCell k (hAm.inter (measurableSet_torusCell d k))
      inter_subset_right).1

/-- For every Borel set `A ⊆ EuclideanSpace ℝ (Fin d)`, `flatTorusHaarMeasure d (π_d '' A) ≤
volume A`. -/
theorem flatTorusHaarMeasure_image_flatTorusQuotient_le {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A) :
    flatTorusHaarMeasure d (flatTorusQuotient d '' A) ≤ volume A := by
  have hcov : flatTorusQuotient d '' A =
      ⋃ k : Fin d → ℤ, flatTorusQuotient d '' (A ∩ torusCell d k) := by
    rw [← image_iUnion, ← inter_iUnion, iUnion_torusCell, inter_univ]
  have hAcov : A = ⋃ k : Fin d → ℤ, A ∩ torusCell d k := by
    rw [← inter_iUnion, iUnion_torusCell, inter_univ]
  have hdisj : Pairwise (Disjoint on fun k : Fin d → ℤ ↦ A ∩ torusCell d k) :=
    fun k₁ k₂ hne ↦ (pairwise_disjoint_torusCell d hne).mono inter_subset_right inter_subset_right
  calc flatTorusHaarMeasure d (flatTorusQuotient d '' A)
      = flatTorusHaarMeasure d (⋃ k : Fin d → ℤ, flatTorusQuotient d '' (A ∩ torusCell d k)) := by
          rw [hcov]
    _ ≤ ∑' k : Fin d → ℤ, flatTorusHaarMeasure d (flatTorusQuotient d '' (A ∩ torusCell d k)) :=
          measure_iUnion_le _
    _ = ∑' k : Fin d → ℤ, volume (A ∩ torusCell d k) :=
          tsum_congr fun k ↦
            (measurableSet_and_measure_image_torusCell k (hAm.inter (measurableSet_torusCell d k))
              inter_subset_right).2
    _ = volume (⋃ k : Fin d → ℤ, A ∩ torusCell d k) :=
          (measure_iUnion hdisj fun k ↦ hAm.inter (measurableSet_torusCell d k)).symm
    _ = volume A := by rw [← hAcov]

/-- For every Borel set `A ⊆ EuclideanSpace ℝ (Fin d)` on which `flatTorusQuotient d` is injective,
`flatTorusHaarMeasure d (π_d '' A) = volume A`. -/
theorem flatTorusHaarMeasure_image_flatTorusQuotient_of_injOn {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hinj : Set.InjOn (flatTorusQuotient d) A) :
    flatTorusHaarMeasure d (flatTorusQuotient d '' A) = volume A := by
  have hcov : flatTorusQuotient d '' A =
      ⋃ k : Fin d → ℤ, flatTorusQuotient d '' (A ∩ torusCell d k) := by
    rw [← image_iUnion, ← inter_iUnion, iUnion_torusCell, inter_univ]
  have hAcov : A = ⋃ k : Fin d → ℤ, A ∩ torusCell d k := by
    rw [← inter_iUnion, iUnion_torusCell, inter_univ]
  have hdisj : Pairwise (Disjoint on fun k : Fin d → ℤ ↦ A ∩ torusCell d k) :=
    fun k₁ k₂ hne ↦ (pairwise_disjoint_torusCell d hne).mono inter_subset_right inter_subset_right
  have hdisj_img :
      Pairwise (Disjoint on fun k : Fin d → ℤ ↦ flatTorusQuotient d '' (A ∩ torusCell d k)) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hxeq⟩
    have h12 : x₁ = x₂ := hinj hx₁.1 hx₂.1 hxeq.symm
    exact Set.disjoint_left.mp (hdisj hne) hx₁ (h12 ▸ hx₂)
  calc flatTorusHaarMeasure d (flatTorusQuotient d '' A)
      = flatTorusHaarMeasure d (⋃ k : Fin d → ℤ, flatTorusQuotient d '' (A ∩ torusCell d k)) := by
          rw [hcov]
    _ = ∑' k : Fin d → ℤ, flatTorusHaarMeasure d (flatTorusQuotient d '' (A ∩ torusCell d k)) :=
          measure_iUnion hdisj_img fun k ↦
            (measurableSet_and_measure_image_torusCell k (hAm.inter (measurableSet_torusCell d k))
              inter_subset_right).1
    _ = ∑' k : Fin d → ℤ, volume (A ∩ torusCell d k) :=
          tsum_congr fun k ↦
            (measurableSet_and_measure_image_torusCell k (hAm.inter (measurableSet_torusCell d k))
              inter_subset_right).2
    _ = volume (⋃ k : Fin d → ℤ, A ∩ torusCell d k) :=
          (measure_iUnion hdisj fun k ↦ hAm.inter (measurableSet_torusCell d k)).symm
    _ = volume A := by rw [← hAcov]

/-- For `1 ≤ d`, `flatTorusHaarMeasure d` assigns measure `0` to every singleton `{x}`. -/
theorem flatTorusHaarMeasure_singleton_eq_zero {d : ℕ} (hd : 1 ≤ d) (x : FlatTorus d) :
    flatTorusHaarMeasure d {x} = 0 := by
  obtain ⟨c, rfl⟩ := flatTorusQuotient_surjective d x
  have himg : flatTorusQuotient d '' ({c} : Set (EuclideanSpace ℝ (Fin d))) =
      {flatTorusQuotient d c} := image_singleton
  rw [← himg, flatTorusHaarMeasure_image_flatTorusQuotient_of_injOn (measurableSet_singleton c)
    (injOn_singleton _ _)]
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) h
      simp at h0⟩⟩
  exact measure_singleton c

/-- Scoped atomlessness of `flatTorusHaarMeasure d` for `[NeZero d]`. -/
scoped instance instNullSingletonClassFlatTorusHaarMeasure {d : ℕ} [NeZero d] :
    NullSingletonClass (flatTorusHaarMeasure d) :=
  ⟨flatTorusHaarMeasure_singleton_eq_zero (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))⟩

/-- Every element of `FlatTorus d` admits a minimum-norm Euclidean representative. -/
private lemma exists_lift_norm_eq (d : ℕ) (y : FlatTorus d) :
    ∃ w : EuclideanSpace ℝ (Fin d), flatTorusQuotient d w = y ∧ ‖w‖ = ‖y‖ := by
  obtain ⟨z, rfl⟩ := flatTorusQuotient_surjective d y
  let M : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.Icc ⌊z.ofLp i - (‖z‖ + 1)⌋ ⌈z.ofLp i + (‖z‖ + 1)⌉
  have h0M : (0 : Fin d → ℤ) ∈ M := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hzi : |z.ofLp i| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    have hab := abs_le.mp hzi
    simp only [Pi.zero_apply]
    exact ⟨Int.floor_le_iff.mpr (by push_cast; linarith),
      Int.le_ceil_iff.mpr (by push_cast; linarith)⟩
  obtain ⟨m₀, hm₀M, hm₀_min⟩ :=
    Finset.exists_min_image M (fun m ↦ ‖z - intCastVec d m‖) ⟨0, h0M⟩
  refine ⟨z - intCastVec d m₀, ?_, le_antisymm ?_ ?_⟩
  · rw [map_sub, flatTorusQuotient_intCastVec, sub_zero]
  · refine QuotientAddGroup.le_norm_iff.mpr fun u hu ↦ ?_
    have hmem : -u + z ∈ intLatticeSubgroup d := QuotientAddGroup.eq.mp hu
    rcases mem_intLatticeSubgroup_iff.mp hmem with ⟨m, hm⟩
    have hu_eq : u = z - intCastVec d m := by
      calc u = z - (-u + z) := by abel
        _ = z - intCastVec d m := by rw [hm]
    rw [hu_eq]
    by_cases hmM : m ∈ M
    · exact hm₀_min m hmM
    · have hle0 : ‖z - intCastVec d m₀‖ ≤ ‖z‖ := by
        simpa [map_zero] using hm₀_min 0 h0M
      have hgt : ‖z‖ ≤ ‖z - intCastVec d m‖ := by
        rw [Fintype.mem_piFinset] at hmM
        push Not at hmM
        rcases hmM with ⟨i, hi⟩
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
        have hcoord : |z.ofLp i - (m i : ℝ)| ≤ ‖z - intCastVec d m‖ := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply, intCastVec_ofLp_apply] using
            PiLp.norm_apply_le (z - intCastVec d m) i
        rcases hi with hlt | hgt'
        · have h1 : (m i : ℝ) < z.ofLp i - (‖z‖ + 1) :=
            (Int.cast_lt (R := ℝ).mpr hlt).trans_le (Int.floor_le _)
          linarith [(le_abs_self _).trans hcoord]
        · have h1 : z.ofLp i + (‖z‖ + 1) < (m i : ℝ) :=
            (Int.le_ceil _).trans_lt (Int.cast_lt (R := ℝ).mpr hgt')
          linarith [(neg_le_abs _).trans hcoord]
      exact hle0.trans hgt
  · calc ‖flatTorusQuotient d z‖
        = ‖flatTorusQuotient d (z - intCastVec d m₀)‖ := by
            rw [map_sub, flatTorusQuotient_intCastVec, sub_zero]
      _ ≤ ‖z - intCastVec d m₀‖ := QuotientAddGroup.norm_mk_le_norm

/-- The image of a Euclidean closed ball under `flatTorusQuotient d` is the corresponding closed
ball in `FlatTorus d` (for every radius `r`). -/
theorem image_flatTorusQuotient_closedBall (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    flatTorusQuotient d '' Metric.closedBall c r =
      Metric.closedBall (flatTorusQuotient d c) r := by
  ext y
  simp only [mem_image, Metric.mem_closedBall]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hxy]
    exact (dist_flatTorusQuotient_le d x c).trans hx
  · obtain ⟨w, hwq, hwn⟩ := exists_lift_norm_eq d (y - flatTorusQuotient d c)
    refine ⟨c + w, ?_, by rw [map_add, hwq, add_sub_cancel]⟩
    simpa [dist_eq_norm, add_sub_cancel_left, hwn] using hy

/-- The image of a Euclidean open ball under `flatTorusQuotient d` is the corresponding open ball
in `FlatTorus d` (for every radius `r`). -/
theorem image_flatTorusQuotient_ball (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    flatTorusQuotient d '' Metric.ball c r = Metric.ball (flatTorusQuotient d c) r := by
  ext y
  simp only [mem_image, Metric.mem_ball]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hxy]
    exact (dist_flatTorusQuotient_le d x c).trans_lt hx
  · obtain ⟨w, hwq, hwn⟩ := exists_lift_norm_eq d (y - flatTorusQuotient d c)
    refine ⟨c + w, ?_, by rw [map_add, hwq, add_sub_cancel]⟩
    simpa [dist_eq_norm, add_sub_cancel_left, hwn] using hy

/-- `flatTorusQuotient d` is injective on any open Euclidean ball of radius `r ≤ 1 / 2`. -/
theorem injOn_flatTorusQuotient_ball (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : r ≤ 1 / 2) : Set.InjOn (flatTorusQuotient d) (Metric.ball c r) := by
  intro x hx y hy hxy
  have hmem : x - y ∈ intLatticeSubgroup d := flatTorusQuotient_eq_iff_sub_mem.mp hxy
  have hlt1 : ‖x - y‖ < 1 := by
    rw [← dist_eq_norm]
    calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
      _ = dist x c + dist y c := by rw [dist_comm c y]
      _ < r + r := add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)
      _ ≤ 1 := by linarith
  by_contra hne
  have hge1 : 1 ≤ ‖x - y‖ := norm_ge_one_of_mem_intLatticeSubgroup hmem (sub_ne_zero.mpr hne)
  linarith

/-- `flatTorusQuotient d` is injective on any closed Euclidean ball of radius `r < 1 / 2`. -/
theorem injOn_flatTorusQuotient_closedBall (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : r < 1 / 2) : Set.InjOn (flatTorusQuotient d) (Metric.closedBall c r) :=
  (injOn_flatTorusQuotient_ball d c (r := 1 / 2) le_rfl).mono
    (Metric.closedBall_subset_ball hr)

/-- On any Euclidean closed ball of radius `r ≤ 1 / 4`, `flatTorusQuotient d` preserves exact
pairwise distances. -/
theorem isometryOn_flatTorusQuotient_closedBall {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : r ≤ 1 / 4) : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      dist (flatTorusQuotient d x) (flatTorusQuotient d y) = dist x y := by
  intro x hx y hy
  refine dist_flatTorusQuotient_eq_of_dist_le_half ?_
  calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
    _ = dist x c + dist y c := by rw [dist_comm c y]
    _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp hx) (Metric.mem_closedBall.mp hy)
    _ ≤ 1 / 2 := by linarith

/-- Local measure preservation of `flatTorusQuotient d` on any Borel subset `A ⊆ Metric.ball c
(1 / 2)`. -/
theorem flatTorusHaarMeasure_image_flatTorusQuotient {d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A) (hA : A ⊆ Metric.ball c (1 / 2)) :
    flatTorusHaarMeasure d (flatTorusQuotient d '' A) = volume A :=
  flatTorusHaarMeasure_image_flatTorusQuotient_of_injOn hAm
    ((injOn_flatTorusQuotient_ball d c le_rfl).mono hA)

/-- Exact Lebesgue volume of an open Euclidean ball of positive radius `0 < r`. -/
theorem volume_ball_eq_unitBallVolume {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ d * unitBallVolume d) := by
  have hsub : Metric.closedBall x r ⊆ Metric.ball x r ∪ Metric.sphere x r := fun y hy ↦ by
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hy) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hsphere : volume (Metric.sphere x r) = 0 :=
    Measure.addHaar_sphere_of_ne_zero volume x hr.ne'
  have hle : volume (Metric.closedBall x r) ≤ volume (Metric.ball x r) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hsphere, add_zero]))
  rw [le_antisymm (measure_mono Metric.ball_subset_closedBall) hle,
    volume_closedBall_eq_unitBallVolume x hr.le]

/-- Exact Haar volume of a closed ball of radius `0 ≤ r < 1 / 2` in `FlatTorus d`. -/
theorem flatTorusHaarMeasure_closedBall {d : ℕ} (x : FlatTorus d) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1 / 2) :
    flatTorusHaarMeasure d (Metric.closedBall x r) = ENNReal.ofReal (r ^ d * unitBallVolume d) := by
  obtain ⟨c, rfl⟩ := flatTorusQuotient_surjective d x
  rw [← image_flatTorusQuotient_closedBall,
    flatTorusHaarMeasure_image_flatTorusQuotient measurableSet_closedBall
      (Metric.closedBall_subset_ball hr),
    volume_closedBall_eq_unitBallVolume c hr0]

/-- Exact Haar volume of an open ball of radius `0 ≤ r ≤ 1 / 2` in `FlatTorus d` (`1 ≤ d`). -/
theorem flatTorusHaarMeasure_ball {d : ℕ} (hd : 1 ≤ d) (x : FlatTorus d) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 2) :
    flatTorusHaarMeasure d (Metric.ball x r) = ENNReal.ofReal (r ^ d * unitBallVolume d) := by
  obtain ⟨c, rfl⟩ := flatTorusQuotient_surjective d x
  rw [← image_flatTorusQuotient_ball,
    flatTorusHaarMeasure_image_flatTorusQuotient measurableSet_ball (Metric.ball_subset_ball hr)]
  rcases hr0.eq_or_lt with rfl | hrpos
  · simp [zero_pow (by omega : d ≠ 0)]
  · exact volume_ball_eq_unitBallVolume c hrpos

/-- Universal upper bound on the Haar volume of any closed ball in `FlatTorus d` (`0 ≤ r`). -/
theorem flatTorusHaarMeasure_closedBall_le {d : ℕ} (x : FlatTorus d) {r : ℝ} (hr0 : 0 ≤ r) :
    flatTorusHaarMeasure d (Metric.closedBall x r) ≤
      ENNReal.ofReal (r ^ d * unitBallVolume d) := by
  obtain ⟨c, rfl⟩ := flatTorusQuotient_surjective d x
  rw [← image_flatTorusQuotient_closedBall, ← volume_closedBall_eq_unitBallVolume c hr0]
  exact flatTorusHaarMeasure_image_flatTorusQuotient_le measurableSet_closedBall

/-- For `r < 1 / 2`, the local chart `z ↦ x₀ + flatTorusQuotient d z` is measure-preserving from
`volume.restrict (Metric.closedBall 0 r)` to `(flatTorusHaarMeasure d).restrict (Metric.closedBall
x₀ r)`. -/
theorem measurePreserving_add_flatTorusQuotient_closedBall {d : ℕ} (x₀ : FlatTorus d) {r : ℝ}
    (hr : r < 1 / 2) :
    MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ x₀ + flatTorusQuotient d z)
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r))
      ((flatTorusHaarMeasure d).restrict (Metric.closedBall x₀ r)) := by
  let φ : EuclideanSpace ℝ (Fin d) → FlatTorus d := fun z ↦ x₀ + flatTorusQuotient d z
  have hφ_meas : Measurable φ :=
    (continuous_const.add (lipschitzWith_one_flatTorusQuotient d).continuous).measurable
  refine ⟨hφ_meas, ?_⟩
  ext S hS
  rw [Measure.map_apply hφ_meas hS, Measure.restrict_apply (hφ_meas hS), Measure.restrict_apply hS]
  have himg_ball : φ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r =
      Metric.closedBall x₀ r := by
    obtain ⟨c, rfl⟩ := flatTorusQuotient_surjective d x₀
    have hcomp : φ = flatTorusQuotient d ∘ (c + ·) := funext fun z ↦ by simp [φ, map_add]
    have htr : (c + ·) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r =
        Metric.closedBall c r := by
      ext y
      simp only [mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy, add_sub_cancel_left]; exact hz,
        fun hy ↦ ⟨y - c, hy, add_sub_cancel c y⟩⟩
    rw [hcomp, image_comp, htr, image_flatTorusQuotient_closedBall]
  have hS_img : φ '' (φ ⁻¹' S ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) =
      S ∩ Metric.closedBall x₀ r := by
    rw [image_preimage_inter, himg_ball]
  have hA_sub : φ ⁻¹' S ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
    inter_subset_right.trans (Metric.closedBall_subset_ball hr)
  have hφ_img : φ '' (φ ⁻¹' S ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) =
      (x₀ + ·) '' (flatTorusQuotient d ''
        (φ ⁻¹' S ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)) := by
    rw [← image_comp]; rfl
  rw [← hS_img, hφ_img, flatTorusHaarMeasure_image_add_left,
    flatTorusHaarMeasure_image_flatTorusQuotient
      ((hφ_meas hS).inter measurableSet_closedBall) hA_sub]

/-- Local-to-Euclidean Lebesgue integral change of variables on a closed ball of radius
`r < 1 / 2` in `FlatTorus d`. -/
theorem lintegral_flatTorus_closedBall_eq {d : ℕ} (x₀ : FlatTorus d) {r : ℝ} (hr : r < 1 / 2)
    {g : FlatTorus d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in Metric.closedBall x₀ r, g y ∂(flatTorusHaarMeasure d) =
      ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
        g (x₀ + flatTorusQuotient d z) ∂volume :=
  ((measurePreserving_add_flatTorusQuotient_closedBall x₀ hr).lintegral_comp hg).symm

end FlatTorusMeasure

end Papers.arxiv_2310_00350
