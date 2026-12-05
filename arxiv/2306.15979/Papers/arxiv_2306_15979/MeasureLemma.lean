module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tom Meyerovitch and Omri Nisan Solan, "Automatic continuity of polynomial maps and cocycles",
arXiv:2306.15979, https://arxiv.org/abs/2306.15979 (DOI: https://doi.org/10.1090/proc/17069).
Original paper copyright (c) 2023 Tom Meyerovitch and Omri Nisan Solan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.Basic

import PaperLib.MeasureTheory.Group.SteinhausWeil
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measure-Theoretic Preliminaries for Automatic Continuity of Cocycles

This file establishes the two measure-theoretic tools used to prove automatic continuity of
Haar-measurable cocycles on locally compact Polish groups:

1. The Steinhaus–Weil theorem for locally compact Polish groups: for any left Haar measure `μ` and
   any `μ`-null-measurable subset `E ⊆ G` of positive measure, the identity `1 : G` lies in the
   interior of `E * E⁻¹`.
2. A small-diameter image selection lemma for Carathéodory-type two-variable maps `F : Z × Z → Y`
   between separable metric spaces (with `Z` locally compact) that are continuous in the second
   variable and `μ`-null-measurable in the first variable: every `μ`-null-measurable set `E₀ ⊆ Z`
   of positive measure contains a measurable subset `E ⊆ E₀` of positive measure such that
   `dist (F (x₁, x₂)) (F (y₁, y₂)) < ε` for all `x₁, x₂, y₁, y₂ ∈ E`.

## Main declarations

- `MeasureTheory.one_mem_interior_mul_inv_of_polish_haar_pos`: Steinhaus–Weil theorem for locally
  compact Polish groups (`1 ∈ interior (E * E⁻¹)`).
- `MeasureTheory.exists_measurableSet_small_image_diam`: existence of a positive-measure measurable
  subset `E ⊆ E₀` on which `F` maps `E × E` into a set of diameter strictly less than `ε`.

## Source correspondence

- `poly_cocycle_auto_cont.tex`:
  - `\label{thm:Weil_product_open}`: `MeasureTheory.one_mem_interior_mul_inv_of_polish_haar_pos`.
  - `\label{lem:pos_measure_small_diameter_image}`:
    `MeasureTheory.exists_measurableSet_small_image_diam`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Pointwise

namespace Papers.arxiv_2306_15979

namespace MeasureTheory

/-- **Steinhaus–Weil theorem for locally compact Polish groups**: if `G` is a locally compact
Polish topological group equipped with its Borel `σ`-algebra and a left Haar measure `μ`, and
`E ⊆ G` is a `μ`-null-measurable set with `0 < μ E`, then the identity `1 : G` lies in the
interior of `E * E⁻¹`. -/
theorem one_mem_interior_mul_inv_of_polish_haar_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {E : Set G}
    (hE : NullMeasurableSet E μ) (hEpos : 0 < μ E) :
    (1 : G) ∈ interior (E * E⁻¹) :=
  one_mem_interior_mul_inv_of_nullMeasurableSet_haar_pos μ hE hEpos

/-- **Small-diameter image lemma**: let `Z` and `Y` be separable metric spaces with Borel
`σ`-algebras, with `Z` locally compact, and let `μ` be a measure on `Z` that is finite on compact
sets. Suppose `F : Z × Z → Y` is continuous in the second variable for every fixed first variable
and `μ`-null-measurable in the first variable for every fixed second variable. Then for every
`ε > 0` and every `μ`-null-measurable set `E₀ ⊆ Z` with `0 < μ E₀`, there exists a measurable
subset `E ⊆ E₀` with `0 < μ E` such that `dist (F (x₁, x₂)) (F (y₁, y₂)) < ε` for all
`x₁, x₂, y₁, y₂ ∈ E`. -/
theorem exists_measurableSet_small_image_diam
    {Z Y : Type*} [MetricSpace Z] [SeparableSpace Z] [LocallyCompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    [MetricSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ]
    {F : Z × Z → Y}
    (hF_cont : ∀ x₁, Continuous fun x₂ ↦ F (x₁, x₂))
    (hF_meas : ∀ x₂, NullMeasurable (fun x₁ ↦ F (x₁, x₂)) μ)
    {ε : ℝ} (hε : 0 < ε) {E₀ : Set Z} (hE₀ : NullMeasurableSet E₀ μ) (hE₀_pos : 0 < μ E₀) :
    ∃ E ⊆ E₀, MeasurableSet E ∧ 0 < μ E ∧
      ∀ x₁ ∈ E, ∀ x₂ ∈ E, ∀ y₁ ∈ E, ∀ y₂ ∈ E, dist (F (x₁, x₂)) (F (y₁, y₂)) < ε := by
  obtain ⟨B₀, hB₀E₀, hB₀m, hB₀ae⟩ := hE₀.exists_measurable_subset_ae_eq
  have hB₀_pos : 0 < μ B₀ := by rwa [measure_congr hB₀ae]
  obtain ⟨K, hKB₀, hKc, hK_pos⟩ := hB₀m.exists_lt_isCompact hB₀_pos
  have hKE₀ : K ⊆ E₀ := hKB₀.trans hB₀E₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  obtain ⟨D, hDc, hDdense⟩ := TopologicalSpace.exists_countable_dense K
  obtain ⟨T, hTc, hTdense⟩ := TopologicalSpace.exists_countable_dense C(K, Y)
  set δ : ℝ := ε / 4 with hδ_def
  have hδ : 0 < δ := by positivity
  let Ef : C(K, Y) → Set Z := fun f ↦ {x ∈ K | ∀ y : K, dist (F (x, y.1)) (f y) ≤ δ}
  have hEf_meas : ∀ f : C(K, Y), NullMeasurableSet (Ef f) μ := by
    intro f
    have hEq : Ef f = K ∩ ⋂ y ∈ D, (fun x ↦ F (x, y.1)) ⁻¹' Metric.closedBall (f y) δ := by
      ext x
      simp only [Ef, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, Metric.mem_closedBall]
      refine and_congr_right fun _ ↦ ⟨fun h y _ ↦ h y, fun h y ↦ ?_⟩
      have hcl : IsClosed {z : K | dist (F (x, z.1)) (f z) ≤ δ} :=
        isClosed_le (((hF_cont x).comp continuous_subtype_val).dist f.continuous) continuous_const
      have hsub : D ⊆ {z : K | dist (F (x, z.1)) (f z) ≤ δ} := fun z hz ↦ h z hz
      have hcl_sub := hcl.closure_subset_iff.mpr hsub
      rw [hDdense.closure_eq] at hcl_sub
      exact hcl_sub (mem_univ y)
    rw [hEq]
    refine hKc.isClosed.measurableSet.nullMeasurableSet.inter ?_
    exact NullMeasurableSet.biInter hDc fun y _ ↦
      hF_meas y.1 Metric.isClosed_closedBall.measurableSet
  have hK_sub : K ⊆ ⋃ f ∈ T, Ef f := by
    intro x hx
    let Fx : C(K, Y) := ⟨fun y : K ↦ F (x, y.1), (hF_cont x).comp continuous_subtype_val⟩
    obtain ⟨f, hfT, hdist⟩ := hTdense.exists_dist_lt Fx hδ
    refine mem_biUnion hfT ⟨hx, fun y ↦ ?_⟩
    calc
      dist (F (x, y.1)) (f y) = dist (Fx y) (f y) := rfl
      _ ≤ dist Fx f := ContinuousMap.dist_apply_le_dist y
      _ ≤ δ := hdist.le
  have hex_f : ∃ f ∈ T, 0 < μ (Ef f) := by
    by_contra hall
    push Not at hall
    have hnull : μ (⋃ f ∈ T, Ef f) = 0 :=
      (measure_biUnion_null_iff hTc).mpr fun f hf ↦ nonpos_iff_eq_zero.mp (hall f hf)
    exact hK_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hK_sub).trans hnull.le))
  obtain ⟨f, -, hf_pos⟩ := hex_f
  have hopen_ball : ∀ y : K, ∃ U : Set Z, IsOpen U ∧
      ((Subtype.val : K → Z) ⁻¹' U = f ⁻¹' Metric.ball (f y) (δ / 2)) := fun y ↦
    isOpen_induced_iff.mp (Metric.isOpen_ball.preimage f.continuous)
  choose U hUo hUeq using hopen_ball
  have hK_cov : K ⊆ ⋃ y : K, U y := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have hmem : (⟨x, hx⟩ : K) ∈ (Subtype.val : K → Z) ⁻¹' U ⟨x, hx⟩ := by
      rw [hUeq ⟨x, hx⟩, mem_preimage, Metric.mem_ball, dist_self]
      linarith
    exact hmem
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover U hUo hK_cov
  have hEf_sub : Ef f ⊆ ⋃ y ∈ s, (Ef f ∩ U y) := by
    intro x hx
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs hx.1)
    exact mem_biUnion hys ⟨hx, hxy⟩
  have hex_y : ∃ y ∈ s, 0 < μ (Ef f ∩ U y) := by
    by_contra hall
    push Not at hall
    have hnull : μ (⋃ y ∈ s, (Ef f ∩ U y)) = 0 :=
      (measure_biUnion_null_iff s.countable_toSet).mpr fun y hy ↦ nonpos_iff_eq_zero.mp (hall y hy)
    exact hf_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hEf_sub).trans hnull.le))
  obtain ⟨y₀, -, hy₀_pos⟩ := hex_y
  have hInter_meas : NullMeasurableSet (Ef f ∩ U y₀) μ :=
    (hEf_meas f).inter (hUo y₀).measurableSet.nullMeasurableSet
  obtain ⟨E, hEsub, hEm, hEae⟩ := hInter_meas.exists_measurable_subset_ae_eq
  refine ⟨E, hEsub.trans (inter_subset_left.trans (fun _ hx ↦ hKE₀ hx.1)), hEm, ?_, ?_⟩
  · rwa [measure_congr hEae]
  · intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
    have hx₁' : x₁ ∈ Ef f := (hEsub hx₁).1
    have hx₂' : x₂ ∈ Ef f ∧ x₂ ∈ U y₀ := hEsub hx₂
    have hy₁' : y₁ ∈ Ef f := (hEsub hy₁).1
    have hy₂' : y₂ ∈ Ef f ∧ y₂ ∈ U y₀ := hEsub hy₂
    have h1 : dist (F (x₁, x₂)) (f ⟨x₂, hx₂'.1.1⟩) ≤ δ := hx₁'.2 ⟨x₂, hx₂'.1.1⟩
    have h3 : dist (f ⟨y₂, hy₂'.1.1⟩) (F (y₁, y₂)) ≤ δ := by
      rw [dist_comm]
      exact hy₁'.2 ⟨y₂, hy₂'.1.1⟩
    have hx₂_ball : dist (f ⟨x₂, hx₂'.1.1⟩) (f y₀) < δ / 2 := by
      have hmem : (⟨x₂, hx₂'.1.1⟩ : K) ∈ (Subtype.val : K → Z) ⁻¹' U y₀ := hx₂'.2
      rwa [hUeq y₀, mem_preimage, Metric.mem_ball] at hmem
    have hy₂_ball : dist (f ⟨y₂, hy₂'.1.1⟩) (f y₀) < δ / 2 := by
      have hmem : (⟨y₂, hy₂'.1.1⟩ : K) ∈ (Subtype.val : K → Z) ⁻¹' U y₀ := hy₂'.2
      rwa [hUeq y₀, mem_preimage, Metric.mem_ball] at hmem
    have h2 : dist (f ⟨x₂, hx₂'.1.1⟩) (f ⟨y₂, hy₂'.1.1⟩) < δ := by
      calc
        dist (f ⟨x₂, hx₂'.1.1⟩) (f ⟨y₂, hy₂'.1.1⟩)
            ≤ dist (f ⟨x₂, hx₂'.1.1⟩) (f y₀) + dist (f ⟨y₂, hy₂'.1.1⟩) (f y₀) :=
          dist_triangle_right _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add hx₂_ball hy₂_ball
        _ = δ := by ring
    calc
      dist (F (x₁, x₂)) (F (y₁, y₂))
          ≤ dist (F (x₁, x₂)) (f ⟨x₂, hx₂'.1.1⟩)
            + dist (f ⟨x₂, hx₂'.1.1⟩) (f ⟨y₂, hy₂'.1.1⟩)
            + dist (f ⟨y₂, hy₂'.1.1⟩) (F (y₁, y₂)) := dist_triangle4 _ _ _ _
      _ < δ + δ + δ := by linarith
      _ < ε := by linarith [hδ_def]

end MeasureTheory

end Papers.arxiv_2306_15979
