module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, Pierre-Henri Tournier,
   "Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails",
   arXiv:2306.05833, https://arxiv.org/abs/2306.05833. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2306_05833.ReflectiveFormulation3D

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Order.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Unfolded Outer-Normal Locality

`μHE[2]`-almost everywhere equality of `domainOuterNormal (unfoldedDomain Ω n₀ d₀)` and
`domainOuterNormal Ω` on the unreflected half-space boundary
`frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ < d₀}`, used in Section 4 (Proposition 2 `\label{prop3}`, eqs.
`\eqref{SEE1}` and `\eqref{REE1}`, compiled lines 349–408) of Pironneau & Tournier
(`arXiv:2306.05833v1`).

## Main declarations

- `ae_domainOuterNormal_unfoldedDomain_eq`: `μHE[2]`-almost everywhere equality of
  `domainOuterNormal (unfoldedDomain Ω n₀ d₀)` and `domainOuterNormal Ω` on
  `frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ < d₀}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_05833

open Filter KineticTransport MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

private lemma unfoldedDomain_inter_halfSpace' {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) {n₀ : UnitSphere 3} {d₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀) :
    unfoldedDomain Ω n₀ d₀ ∩ {z | ⟪z, n₀.1⟫_ℝ < d₀} = Ω := by
  refine Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ⟨mem_unfoldedDomain_of_mem hΩo n₀ d₀ hz,
    hΩ_lt z hz⟩)
  have hopen : IsOpen (unfoldedDomain Ω n₀ d₀ ∩ {w | ⟪w, n₀.1⟫_ℝ < d₀}) :=
    (isOpen_unfoldedDomain Ω n₀ d₀).inter
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz)
  have hsub_cl : ball z r ⊆ closure Ω := by
    intro w hw
    have hcl := interior_subset ((unfoldedDomain_def Ω n₀ d₀) ▸ (hr hw).1)
    rw [closure_union] at hcl
    rcases hcl with hwΩ | hwRefl
    · exact hwΩ
    · exfalso
      have hsub_half : closure (mirrorReflect n₀ d₀ '' Ω) ⊆ {u | d₀ ≤ ⟪u, n₀.1⟫_ℝ} :=
        closure_minimal (by
          rintro _ ⟨u, hu, rfl⟩
          rw [Set.mem_ofPred_eq, inner_mirrorReflect]; linarith [hΩ_lt u hu])
          (isClosed_le continuous_const (continuous_id.inner continuous_const))
      have hwlt : ⟪w, n₀.1⟫_ℝ < d₀ := (hr hw).2
      have hwge : d₀ ≤ ⟪w, n₀.1⟫_ℝ := hsub_half hwRefl
      linarith
  let t : ℝ := min (1 / 2) (r / (2 * (‖z - x‖ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hr0 (by linarith [norm_nonneg (z - x)]))
  let w : EuclideanSpace ℝ (Fin 3) := z + t • (z - x)
  have hw_ball : w ∈ ball z r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖z - x‖ ≤ (r / (2 * (‖z - x‖ + 1))) * ‖z - x‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg (z - x)])]
          nlinarith [norm_nonneg (z - x)]
  have hz_eq : z = (1 / (1 + t)) • w + (t / (1 + t)) • x := by
    have h1a : 1 / (1 + t) + t / (1 + t) = 1 := by field_simp [(by linarith : 1 + t ≠ 0)]
    have h2a : 1 / (1 + t) * t - t / (1 + t) = 0 := by
      field_simp [(by linarith : 1 + t ≠ 0)]; ring
    have h1 : (1 / (1 + t) + t / (1 + t)) • z + (1 / (1 + t) * t - t / (1 + t)) • x = z := by
      rw [h1a, h2a, one_smul, zero_smul, add_zero]
    rw [← h1]; dsimp only [w]; module
  rw [hz_eq, ← hΩo.interior_eq]
  exact hΩ.combo_closure_interior_mem_interior (hsub_cl hw_ball) (by rwa [hΩo.interior_eq])
    (div_nonneg zero_le_one (by linarith)) (div_pos ht0 (by linarith))
    (by field_simp [(by linarith : 1 + t ≠ 0)])

/-- On `frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ < d₀}`, the frontier of `unfoldedDomain Ω n₀ d₀`
coincides with `frontier Ω`. -/
theorem frontier_unfoldedDomain_inter_halfSpace {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) {n₀ : UnitSphere 3} {d₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀) :
    frontier (unfoldedDomain Ω n₀ d₀) ∩ {z | ⟪z, n₀.1⟫_ℝ < d₀} =
      frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ < d₀} := by
  ext z; simp only [mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_left fun hz ↦ ?_
  have hU : IsOpen {w : EuclideanSpace ℝ (Fin 3) | ⟪w, n₀.1⟫_ℝ < d₀} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hev : unfoldedDomain Ω n₀ d₀ =ᶠ[𝓝 z] Ω := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact ⟨fun h ↦ (unfoldedDomain_inter_halfSpace' hΩ hΩo hx hΩ_lt).subset ⟨h, hw⟩,
      fun h ↦ mem_unfoldedDomain_of_mem hΩo n₀ d₀ h⟩
  have hcl : z ∈ closure (unfoldedDomain Ω n₀ d₀) ↔ z ∈ closure Ω := by
    simp only [mem_closure_iff_nhds]
    refine ⟨fun h U hU' ↦ ?_, fun h U hU' ↦ ?_⟩
    · have hmem : U ∩ {y | y ∈ unfoldedDomain Ω n₀ d₀ ↔ y ∈ Ω} ∈ 𝓝 z := by
        filter_upwards [hU', hev] with y hyU hyEq using ⟨hyU, hyEq⟩
      obtain ⟨w, hwU, hwW⟩ := h (U ∩ {y | y ∈ unfoldedDomain Ω n₀ d₀ ↔ y ∈ Ω}) hmem
      exact ⟨w, hwU.1, hwU.2.mp hwW⟩
    · have hmem : U ∩ {y | y ∈ unfoldedDomain Ω n₀ d₀ ↔ y ∈ Ω} ∈ 𝓝 z := by
        filter_upwards [hU', hev] with y hyU hyEq using ⟨hyU, hyEq⟩
      obtain ⟨w, hwU, hwΩ⟩ := h (U ∩ {y | y ∈ unfoldedDomain Ω n₀ d₀ ↔ y ∈ Ω}) hmem
      exact ⟨w, hwU.1, hwU.2.mpr hwΩ⟩
  have hint : z ∈ interior (unfoldedDomain Ω n₀ d₀) ↔ z ∈ interior Ω := by
    simp only [mem_interior_iff_mem_nhds]
    exact ⟨fun h ↦ by filter_upwards [h, hev] with y hy1 hy2 using hy2.mp hy1,
      fun h ↦ by filter_upwards [h, hev] with y hy1 hy2 using hy2.mpr hy1⟩
  simp only [frontier, Set.mem_sdiff, hcl, hint]

/-- On `frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ < d₀}`, the outer normal of `unfoldedDomain Ω n₀ d₀`
agrees `μHE[2]`-almost everywhere with `domainOuterNormal Ω`. -/
theorem ae_domainOuterNormal_unfoldedDomain_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {n₀ : UnitSphere 3} {d₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀)
    (hW : Convex ℝ (unfoldedDomain Ω n₀ d₀)) :
    ∀ᵐ y ∂((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (frontier Ω ∩ {z | ⟪z, n₀.1⟫_ℝ < d₀})),
      domainOuterNormal (unfoldedDomain Ω n₀ d₀) y = domainOuterNormal Ω y := by
  let W := unfoldedDomain Ω n₀ d₀
  have hWo : IsOpen W := isOpen_unfoldedDomain Ω n₀ d₀
  have hWb : Bornology.IsBounded W := isBounded_unfoldedDomain hΩb n₀ d₀
  let H : Set (EuclideanSpace ℝ (Fin 3)) := {z | ⟪z, n₀.1⟫_ℝ < d₀}
  have hH_open : IsOpen H := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 3)) := (μHE[2] : Measure _).restrict (frontier Ω ∩ H)
  have hfinΩ : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (frontier Ω) < ∞ := by
    simpa [finrank_euclideanSpace_fin] using
      hΩ.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen hΩo hΩb
  have hfin₀ : μ₀ Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_left).trans_lt hfinΩ
  have _ : IsFiniteMeasure μ₀ := ⟨hfin₀⟩
  have _ : μ₀.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ₀
  have haes_n : ∀ {U : Set (EuclideanSpace ℝ (Fin 3))},
      Convex ℝ U → IsOpen U → Bornology.IsBounded U →
      AEStronglyMeasurable (domainOuterNormal U)
        ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier U)) ∧
      ∀ᵐ y ∂((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier U)),
        ‖domainOuterNormal U y‖ = 1 := by
    intro U hU hUo hUb
    let ν := TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (U.indicator 1)
    have hemb : MeasurableEmbedding ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) →
        EuclideanSpace ℝ (Fin 3)) := MeasurableEmbedding.subtype_coe isOpen_univ.measurableSet
    have hmap : ν.map ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → _) =
        (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier U) := by
      simpa [finrank_euclideanSpace_fin] using
        hU.map_variationMeasure_eq_euclideanHausdorffMeasure_restrict_frontier hUo
    have hfinU : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (frontier U) < ∞ := by
      simpa [finrank_euclideanSpace_fin] using
        hU.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen hUo hUb
    have hν_top : ν Set.univ ≠ ∞ := by
      have : ν Set.univ = (ν.map Subtype.val) Set.univ := by
        rw [Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ]
      rw [this, hmap, Measure.restrict_apply_univ]; exact hfinU.ne
    refine ⟨?_, ?_⟩
    · rw [← hmap, hemb.aestronglyMeasurable_map_iff]
      simp_rw [domainOuterNormal_def]
      have hint_n : Integrable (fun y : (⊤ : Opens _) ↦ TauCeti.outerNormal volume ⊤ U y) ν := by
        have h := TauCeti.integrableOn_outerNormal hν_top
        rwa [integrableOn_univ] at h
      exact hint_n.aestronglyMeasurable
    · rw [← hmap, hemb.ae_map_iff]
      simp_rw [domainOuterNormal_def]
      filter_upwards [TauCeti.ae_mem_reducedBoundary] with y hy
      exact TauCeti.norm_outerNormal hy
  have hgg_set : ∀ {U : Set (EuclideanSpace ℝ (Fin 3))},
      Convex ℝ U → IsOpen U → Bornology.IsBounded U →
      ∀ {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
        ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ y, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
            (fderiv ℝ φ y : _ →ₗ[ℝ] _) * U.indicator 1 y =
          ∫ y in frontier U, ⟪φ y, domainOuterNormal U y⟫_ℝ ∂μHE[2] := by
    intro U hU hUo hUb φ hφ_cd hφ_cs
    have hloc : LocallyIntegrableOn (U.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ))
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) volume :=
      ((locallyIntegrable_const (1 : ℝ)).indicator hUo.measurableSet).locallyIntegrableOn _
    have hper_fin : TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) U < ∞ := by
      rw [Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_inter hU hUo ⊤]
      simpa [finrank_euclideanSpace_fin] using
        Convex.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen hU hUo hUb
    have hfin : ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
        IsCompact K → K ⊆ ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set _) →
        ∃ V : Opens (EuclideanSpace ℝ (Fin 3)), K ⊆ (V : Set _) ∧
          TauCeti.totalVariationOn volume V (U.indicator 1) ≠ ∞ := fun K _ _ ↦
      ⟨⊤, subset_univ K, by rw [← TauCeti.perimeter_def]; exact hper_fin.ne⟩
    have hgg := TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
      hloc hfin hφ_cd hφ_cs (subset_univ _)
    have hemb : MeasurableEmbedding ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) →
        EuclideanSpace ℝ (Fin 3)) := MeasurableEmbedding.subtype_coe isOpen_univ.measurableSet
    rw [hgg]
    simp_rw [← domainOuterNormal_def]
    rw [← hemb.integral_map (fun y ↦ ⟪φ y, domainOuterNormal U y⟫_ℝ),
      hU.map_variationMeasure_eq_euclideanHausdorffMeasure_restrict_frontier hUo,
      finrank_euclideanSpace_fin]
  have hint_nW : Integrable (domainOuterNormal W) μ₀ := by
    obtain ⟨haes, hae1⟩ := haes_n hW hWo hWb
    have hsub : frontier Ω ∩ H ⊆ frontier W := by
      rw [← frontier_unfoldedDomain_inter_halfSpace hΩ hΩo hx hΩ_lt]; exact inter_subset_left
    refine Integrable.of_bound (haes.mono_measure (Measure.restrict_mono hsub le_rfl)) 1 ?_
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hae1] with y hy using by rw [hy]
  have hint_nΩ : Integrable (domainOuterNormal Ω) μ₀ := by
    obtain ⟨haes, hae1⟩ := haes_n hΩ hΩo hΩb
    refine Integrable.of_bound
      (haes.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) 1 ?_
    filter_upwards [ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hae1] with y hy using
      by rw [hy]
  have hgg_pair : ∀ {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ H →
      ∫ y, ⟪φ y, domainOuterNormal W y - domainOuterNormal Ω y⟫_ℝ ∂μ₀ = 0 := by
    intro φ hφ_cd hφ_cs hφ_supp
    have hW_eq := hgg_set hW hWo hWb hφ_cd hφ_cs
    have hΩ_eq := hgg_set hΩ hΩo hΩb hφ_cd hφ_cs
    have hlhs : ∫ y, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ φ y : _ →ₗ[ℝ] _) * W.indicator 1 y =
        ∫ y, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ φ y : _ →ₗ[ℝ] _) * Ω.indicator 1 y := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hyH : y ∈ H
      · have hmem : y ∈ W ↔ y ∈ Ω :=
          ⟨fun h ↦ (unfoldedDomain_inter_halfSpace' hΩ hΩo hx hΩ_lt) ▸ ⟨h, hyH⟩,
           fun h ↦ mem_unfoldedDomain_of_mem hΩo n₀ d₀ h⟩
        by_cases hyΩ : y ∈ Ω
        · simp [hyΩ, hmem.mpr hyΩ]
        · have hyW : y ∉ W := fun h ↦ hyΩ (hmem.mp h)
          simp [hyΩ, hyW]
      · have hyts : y ∉ tsupport φ := fun h ↦ hyH (hφ_supp h)
        have hfd0 : fderiv ℝ φ y = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hyts).fderiv_eq.trans (by simp)
        simp [hfd0]
    have hrhs_restrict : ∀ {U : Set (EuclideanSpace ℝ (Fin 3))},
        ∫ y in frontier U, ⟪φ y, domainOuterNormal U y⟫_ℝ ∂μHE[2] =
          ∫ y in frontier U ∩ H, ⟪φ y, domainOuterNormal U y⟫_ℝ ∂μHE[2] := by
      intro U
      rw [← integral_indicator measurableSet_frontier,
        ← integral_indicator (measurableSet_frontier.inter hH_open.measurableSet)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hyH : y ∈ H
      · by_cases hyF : y ∈ frontier U <;> simp [hyF, hyH]
      · have hy0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hyH (hφ_supp h)
        have hyF : y ∉ frontier U ∩ H := fun h ↦ hyH h.2
        simp [hy0, hyF]
    have hfront_eq : frontier (unfoldedDomain Ω n₀ d₀) ∩ H = frontier Ω ∩ H :=
      frontier_unfoldedDomain_inter_halfSpace hΩ hΩo hx hΩ_lt
    have heqW : ∫ y in frontier Ω ∩ H, ⟪φ y, domainOuterNormal W y⟫_ℝ ∂μHE[2] =
        ∫ y in frontier Ω ∩ H, ⟪φ y, domainOuterNormal Ω y⟫_ℝ ∂μHE[2] := by
      calc ∫ y in frontier Ω ∩ H, ⟪φ y, domainOuterNormal W y⟫_ℝ ∂μHE[2]
          = ∫ y in frontier (unfoldedDomain Ω n₀ d₀) ∩ H,
              ⟪φ y, domainOuterNormal (unfoldedDomain Ω n₀ d₀) y⟫_ℝ ∂μHE[2] := by
              rw [hfront_eq]
        _ = ∫ y in frontier Ω ∩ H, ⟪φ y, domainOuterNormal Ω y⟫_ℝ ∂μHE[2] := by
              rw [← hrhs_restrict, ← hW_eq, hlhs, hΩ_eq, hrhs_restrict]
    obtain ⟨Cφ, hCφ⟩ := hφ_cs.exists_bound_of_continuous hφ_cd.continuous
    have hint1 : Integrable (fun y ↦ ⟪φ y, domainOuterNormal W y⟫_ℝ) μ₀ := by
      refine (hint_nW.norm.const_mul (max Cφ 0)).mono'
        ((hφ_cd.continuous.aestronglyMeasurable).inner hint_nW.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, mul_comm]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((hCφ y).trans (le_max_left _ _)) (norm_nonneg _)
    have hint2 : Integrable (fun y ↦ ⟪φ y, domainOuterNormal Ω y⟫_ℝ) μ₀ := by
      refine (hint_nΩ.norm.const_mul (max Cφ 0)).mono'
        ((hφ_cd.continuous.aestronglyMeasurable).inner hint_nΩ.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, mul_comm]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((hCφ y).trans (le_max_left _ _)) (norm_nonneg _)
    change ∫ y, ⟪φ y, domainOuterNormal W y⟫_ℝ ∂μ₀ = ∫ y, ⟪φ y, domainOuterNormal Ω y⟫_ℝ ∂μ₀ at heqW
    rw [← sub_eq_zero, ← integral_sub hint1 hint2] at heqW
    refine Eq.trans ?_ heqW
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [inner_sub_right]
  obtain ⟨R, _, hRball⟩ := hΩb.subset_ball_lt 0 0
  have hcl_sub : closure Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
    closure_minimal (hRball.trans ball_subset_closedBall) isClosed_closedBall
  let η : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    Real.smoothTransition ((R + 1) ^ (2 : ℕ) + 1 - ⟪y, y⟫_ℝ)
  have hη_cd : ContDiff ℝ 1 η :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_id.inner (𝕜 := ℝ) contDiff_id))).of_le (by norm_cast)
  have hη_one : ∀ y ∈ closure Ω, η y = 1 := by
    intro y hy
    have hny : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hcl_sub hy
    have hle : (1 : ℝ) ≤ (R + 1) ^ (2 : ℕ) + 1 - ⟪y, y⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg y]
    exact Real.smoothTransition.one_of_one_le hle
  have hη_supp : tsupport η ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 2) := by
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
    by_contra hnot
    have hgt : R + 2 < ‖y‖ := lt_of_not_ge (by simpa [mem_closedBall, dist_eq_norm] using hnot)
    have hle : (R + 1) ^ (2 : ℕ) + 1 - ⟪y, y⟫_ℝ ≤ 0 := by
      rw [real_inner_self_eq_norm_sq]; nlinarith
    exact hy (Real.smoothTransition.zero_of_nonpos hle)
  let χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun m y ↦
    Real.smoothTransition ((d₀ - 1 / ((m : ℝ) + 1) - ⟪y, n₀.1⟫_ℝ) * ((m : ℝ) + 1))
  have hχ_cd : ∀ m, ContDiff ℝ 1 (χ m) := fun m ↦
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.inner (𝕜 := ℝ) contDiff_const)).mul
        contDiff_const)).of_le (by norm_cast)
  have hχ_supp : ∀ m, tsupport (χ m) ⊆ H := by
    intro m
    have hsub1 : tsupport (χ m) ⊆ {y : EuclideanSpace ℝ (Fin 3) |
        ⟪y, n₀.1⟫_ℝ ≤ d₀ - 1 / ((m : ℝ) + 1)} :=
      closure_minimal (fun y hy ↦ by
        by_contra hnot
        have hgt : d₀ - 1 / ((m : ℝ) + 1) < ⟪y, n₀.1⟫_ℝ := lt_of_not_ge hnot
        have hle : (d₀ - 1 / ((m : ℝ) + 1) - ⟪y, n₀.1⟫_ℝ) * ((m : ℝ) + 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        exact hy (Real.smoothTransition.zero_of_nonpos hle))
        (isClosed_le (continuous_id.inner continuous_const) continuous_const)
    exact hsub1.trans fun y (hy : ⟪y, n₀.1⟫_ℝ ≤ d₀ - 1 / ((m : ℝ) + 1)) ↦ by
      dsimp only [H, Set.mem_ofPred_eq]
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have hcomp_zero : ∀ (i : Fin 3) (m : ℕ),
      ∀ᵐ y ∂μ₀, χ m y * (domainOuterNormal W y - domainOuterNormal Ω y).ofLp i = 0 := by
    intro i m
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
      χ m y * (domainOuterNormal W y - domainOuterNormal Ω y).ofLp i
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
    have hg_int : Integrable g μ₀ := by
      have hn_diff :
          Integrable (fun y ↦ (domainOuterNormal W y - domainOuterNormal Ω y).ofLp i) μ₀ :=
        proj.integrable_comp (hint_nW.sub hint_nΩ)
      refine (hn_diff.norm.const_mul 1).mono'
        (((hχ_cd m).continuous.aestronglyMeasurable).mul hn_diff.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, one_mul]
      have h0 : 0 ≤ χ m y := Real.smoothTransition.nonneg _
      have h1 : χ m y ≤ 1 := Real.smoothTransition.le_one _
      rw [Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    have h_smooth_orth : ∀ {h : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ 1 h →
        ∫ y, h y * g y ∂μ₀ = 0 := by
      intro h hh
      let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦
        (η y * χ m y * h y) • EuclideanSpace.single i 1
      have hφ_cd : ContDiff ℝ 1 φ :=
        ((hη_cd.mul (hχ_cd m)).mul hh).smul contDiff_const
      have hφ_cs : HasCompactSupport φ :=
        HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 2))
          fun y hy ↦ hη_supp (subset_tsupport _ fun hη0 ↦ hy (by simp [φ, hη0]))
      have hφ_supp : tsupport φ ⊆ H :=
        (closure_minimal (fun y hy ↦ by
          by_contra hχ0
          have hχ_eq : χ m y = 0 :=
            by_contra fun hne ↦ hχ0 (subset_closure (Function.mem_support.mpr hne))
          exact hy (by simp [φ, hχ_eq])) isClosed_closure).trans
          (by simpa [tsupport] using hχ_supp m)
      have h0 := hgg_pair hφ_cd hφ_cs hφ_supp
      refine Eq.trans ?_ h0
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_frontier.inter hH_open.measurableSet)]
        with y hy
      have hyη : η y = 1 := hη_one y hy.1.1
      simp only [φ, g, hyη, one_mul, inner_smul_left, RCLike.conj_to_real,
        EuclideanSpace.inner_single_left, PiLp.sub_apply]
      ring
    let K₀ : Set (EuclideanSpace ℝ (Fin 3)) := closure Ω
    have hK₀ : IsCompact K₀ := hΩb.isCompact_closure
    have _ : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
    have hembK : MeasurableEmbedding ((↑) : K₀ → EuclideanSpace ℝ (Fin 3)) :=
      MeasurableEmbedding.subtype_coe hK₀.isClosed.measurableSet
    let coord : Fin 3 → C(K₀, ℝ) := fun j ↦
      ⟨fun y ↦ (y : EuclideanSpace ℝ (Fin 3)).ofLp j,
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_subtype_val⟩
    let A : Subalgebra ℝ C(K₀, ℝ) := Algebra.adjoin ℝ (Set.range coord)
    have hsep : A.SeparatesPoints := fun y₁ y₂ hne ↦ by
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, (y₁ : EuclideanSpace ℝ (Fin 3)).ofLp j ≠
          (y₂ : EuclideanSpace ℝ (Fin 3)).ofLp j :=
        by_contra fun hall ↦ hne (Subtype.ext (PiLp.ext (by simpa using hall)))
      exact ⟨coord j, ⟨coord j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩, hj⟩
    have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
    let L : C(K₀, ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun f ↦
            ∫ y, Function.extend Subtype.val (fun z : K₀ ↦ f z) (fun _ ↦ 0) y * g y ∂μ₀
          map_add' := fun f₁ f₂ ↦ by
            have hint_f : ∀ f : C(K₀, ℝ), Integrable
                (fun y ↦ Function.extend Subtype.val (fun z : K₀ ↦ f z) (fun _ ↦ 0) y * g y)
                μ₀ :=
              fun f ↦ (hg_int.norm.const_mul ‖f‖).mono'
                ((hembK.measurable_extend f.continuous.measurable
                  measurable_const).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
                (by
                  filter_upwards
                    [ae_restrict_mem (measurableSet_frontier.inter hH_open.measurableSet)]
                    with y hy
                  have hyK : y ∈ K₀ := hy.1.1
                  rw [Subtype.val_injective.extend_apply (fun z : K₀ ↦ f z) (fun _ ↦ 0) ⟨y, hyK⟩,
                    norm_mul]
                  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm ⟨y, hyK⟩) (norm_nonneg _))
            rw [← integral_add (hint_f f₁) (hint_f f₂)]
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem (measurableSet_frontier.inter hH_open.measurableSet)]
              with y hy
            have hyK : y ∈ K₀ := hy.1.1
            simp only [ContinuousMap.add_apply,
              Subtype.val_injective.extend_apply _ (fun _ ↦ (0 : ℝ)) ⟨y, hyK⟩]
            ring
          map_smul' := fun c f ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem (measurableSet_frontier.inter hH_open.measurableSet)]
              with y hy
            have hyK : y ∈ K₀ := hy.1.1
            simp only [ContinuousMap.smul_apply, smul_eq_mul,
              Subtype.val_injective.extend_apply _ (fun _ ↦ (0 : ℝ)) ⟨y, hyK⟩]
            ring }
        (∫ y, ‖g y‖ ∂μ₀)
        fun f ↦ by
          refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ norm_nonneg _) (hg_int.norm.const_mul ‖f‖) ?_).trans_eq
            (by rw [integral_const_mul, mul_comm]))
          filter_upwards [ae_restrict_mem (measurableSet_frontier.inter hH_open.measurableSet)]
            with y hy
          have hyK : y ∈ K₀ := hy.1.1
          rw [Subtype.val_injective.extend_apply (fun z : K₀ ↦ f z) (fun _ ↦ 0) ⟨y, hyK⟩,
            norm_mul]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm ⟨y, hyK⟩) (norm_nonneg _)
    have hA_zero : ∀ f : C(K₀, ℝ), L f = 0 := by
      intro f
      have hA_sub : (A : Set C(K₀, ℝ)) ⊆ {f | L f = 0} := fun f hf ↦ by
        have hex : ∃ h : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 1 h ∧
            ∀ y : K₀, f y = h y := by
          induction hf using Algebra.adjoin_induction with
          | mem _ hm =>
            obtain ⟨j, rfl⟩ := hm
            exact ⟨fun y ↦ y.ofLp j,
              (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).contDiff, fun _ ↦ rfl⟩
          | algebraMap r => exact ⟨fun _ ↦ r, contDiff_const, fun _ ↦ rfl⟩
          | add _ _ _ _ ih₁ ih₂ =>
            obtain ⟨h₁, hh₁, he₁⟩ := ih₁; obtain ⟨h₂, hh₂, he₂⟩ := ih₂
            exact ⟨h₁ + h₂, hh₁.add hh₂, fun y ↦ by simp [he₁ y, he₂ y]⟩
          | mul _ _ _ _ ih₁ ih₂ =>
            obtain ⟨h₁, hh₁, he₁⟩ := ih₁; obtain ⟨h₂, hh₂, he₂⟩ := ih₂
            exact ⟨h₁ * h₂, hh₁.mul hh₂, fun y ↦ by simp [he₁ y, he₂ y]⟩
        obtain ⟨h, hh, he⟩ := hex
        change ∫ y, Function.extend Subtype.val (fun z : K₀ ↦ f z) (fun _ ↦ 0) y * g y ∂μ₀ = 0
        refine Eq.trans ?_ (h_smooth_orth hh)
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_frontier.inter hH_open.measurableSet)]
          with y hy
        have hyK : y ∈ K₀ := hy.1.1
        rw [Subtype.val_injective.extend_apply (fun z : K₀ ↦ f z) (fun _ ↦ 0) ⟨y, hyK⟩, he ⟨y, hyK⟩]
      exact closure_minimal hA_sub (isClosed_eq L.continuous continuous_const)
        (by rw [← Subalgebra.topologicalClosure_coe, htop]; trivial :
          f ∈ closure (A : Set C(K₀, ℝ)))
    have hC_int_zero : ∀ {C : Set (EuclideanSpace ℝ (Fin 3))}, IsCompact C →
        ∫ y in C, g y ∂μ₀ = 0 := by
      intro C hCcomp
      let φn : ℕ → C(K₀, ℝ) := fun n ↦
        ⟨fun y ↦ (hCcomp.isClosed.apprSeq n (y : EuclideanSpace ℝ (Fin 3)) : ℝ),
          NNReal.continuous_coe.comp ((hCcomp.isClosed.apprSeq n).continuous.comp
            continuous_subtype_val)⟩
      have hlim : Tendsto (fun n ↦ L (φn n)) atTop (𝓝 (∫ y in C, g y ∂μ₀)) := by
        rw [← integral_indicator hCcomp.isClosed.measurableSet]
        refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖g y‖)
          (fun n ↦ by
            refine (((NNReal.continuous_coe.comp
              (hCcomp.isClosed.apprSeq n).continuous).aestronglyMeasurable.mul
              hg_int.aestronglyMeasurable)).congr ?_
            filter_upwards [ae_restrict_mem (measurableSet_frontier.inter hH_open.measurableSet)]
              with y hy
            have hyK : y ∈ K₀ := hy.1.1
            rw [Subtype.val_injective.extend_apply _ (fun _ ↦ (0 : ℝ)) ⟨y, hyK⟩]; rfl)
          hg_int.norm
          (fun n ↦ by
            filter_upwards [ae_restrict_mem (measurableSet_frontier.inter hH_open.measurableSet)]
              with y hy
            have hyK : y ∈ K₀ := hy.1.1
            rw [Subtype.val_injective.extend_apply _ (fun _ ↦ (0 : ℝ)) ⟨y, hyK⟩]
            change ‖(hCcomp.isClosed.apprSeq n y : ℝ) * g y‖ ≤ ‖g y‖
            rw [norm_mul]
            have hnn : 0 ≤ (hCcomp.isClosed.apprSeq n y : ℝ) := NNReal.coe_nonneg _
            rw [Real.norm_of_nonneg hnn]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (NNReal.coe_le_one.2 (HasOuterApproxClosed.apprSeq_apply_le_one _ n y)))
          (by
            filter_upwards [ae_restrict_mem (measurableSet_frontier.inter hH_open.measurableSet)]
              with y hy
            have hyK : y ∈ K₀ := hy.1.1
            have hlim_y := (NNReal.continuous_coe.tendsto _).comp
              (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hCcomp.isClosed) y)
            have hcongr_n : (fun n ↦ Function.extend Subtype.val
                (fun z : K₀ ↦ φn n z) (fun _ ↦ (0 : ℝ)) y * g y) =
                fun n ↦ (hCcomp.isClosed.apprSeq n y : ℝ) * g y := funext fun n ↦ by
              rw [Subtype.val_injective.extend_apply _ (fun _ ↦ (0 : ℝ)) ⟨y, hyK⟩]; rfl
            rw [hcongr_n]
            by_cases hyC : y ∈ C
            · simpa [hyC] using hlim_y.mul_const (g y)
            · simpa [hyC] using hlim_y.mul_const (g y))
      simp_rw [hA_zero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hset_zero : ∀ (s : Set (EuclideanSpace ℝ (Fin 3))), MeasurableSet s →
        ∫ y in s, g y ∂μ₀ = 0 := by
      intro s hs
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδpos, hδ⟩ := exists_pos_setLIntegral_lt_of_measure_lt hg_int.2.ne
          (ENNReal.ofReal_pos.mpr hε).ne'
        obtain ⟨C, hCs, hCcomp, hClt⟩ :=
          hs.exists_isCompact_sdiff_lt (measure_ne_top μ₀ s) hδpos.ne'
        have hdiff : ‖∫ y in s \ C, g y ∂μ₀‖ < ε := by
          refine (norm_integral_le_integral_norm _).trans_lt ?_
          have hδ' := hδ (s \ C) hClt
          rw [← ofReal_integral_norm_eq_lintegral_eNorm hg_int.integrableOn] at hδ'
          exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hδ'
        have hadd : ∫ y in s, g y ∂μ₀ = (∫ y in C, g y ∂μ₀) + ∫ y in s \ C, g y ∂μ₀ := by
          rw [← setIntegral_union disjoint_sdiff_self_right (hs.diff hCcomp.measurableSet)
            (hg_int.integrableOn.mono_set hCs) (hg_int.integrableOn.mono_set Set.sdiff_subset),
            union_sdiff_cancel hCs]
        rw [Real.norm_eq_abs] at hdiff
        linarith [hC_int_zero hCcomp, le_abs_self (∫ y in s \ C, g y ∂μ₀)]
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδpos, hδ⟩ := exists_pos_setLIntegral_lt_of_measure_lt hg_int.2.ne
          (ENNReal.ofReal_pos.mpr hε).ne'
        obtain ⟨C, hCs, hCcomp, hClt⟩ :=
          hs.exists_isCompact_sdiff_lt (measure_ne_top μ₀ s) hδpos.ne'
        have hdiff : ‖∫ y in s \ C, g y ∂μ₀‖ < ε := by
          refine (norm_integral_le_integral_norm _).trans_lt ?_
          have hδ' := hδ (s \ C) hClt
          rw [← ofReal_integral_norm_eq_lintegral_eNorm hg_int.integrableOn] at hδ'
          exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hδ'
        have hadd : ∫ y in s, g y ∂μ₀ = (∫ y in C, g y ∂μ₀) + ∫ y in s \ C, g y ∂μ₀ := by
          rw [← setIntegral_union disjoint_sdiff_self_right (hs.diff hCcomp.measurableSet)
            (hg_int.integrableOn.mono_set hCs) (hg_int.integrableOn.mono_set Set.sdiff_subset),
            union_sdiff_cancel hCs]
        rw [Real.norm_eq_abs] at hdiff
        linarith [hC_int_zero hCcomp, neg_le_abs (∫ y in s \ C, g y ∂μ₀)]
    have hnn1 : 0 ≤ᵐ[μ₀] g :=
      ae_nonneg_of_forall_setIntegral_nonneg hg_int fun s hs _ ↦ (hset_zero s hs).ge
    have hnn2 : 0 ≤ᵐ[μ₀] -g :=
      ae_nonneg_of_forall_setIntegral_nonneg hg_int.neg fun s hs _ ↦ by
        simp only [Pi.neg_apply, integral_neg, hset_zero s hs, neg_zero, le_refl]
    filter_upwards [hnn1, hnn2] with y hy1 hy2
    exact le_antisymm (neg_nonneg.mp hy2) hy1
  have hall_comp : ∀ i : Fin 3, ∀ᵐ y ∂μ₀,
      (domainOuterNormal W y - domainOuterNormal Ω y).ofLp i = 0 := by
    intro i
    filter_upwards [ae_all_iff.mpr (hcomp_zero i),
      ae_restrict_mem (measurableSet_frontier.inter hH_open.measurableSet)] with y hym hyH
    have hlt : ⟪y, n₀.1⟫_ℝ < d₀ := hyH.2
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / (d₀ - ⟪y, n₀.1⟫_ℝ))
    have hpos : 0 < d₀ - ⟪y, n₀.1⟫_ℝ := sub_pos.mpr hlt
    have hm1 : (1 : ℝ) ≤ (d₀ - 1 / ((m : ℝ) + 1) - ⟪y, n₀.1⟫_ℝ) * ((m : ℝ) + 1) := by
      have hm_gt : 2 / (d₀ - ⟪y, n₀.1⟫_ℝ) < (m : ℝ) + 1 := hm.trans (by linarith)
      rw [div_lt_iff₀ hpos] at hm_gt
      have hmul : (d₀ - 1 / ((m : ℝ) + 1) - ⟪y, n₀.1⟫_ℝ) * ((m : ℝ) + 1) =
          (d₀ - ⟪y, n₀.1⟫_ℝ) * ((m : ℝ) + 1) - 1 := by
        field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
      linarith
    have hχ1 : χ m y = 1 := Real.smoothTransition.one_of_one_le hm1
    have h0 := hym m
    rwa [hχ1, one_mul] at h0
  filter_upwards [hall_comp 0, hall_comp 1, hall_comp 2] with y h0 h1 h2
  rw [← sub_eq_zero]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> assumption

/-- `μHE[2]`-almost everywhere unit norm of the reduced-boundary outer normal on a convex open
set in `ℝ³`. -/
lemma ae_norm_domainOuterNormal_eq_one {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : Convex ℝ U) (hUo : IsOpen U) :
    ∀ᵐ y ∂((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier U)),
      ‖domainOuterNormal U y‖ = 1 := by
  let ν := TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (U.indicator 1)
  have hemb : MeasurableEmbedding ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) →
      EuclideanSpace ℝ (Fin 3)) := MeasurableEmbedding.subtype_coe isOpen_univ.measurableSet
  have hmap : ν.map ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → _) =
      (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier U) := by
    simpa [finrank_euclideanSpace_fin] using
      hU.map_variationMeasure_eq_euclideanHausdorffMeasure_restrict_frontier hUo
  rw [← hmap, hemb.ae_map_iff]
  simp_rw [domainOuterNormal_def]
  filter_upwards [TauCeti.ae_mem_reducedBoundary] with y hy
  exact TauCeti.norm_outerNormal hy

/-- Strong measurability of `domainOuterNormal U` with respect to `μHE[2].restrict (frontier U)`. -/
lemma aestronglyMeasurable_domainOuterNormal {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : Convex ℝ U) (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    AEStronglyMeasurable (domainOuterNormal U)
      ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier U)) := by
  let μFU : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier U)
  have hfinU : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (frontier U) < ∞ := by
    simpa [finrank_euclideanSpace_fin] using
      hU.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen hUo hUb
  let ν := TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (U.indicator 1)
  have hemb : MeasurableEmbedding ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) →
      EuclideanSpace ℝ (Fin 3)) := MeasurableEmbedding.subtype_coe isOpen_univ.measurableSet
  have hmap : ν.map ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → _) = μFU := by
    simpa [finrank_euclideanSpace_fin, μFU] using
      hU.map_variationMeasure_eq_euclideanHausdorffMeasure_restrict_frontier hUo
  change AEStronglyMeasurable (domainOuterNormal U) μFU
  rw [← hmap, hemb.aestronglyMeasurable_map_iff]
  simp_rw [domainOuterNormal_def]
  have hν_top : ν Set.univ ≠ ∞ := by
    have : ν Set.univ = (ν.map Subtype.val) Set.univ := by
      rw [Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ]
    rw [this, hmap, Measure.restrict_apply_univ]; exact hfinU.ne
  have hint_n := TauCeti.integrableOn_outerNormal hν_top
  rw [integrableOn_univ] at hint_n
  exact hint_n.aestronglyMeasurable

/-- Continuity of the spherical mirror reflection map `dirReflect n₀` on `UnitSphere 3`. -/
lemma continuous_dirReflect (n₀ : UnitSphere 3) : Continuous (dirReflect n₀) := by
  refine Continuous.subtype_mk ?_ _
  have heq : (fun u : UnitSphere 3 ↦ (dirReflect n₀ u).1) =
      fun u ↦ u.1 - (2 * ⟪u.1, n₀.1⟫_ℝ) • n₀.1 := funext (coe_dirReflect n₀)
  have h2 : Continuous fun u : UnitSphere 3 ↦ (2 * ⟪u.1, n₀.1⟫_ℝ) • n₀.1 :=
    Continuous.smul (f := fun u : UnitSphere 3 ↦ 2 * ⟪u.1, n₀.1⟫_ℝ) (g := fun _ ↦ n₀.1)
      (continuous_const.mul (continuous_subtype_val.inner continuous_const)) continuous_const
  rw [heq]
  exact continuous_subtype_val.sub h2

/-- Globally continuous extension of `mirrorBouncePoint n₀ d₀ x` obtained by clamping the
denominator away from zero. -/
def safeMirrorBouncePoint (n₀ : UnitSphere 3) (d₀ : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let xRefl := mirrorReflect n₀ d₀ x
  let δ := (d₀ - ⟪x, n₀.1⟫_ℝ) / 2
  let den := max δ (2 * d₀ - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ)
  xRefl + ((d₀ - ⟪x, n₀.1⟫_ℝ) / den) • (y - xRefl)

/-- Continuity of `safeMirrorBouncePoint n₀ d₀ x` when `⟪x, n₀.1⟫_ℝ < d₀`. -/
lemma continuous_safeMirrorBouncePoint (n₀ : UnitSphere 3) (d₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d₀) :
    Continuous (safeMirrorBouncePoint n₀ d₀ x) := by
  have hδ : 0 < (d₀ - ⟪x, n₀.1⟫_ℝ) / 2 := half_pos (sub_pos.mpr hx)
  have hden : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦
      max ((d₀ - ⟪x, n₀.1⟫_ℝ) / 2) (2 * d₀ - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ) :=
    continuous_const.max (continuous_const.sub (continuous_id.inner continuous_const))
  have hcoef : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦
      (d₀ - ⟪x, n₀.1⟫_ℝ) /
        max ((d₀ - ⟪x, n₀.1⟫_ℝ) / 2) (2 * d₀ - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ) :=
    continuous_const.div hden fun y ↦ (lt_of_lt_of_le hδ (le_max_left _ _)).ne'
  exact continuous_const.add (hcoef.smul (continuous_id.sub continuous_const))

/-- Agreement of `safeMirrorBouncePoint n₀ d₀ x y` with `mirrorBouncePoint n₀ d₀ x y` on the
closed half-space `{y | ⟪y, n₀.1⟫_ℝ ≤ d₀}`. -/
lemma safeMirrorBouncePoint_eq_of_le (n₀ : UnitSphere 3) (d₀ : ℝ)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : ⟪x, n₀.1⟫_ℝ < d₀) (hy : ⟪y, n₀.1⟫_ℝ ≤ d₀) :
    safeMirrorBouncePoint n₀ d₀ x y = mirrorBouncePoint n₀ d₀ x y := by
  dsimp only [safeMirrorBouncePoint]
  rw [mirrorBouncePoint_def]
  have hmax : max ((d₀ - ⟪x, n₀.1⟫_ℝ) / 2) (2 * d₀ - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ) =
      2 * d₀ - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ :=
    max_eq_right (by linarith)
  rw [hmax]

/-- Borel measurability of `boundaryExitTime Ω` restricted to `closure Ω × UnitSphere 3` for a
bounded open convex domain `Ω ⊂ ℝ³`. -/
lemma measurable_boundaryExitTime_on_closure {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    Measurable fun p : closure Ω × UnitSphere 3 ↦ boundaryExitTime Ω p.1.1 p.2 := by
  refine measurable_of_Ioi fun a ↦ ?_
  change MeasurableSet {p : closure Ω × UnitSphere 3 | a < boundaryExitTime Ω p.1.1 p.2}
  by_cases ha : a < 0
  · have heq : {p : closure Ω × UnitSphere 3 | a < boundaryExitTime Ω p.1.1 p.2} = Set.univ := by
      ext p; simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
      rw [boundaryExitTime_def]
      exact ha.trans_le (le_csSup (boundaryExitTime_bddAbove hΩb p.1.1 p.2)
        ⟨le_rfl, fun _ ht ↦ absurd ht.2 (not_lt.mpr ht.1.le)⟩)
    rw [heq]; exact isOpen_univ.measurableSet
  · push Not at ha
    have heq : {p : closure Ω × UnitSphere 3 | a < boundaryExitTime Ω p.1.1 p.2} =
        ⋃ r ∈ Ioi a, {p : closure Ω × UnitSphere 3 | p.1.1 - r • p.2.1 ∈ Ω} := by
      ext ⟨⟨z, hz⟩, u⟩; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_Ioi, exists_prop]
      refine ⟨fun hlt ↦ ?_, fun ⟨r, har, hrΩ⟩ ↦ ?_⟩
      · rw [boundaryExitTime_def] at hlt
        have hne : {s : ℝ | 0 ≤ s ∧ ∀ t ∈ Ioo (0 : ℝ) s, z - t • u.1 ∈ Ω}.Nonempty :=
          ⟨0, le_rfl, fun _ ht ↦ absurd ht.2 (not_lt.mpr ht.1.le)⟩
        obtain ⟨s, hs, has⟩ := exists_lt_of_lt_csSup hne hlt
        refine ⟨(a + s) / 2, by linarith, hs.2 _ ⟨by linarith, by linarith⟩⟩
      · have hr0 : 0 < r := ha.trans_lt har
        rw [boundaryExitTime_def]
        refine har.trans_le (le_csSup (boundaryExitTime_bddAbove hΩb z u) ⟨hr0.le, fun τ hτ ↦ ?_⟩)
        set α : ℝ := τ / r
        have hα0 : 0 < α := div_pos hτ.1 hr0
        have hα1 : 0 < 1 - α := sub_pos.mpr ((div_lt_one hr0).mpr hτ.2)
        have hpt : z - τ • u.1 = (1 - α) • z + α • (z - r • u.1) := by
          dsimp only [α]; rw [smul_sub, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hr0.ne']
          module
        rw [hpt, ← hΩo.interior_eq]
        exact hΩ.combo_closure_interior_mem_interior hz (by rwa [hΩo.interior_eq])
          hα1.le hα0 (by ring)
    rw [heq]
    refine (isOpen_biUnion fun r _ ↦ hΩo.preimage ?_).measurableSet
    have h2 : Continuous fun p : closure Ω × UnitSphere 3 ↦ r • p.2.1 :=
      (continuous_const : Continuous fun _ : closure Ω × UnitSphere 3 ↦ r).smul
        (continuous_subtype_val.comp continuous_snd)
    exact (continuous_subtype_val.comp continuous_fst).sub h2

/-- For a bounded set `Ω` and `z ∈ closure Ω`, the backward boundary entry point lies in
`closure Ω`. -/
lemma boundaryEntryPoint_mem_closure_of_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩb : Bornology.IsBounded Ω) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ closure Ω)
    (u : UnitSphere 3) : boundaryEntryPoint Ω z u ∈ closure Ω := by
  set T := boundaryExitTime Ω z u
  have hT_nn : 0 ≤ T := by
    dsimp only [T]; rw [boundaryExitTime_def]
    exact le_csSup (boundaryExitTime_bddAbove hΩb z u)
      ⟨le_rfl, fun _ ht ↦ absurd ht.2 (not_lt.mpr ht.1.le)⟩
  rcases eq_or_lt_of_le hT_nn with h0 | hpos
  · rw [boundaryEntryPoint_def]; change z - T • u.1 ∈ closure Ω; rw [← h0, zero_smul, sub_zero]
    exact hz
  · refine mem_closure_iff_seq_limit.mpr ⟨fun m : ℕ ↦
        z - ((1 - 1 / ((m : ℝ) + 2)) * T) • u.1, fun m ↦ ?_, ?_⟩
    · have hn : 0 < 1 - 1 / ((m : ℝ) + 2) := by
        rw [sub_pos, div_lt_one (by positivity)]; linarith
      exact sub_smul_mem_of_mem_Ioo_boundaryExitTime (mul_pos hn hpos)
        (by nlinarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity])
    · have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2
          tendsto_natCast_atTop_atTop))
      have hlim : Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) + 2)) * T) atTop (𝓝 T) := by
        simpa [one_div] using hsub.mul_const T
      rw [boundaryEntryPoint_def]
      exact tendsto_const_nhds.sub (hlim.smul_const u.1)

end Papers.arxiv_2306_05833
