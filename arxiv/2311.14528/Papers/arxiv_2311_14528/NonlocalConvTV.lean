module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.Defs

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.BoundedVariation.Convolution
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Whole-Line Convolution Total Variation Bounds

This module establishes whole-line distributional total-variation inequalities for `L¹`-convolutions
and the nonlocal look-ahead convolution `nonlocalConv ε η u`:

* `totalVariationOn_convolution_le_of_integrable`: `TotVar(ρ ⋆ u) ≤ ‖ρ‖_{L¹} · TotVar(u)` for any
  `ρ ∈ L¹(ℝ)` and `u ∈ L^∞(ℝ)`.
* `totalVariationOn_nonlocalConv_le` and `totalVariationOn_nonlocalConv_le_of_admissible`:
  `TotVar(nonlocalConv ε η u) ≤ ‖η‖_{L¹} · TotVar(u)` and `≤ TotVar(u)` for admissible `η`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped Convolution ENNReal Topology

section NonlocalConvTV

private lemma locallyIntegrable_convolution_of_integrable_memLp {ρ u : ℝ → ℝ}
    (hρ : Integrable ρ volume) (hu : MemLp u ⊤ volume) :
    LocallyIntegrable (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  have hprod : Integrable (Function.uncurry fun z y : ℝ ↦ ρ y • u (z - y))
      ((volume.restrict K).prod volume) :=
    TauCeti.integrable_convolution_integrand_restrict hρ hu hK.measure_lt_top
  refine hprod.integral_prod_left.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp [Function.uncurry]; rw [MeasureTheory.convolution_lsmul]
  simp only [smul_eq_mul]

/-- Whole-line total-variation bound for convolution against an arbitrary `L¹` kernel `ρ` and
an `L^∞` function `u`. -/
theorem totalVariationOn_convolution_le_of_integrable {ρ u : ℝ → ℝ}
    (hρ : Integrable ρ volume) (hu : MemLp u ⊤ volume) :
    TauCeti.totalVariationOn volume ⊤ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) ≤
      (∫⁻ t : ℝ, ‖ρ t‖ₑ ∂volume) * TauCeti.totalVariationOn volume ⊤ u := by
  let ρk (k : ℕ) : ℝ → ℝ := (Icc (-(k : ℝ)) k).indicator ρ
  have hρk_int : ∀ k : ℕ, Integrable (ρk k) volume := fun k ↦
    hρ.indicator measurableSet_Icc
  have hρk_supp : ∀ k : ℕ, HasCompactSupport (ρk k) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_indicator_subset
  have hu_loc : LocallyIntegrableOn u (⊤ : TopologicalSpace.Opens ℝ) volume :=
    (hu.locallyIntegrable le_top).locallyIntegrableOn _
  have hbound_k : ∀ k : ℕ,
      TauCeti.totalVariationOn volume ⊤ (ρk k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) ≤
        (∫⁻ t : ℝ, ‖ρ t‖ₑ ∂volume) * TauCeti.totalVariationOn volume ⊤ u := fun k ↦ by
    have htv := TauCeti.totalVariationOn_convolution_le (Ω := ⊤) (Ω' := ⊤)
      (hρk_int k) (hρk_supp k) hu_loc (fun _ _ _ _ ↦ trivial)
    refine htv.trans (mul_le_mul_of_nonneg_right (lintegral_mono fun t ↦ ?_) zero_le)
    dsimp [ρk]; by_cases ht : t ∈ Icc (-(k : ℝ)) k <;> simp [ht]
  have hloc_k : ∀ᶠ k : ℕ in atTop,
      LocallyIntegrableOn (ρk k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
        (⊤ : TopologicalSpace.Opens ℝ) volume :=
    Eventually.of_forall fun k ↦
      (locallyIntegrable_convolution_of_integrable_memLp (hρk_int k) hu).locallyIntegrableOn _
  have hloc_lim : LocallyIntegrableOn (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      (⊤ : TopologicalSpace.Opens ℝ) volume :=
    (locallyIntegrable_convolution_of_integrable_memLp hρ hu).locallyIntegrableOn _
  let C : ℝ := (eLpNorm u ⊤ volume).toReal
  have hu_bd : ∀ᵐ z : ℝ ∂volume, |u z| ≤ C := by
    have hlt : eLpNorm u ⊤ volume < ⊤ := hu.eLpNorm_lt_top
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume)] with z hz
    have hle : ‖u z‖ₑ ≤ eLpNorm u ⊤ volume := hz.trans eLpNormEssSup_le_eLpNorm_top
    rw [Real.eNorm_eq_ofReal_abs] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle
  have hdiff_unif : ∀ k : ℕ, ∀ x : ℝ,
      ‖(ρk k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x -
        (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x‖ ≤
        C * ∫ t : ℝ, ‖ρk k t - ρ t‖ := fun k x ↦ by
    have hqmp := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
    have hu_sub_meas : AEStronglyMeasurable (fun t ↦ u (x - t)) volume :=
      hu.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    have hu_sub_bd : ∀ᵐ t : ℝ ∂volume, |u (x - t)| ≤ C := hqmp.ae hu_bd
    have hint1 : Integrable (fun t ↦ ρk k t * u (x - t)) volume := by
      refine ((hρk_int k).norm.const_mul C).mono'
        ((hρk_int k).aestronglyMeasurable.mul hu_sub_meas) ?_
      filter_upwards [hu_sub_bd] with t ht
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hint2 : Integrable (fun t ↦ ρ t * u (x - t)) volume := by
      refine (hρ.norm.const_mul C).mono' (hρ.aestronglyMeasurable.mul hu_sub_meas) ?_
      filter_upwards [hu_sub_bd] with t ht
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_eq (mul_comm _ _)
    rw [MeasureTheory.convolution_lsmul, MeasureTheory.convolution_lsmul]
    simp only [smul_eq_mul]
    rw [← integral_sub hint1 hint2]
    have hsub : (fun t ↦ ρk k t * u (x - t) - ρ t * u (x - t)) =
        fun t ↦ (ρk k t - ρ t) * u (x - t) := by ext t; ring
    rw [hsub]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    have hint_sub : Integrable (fun t ↦ ‖(ρk k t - ρ t) * u (x - t)‖) volume :=
      (hint1.sub hint2).norm.congr (Eventually.of_forall fun t ↦ by
        dsimp [Pi.sub_apply]; rw [← sub_mul])
    refine integral_mono_ae hint_sub (((hρk_int k).sub hρ).norm.const_mul C) ?_
    filter_upwards [hu_sub_bd] with t ht
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hint_err : Tendsto (fun k : ℕ ↦ ∫ t : ℝ, ‖ρk k t - ρ t‖) atTop (𝓝 0) := by
    have hdom : Tendsto (fun k : ℕ ↦ ∫ t : ℝ, ‖ρk k t - ρ t‖) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun t ↦ 2 * ‖ρ t‖)
        (fun k ↦ ((hρk_int k).aestronglyMeasurable.sub hρ.aestronglyMeasurable).norm)
        (hρ.norm.const_mul 2) (fun k ↦ Eventually.of_forall fun t ↦ ?_)
        (Eventually.of_forall fun t ↦ ?_)
      · simp only [Real.norm_eq_abs, abs_abs]
        dsimp [ρk]; by_cases ht : t ∈ Icc (-(k : ℝ)) k
        · rw [Set.indicator_of_mem ht, sub_self, abs_zero]; positivity
        · rw [Set.indicator_of_notMem ht, zero_sub, abs_neg]; linarith [abs_nonneg (ρ t)]
      · obtain ⟨k₀, hk₀⟩ := exists_nat_gt |t|
        have hconst : ∀ᶠ k : ℕ in atTop, ‖ρk k t - ρ t‖ = 0 := by
          rw [Filter.eventually_atTop]
          refine ⟨k₀, fun k hk ↦ ?_⟩
          have hmem : t ∈ Icc (-(k : ℝ)) k :=
            abs_le.mp ((le_of_lt hk₀).trans (Nat.cast_le.mpr hk))
          dsimp [ρk]; rw [Set.indicator_of_mem hmem, sub_self]; simp
        exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hconst.mono fun _ h ↦ h.symm)
    simpa only [integral_zero] using hdom
  have hconv : ∀ K : Set ℝ, IsCompact K → K ⊆ (⊤ : TopologicalSpace.Opens ℝ) →
      Tendsto (fun k : ℕ ↦
        ∫⁻ x in K, ‖(ρk k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x -
          (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x‖ₑ ∂volume) atTop (𝓝 0) := by
    intro K hK _
    have hK_top : volume K < ⊤ := hK.measure_lt_top
    have hlim_rhs : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal (C * ∫ t : ℝ, ‖ρk k t - ρ t‖) * volume K) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, ENNReal.ofReal_zero] using
        ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (hint_err.const_mul C)) (Or.inr hK_top.ne)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ zero_le) (fun k ↦ ?_)
    calc ∫⁻ x in K, ‖(ρk k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x -
            (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x‖ₑ ∂volume
        ≤ ∫⁻ _ in K, ENNReal.ofReal (C * ∫ t : ℝ, ‖ρk k t - ρ t‖) ∂volume := by
          refine setLIntegral_mono' hK.measurableSet fun x _ ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (hdiff_unif k x)
      _ = ENNReal.ofReal (C * ∫ t : ℝ, ‖ρk k t - ρ t‖) * volume K := setLIntegral_const _ _
  have hliminf := TauCeti.totalVariationOn_le_liminf hloc_k hloc_lim hconv
  exact hliminf.trans (liminf_le_of_frequently_le (Eventually.of_forall hbound_k).frequently)

/-- Whole-line total-variation bound for `nonlocalConv ε η u`:
`TotVar(nonlocalConv ε η u) ≤ (∫ ‖η‖) · TotVar(u)`. -/
theorem totalVariationOn_nonlocalConv_le {ε : ℝ} (hε : 0 < ε) {η u : ℝ → ℝ}
    (hη : Integrable η volume) (hu : MemLp u ⊤ volume) :
    TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u) ≤
      (∫⁻ t : ℝ, ‖η t‖ₑ ∂volume) * TauCeti.totalVariationOn volume ⊤ u := by
  have heq :
      nonlocalConv ε η u = nonlocalKernel ε η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
    ext x; exact nonlocalConv_eq_convolution ε η u x
  have hk_rep : nonlocalKernel ε η = fun x ↦ (1 / ε) * η (ε⁻¹ * x) := by
    ext x; simp [nonlocalKernel_apply, div_eq_inv_mul]
  have hk_int : Integrable (nonlocalKernel ε η) volume := by
    rw [hk_rep]
    exact (hη.comp_mul_left' (inv_ne_zero hε.ne')).const_mul (1 / ε)
  have hnorm_eq : (∫⁻ x : ℝ, ‖nonlocalKernel ε η x‖ₑ ∂volume) = ∫⁻ t : ℝ, ‖η t‖ₑ ∂volume := by
    have heq1 : ∫⁻ x : ℝ, ‖nonlocalKernel ε η x‖ₑ ∂volume =
        ENNReal.ofReal (∫ x : ℝ, ‖nonlocalKernel ε η x‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hk_int.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    have heq2 : ∫⁻ t : ℝ, ‖η t‖ₑ ∂volume = ENNReal.ofReal (∫ t : ℝ, ‖η t‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hη.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    rw [heq1, heq2]
    congr 1
    rw [hk_rep]
    have hnorm : (fun x : ℝ ↦ ‖(1 / ε) * η (ε⁻¹ * x)‖) = fun x ↦ (1 / ε) * ‖η (ε⁻¹ * x)‖ := by
      ext x; rw [norm_mul, Real.norm_of_nonneg (one_div_nonneg.mpr hε.le)]
    rw [hnorm, integral_const_mul,
      MeasureTheory.Measure.integral_comp_mul_left (fun t ↦ ‖η t‖) ε⁻¹,
      inv_inv, abs_of_pos hε, smul_eq_mul, one_div, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  rw [heq, ← hnorm_eq]
  exact totalVariationOn_convolution_le_of_integrable hk_int hu

/-- Specialization of `totalVariationOn_nonlocalConv_le` to admissible kernels `\eta`:
`TotVar(nonlocalConv ε η u) ≤ TotVar(u)`. -/
theorem totalVariationOn_nonlocalConv_le_of_admissible {ε : ℝ} (hε : 0 < ε) {η u : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) (hu : MemLp u ⊤ volume) :
    TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u) ≤
      TauCeti.totalVariationOn volume ⊤ u := by
  have h1 : (∫⁻ t : ℝ, ‖η t‖ₑ ∂volume) = 1 := by
    have heq : (fun t ↦ ‖η t‖ₑ) = fun t ↦ ENNReal.ofReal (η t) := by
      ext t; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hη.nonneg t)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hη.integrable (Eventually.of_forall hη.nonneg),
      hη.integral_eq_one, ENNReal.ofReal_one]
  simpa [h1] using totalVariationOn_nonlocalConv_le hε hη.integrable hu

end NonlocalConvTV

end Papers.arxiv_2311_14528
