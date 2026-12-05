module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Tammaro, Hunter Angle, Edmund
   Mbadu, "Considering a superposition of classical reference frames", arXiv:2312.13540 (v1),
   https://arxiv.org/abs/2312.13540v1, DOI: https://doi.org/10.1063/5.0144924. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13540.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Parametric Differentiation Under `ComplexMeasure` Scalar Integrals

This module establishes dominated parametric Fréchet and scalar differentiation under complex
scalar vector-measure integrals `∫ᵛ a, F x a ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ]` for
`Ψ : ComplexMeasure α`, supporting Section IV of Elliott Tammaro,
Hunter Angle, and Edmund Mbadu, *"Considering a Superposition of Classical Reference Frames"*,
`arXiv:2312.13540v1` (*Journal of Mathematical Physics* 64(12), 2023), under standard Lean axioms.

## Main results

- `Papers.arxiv_2312_13540.integral_mul_complex_eq_jordan`: four-measure Jordan decomposition
  expanding `∫ᵛ a, f a ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ]` into positive and negative parts of
  `VectorMeasure.scalarMeasureRealPart Ψ` and `VectorMeasure.scalarMeasureImagPart Ψ`.
- `Papers.arxiv_2312_13540.hasFDerivAt_scalarIntegral_of_dominated_of_fderiv_le`: dominated
  parametric Fréchet differentiation under `ComplexMeasure` scalar integrals.
- `Papers.arxiv_2312_13540.hasDerivAt_scalarIntegral_of_dominated_of_deriv_le`: dominated
  parametric scalar differentiation in $t \in \mathbb{R}$ under `ComplexMeasure` scalar integrals.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_13540

open Filter Function MeasureTheory Metric Set Topology
open scoped MeasureTheory.VectorMeasure

section JordanDifferentiation

private lemma jordan_re_pos_le {α : Type*} [MeasurableSpace α] (Ψ : ComplexMeasure α) :
    (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.posPart ≤ Ψ.variation := by
  have hv : (VectorMeasure.scalarMeasureRealPart Ψ).variation =
      (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.posPart +
        (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.negPart :=
    (SignedMeasure.totalVariation_eq_variation _).symm
  have h : (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.posPart ≤
      (VectorMeasure.scalarMeasureRealPart Ψ).variation := by
    rw [hv]
    exact Measure.le_iff.mpr fun s _ ↦ by rw [add_apply]; exact le_self_add
  exact h.trans (VectorMeasure.variation_scalarMeasureRealPart_le Ψ)

private lemma jordan_re_neg_le {α : Type*} [MeasurableSpace α] (Ψ : ComplexMeasure α) :
    (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.negPart ≤ Ψ.variation := by
  have hv : (VectorMeasure.scalarMeasureRealPart Ψ).variation =
      (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.posPart +
        (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.negPart :=
    (SignedMeasure.totalVariation_eq_variation _).symm
  have h : (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.negPart ≤
      (VectorMeasure.scalarMeasureRealPart Ψ).variation := by
    rw [hv]
    exact Measure.le_iff.mpr fun s _ ↦ by rw [add_apply]; exact le_add_self
  exact h.trans (VectorMeasure.variation_scalarMeasureRealPart_le Ψ)

private lemma jordan_im_pos_le {α : Type*} [MeasurableSpace α] (Ψ : ComplexMeasure α) :
    (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.posPart ≤ Ψ.variation := by
  have hv : (VectorMeasure.scalarMeasureImagPart Ψ).variation =
      (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.posPart +
        (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.negPart :=
    (SignedMeasure.totalVariation_eq_variation _).symm
  have h : (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.posPart ≤
      (VectorMeasure.scalarMeasureImagPart Ψ).variation := by
    rw [hv]
    exact Measure.le_iff.mpr fun s _ ↦ by rw [add_apply]; exact le_self_add
  exact h.trans (VectorMeasure.variation_scalarMeasureImagPart_le Ψ)

private lemma jordan_im_neg_le {α : Type*} [MeasurableSpace α] (Ψ : ComplexMeasure α) :
    (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.negPart ≤ Ψ.variation := by
  have hv : (VectorMeasure.scalarMeasureImagPart Ψ).variation =
      (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.posPart +
        (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.negPart :=
    (SignedMeasure.totalVariation_eq_variation _).symm
  have h : (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.negPart ≤
      (VectorMeasure.scalarMeasureImagPart Ψ).variation := by
    rw [hv]
    exact Measure.le_iff.mpr fun s _ ↦ by rw [add_apply]; exact le_add_self
  exact h.trans (VectorMeasure.variation_scalarMeasureImagPart_le Ψ)

/-- **Four-measure Jordan decomposition** of a complex scalar integral against a
`ComplexMeasure`. -/
theorem integral_mul_complex_eq_jordan {α : Type*} [MeasurableSpace α]
    (Ψ : ComplexMeasure α) {f : α → ℂ} (hf : Ψ.Integrable f) :
    ∫ᵛ a, f a ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] =
      (∫ a, f a ∂(VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.posPart -
        ∫ a, f a ∂(VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.negPart) +
      Complex.I *
        (∫ a, f a ∂(VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.posPart -
          ∫ a, f a ∂(VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.negPart) := by
  set μ₁ := (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.posPart
  set μ₂ := (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.negPart
  set μ₃ := (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.posPart
  set μ₄ := (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.negPart
  have hre : Ψ.Integrable (fun a ↦ (f a).re) := Complex.reCLM.integrable_comp hf
  have him : Ψ.Integrable (fun a ↦ (f a).im) := Complex.imCLM.integrable_comp hf
  have hf_split :
      f = (fun a ↦ ((f a).re : ℂ)) + (fun a ↦ Complex.I * ((f a).im : ℂ)) := by
    funext a
    apply Complex.ext <;> simp
  have hint_real : ∀ r : α → ℝ, Ψ.Integrable r →
      ∫ᵛ a, (r a : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] =
        ((∫ a, r a ∂μ₁ - ∫ a, r a ∂μ₂ : ℝ) : ℂ) +
          Complex.I * ((∫ a, r a ∂μ₃ - ∫ a, r a ∂μ₄ : ℝ) : ℂ) := fun r hr ↦ by
    apply Complex.ext
    · have h := (VectorMeasure.re_integral_ofReal hr).trans
        (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _
          hr.scalarMeasureRealPart)
      simpa [RCLike.re_eq_complex_re] using h
    · have h := (VectorMeasure.im_integral_ofReal hr).trans
        (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _
          hr.scalarMeasureImagPart)
      simpa [RCLike.im_eq_complex_im] using h
  have hL : ∫ᵛ a, f a ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] =
      ∫ᵛ a, ((f a).re : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] +
        Complex.I * ∫ᵛ a, ((f a).im : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
    have hre_c : Ψ.Integrable (fun a ↦ ((f a).re : ℂ)) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hre
    have him_r : Ψ.Integrable (fun a ↦ ((f a).im : ℂ)) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp him
    have him_c : Ψ.Integrable (fun a ↦ Complex.I * ((f a).im : ℂ)) :=
      him_r.const_mul Complex.I
    conv_lhs => rw [hf_split]
    rw [VectorMeasure.integral_add (B := ContinuousLinearMap.mul ℝ ℂ) hre_c him_c,
      VectorMeasure.integral_const_mul]
  have hre_eq : ∀ (μ : Measure α), μ ≤ Ψ.variation →
      (∫ a, f a ∂μ).re = ∫ a, (f a).re ∂μ := fun μ hμ ↦ by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm (hf.mono_measure hμ)).symm
  have him_eq : ∀ (μ : Measure α), μ ≤ Ψ.variation →
      (∫ a, f a ∂μ).im = ∫ a, (f a).im ∂μ := fun μ hμ ↦ by
    simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm (hf.mono_measure hμ)).symm
  have hre_1 : (∫ a, f a ∂μ₁).re = ∫ a, (f a).re ∂μ₁ := hre_eq μ₁ (jordan_re_pos_le Ψ)
  have hre_2 : (∫ a, f a ∂μ₂).re = ∫ a, (f a).re ∂μ₂ := hre_eq μ₂ (jordan_re_neg_le Ψ)
  have hre_3 : (∫ a, f a ∂μ₃).re = ∫ a, (f a).re ∂μ₃ := hre_eq μ₃ (jordan_im_pos_le Ψ)
  have hre_4 : (∫ a, f a ∂μ₄).re = ∫ a, (f a).re ∂μ₄ := hre_eq μ₄ (jordan_im_neg_le Ψ)
  have him_1 : (∫ a, f a ∂μ₁).im = ∫ a, (f a).im ∂μ₁ := him_eq μ₁ (jordan_re_pos_le Ψ)
  have him_2 : (∫ a, f a ∂μ₂).im = ∫ a, (f a).im ∂μ₂ := him_eq μ₂ (jordan_re_neg_le Ψ)
  have him_3 : (∫ a, f a ∂μ₃).im = ∫ a, (f a).im ∂μ₃ := him_eq μ₃ (jordan_im_pos_le Ψ)
  have him_4 : (∫ a, f a ∂μ₄).im = ∫ a, (f a).im ∂μ₄ := him_eq μ₄ (jordan_im_neg_le Ψ)
  rw [hL, hint_real _ hre, hint_real _ him]
  apply Complex.ext
  · simp only [Complex.ofReal_sub, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.sub_im, Complex.ofReal_im,
      sub_self, mul_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add, zero_sub,
      neg_sub]
    rw [hre_1, hre_2, him_3, him_4]
  · simp only [Complex.ofReal_sub, Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_self,
      Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, Complex.sub_re, Complex.ofReal_re,
      one_mul, zero_add, zero_mul, Complex.add_re, Complex.mul_re, add_zero]
    rw [him_1, him_2, hre_3, hre_4]
    ring

private lemma integrable_near_of_lip {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] {μ : Measure α}
    {F : H → α → ℂ} {bound : α → ℝ} {x₀ : H} {ε : ℝ} (ε_pos : 0 < ε)
    (hF_meas : ∀ x ∈ ball x₀ ε, AEStronglyMeasurable (F x) μ)
    (hF_int : Integrable (F x₀) μ) (bound_integrable : Integrable bound μ)
    (h_lip : ∀ᵐ a ∂μ, LipschitzOnWith (Real.nnabs (bound a)) (F · a) (ball x₀ ε)) :
    ∀ᶠ x in 𝓝 x₀, Integrable (F x) μ := by
  refine Filter.eventually_of_mem (ball_mem_nhds x₀ ε_pos) fun x hx ↦ ?_
  have h_sub_bd : ∀ᵐ a ∂μ, ‖F x₀ a - F x a‖ ≤ ε * |bound a| := by
    filter_upwards [h_lip] with a ha_lip
    rw [norm_sub_rev]
    calc
      ‖F x a - F x₀ a‖ ≤ ↑(Real.nnabs (bound a)) * ‖x - x₀‖ :=
        ha_lip.norm_sub_le hx (mem_ball_self ε_pos)
      _ = |bound a| * ‖x - x₀‖ := by simp
      _ ≤ |bound a| * ε := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (mem_ball.mp hx).le (abs_nonneg _)
      _ = ε * |bound a| := mul_comm _ _
  exact integrable_of_norm_sub_le (hF_meas x hx) hF_int
    (bound_integrable.norm.const_mul ε) h_sub_bd

private lemma integrable_near_of_dominated {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure α}
    {F : H → α → ℂ} {F' : H → α → H →L[ℝ] ℂ} {bound : α → ℝ} {s : Set H} {x₀ : H}
    (hs : s ∈ 𝓝 x₀) (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ)
    (hF_int : Integrable (F x₀) μ) (h_bound : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖F' x a‖ ≤ bound a)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, ∀ x ∈ s, HasFDerivAt (fun x ↦ F x a) (F' x a) x) :
    ∀ᶠ x in 𝓝 x₀, Integrable (F x) μ := by
  obtain ⟨ε, ε_pos, hε⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs hF_meas)
  have h_lip : ∀ᵐ a ∂μ, LipschitzOnWith (Real.nnabs (bound a)) (F · a) (ball x₀ ε) := by
    filter_upwards [h_diff, h_bound] with a ha_diff ha_bd
    refine (convex_ball _ _).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun y hy ↦ (ha_diff y (hε hy).1).hasFDerivWithinAt) fun y hy ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs]
    exact (ha_bd y (hε hy).1).trans (le_abs_self _)
  exact integrable_near_of_lip ε_pos (fun x hx ↦ (hε hx).2) hF_int bound_integrable h_lip

private lemma integrable_near_of_dominated_deriv {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℝ → α → ℂ} {F' : ℝ → α → ℂ} {bound : α → ℝ}
    {s : Set ℝ} {t₀ : ℝ}
    (hs : s ∈ 𝓝 t₀) (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ)
    (hF_int : Integrable (F t₀) μ) (h_bound : ∀ᵐ a ∂μ, ∀ t ∈ s, ‖F' t a‖ ≤ bound a)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, ∀ t ∈ s, HasDerivAt (fun t ↦ F t a) (F' t a) t) :
    ∀ᶠ t in 𝓝 t₀, Integrable (F t) μ := by
  obtain ⟨ε, ε_pos, hε⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs hF_meas)
  have h_lip : ∀ᵐ a ∂μ, LipschitzOnWith (Real.nnabs (bound a)) (F · a) (ball t₀ ε) := by
    filter_upwards [h_diff, h_bound] with a ha_diff ha_bd
    refine (convex_ball _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (ha_diff t (hε ht).1).hasDerivWithinAt) fun t ht ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs]
    exact (ha_bd t (hε ht).1).trans (le_abs_self _)
  exact integrable_near_of_lip ε_pos (fun t ht ↦ (hε ht).2) hF_int bound_integrable h_lip

/-- **Parametric Fréchet differentiation** under a `ComplexMeasure` scalar integral. -/
theorem hasFDerivAt_scalarIntegral_of_dominated_of_fderiv_le
    {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Ψ : ComplexMeasure α) {F : H → α → ℂ} {F' : H → α → H →L[ℝ] ℂ}
    {bound : α → ℝ} {s : Set H} {x₀ : H}
    (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) Ψ.variation)
    (hF_int : Integrable (F x₀) Ψ.variation)
    (hF'_meas : AEStronglyMeasurable (F' x₀) Ψ.variation)
    (h_bound : ∀ᵐ a ∂Ψ.variation, ∀ x ∈ s, ‖F' x a‖ ≤ bound a)
    (bound_integrable : Integrable bound Ψ.variation)
    (h_diff : ∀ᵐ a ∂Ψ.variation, ∀ x ∈ s, HasFDerivAt (fun x ↦ F x a) (F' x a) x) :
    Ψ.Integrable (F' x₀) ∧
      ∃ D : H →L[ℝ] ℂ,
        HasFDerivAt (fun x ↦ ∫ᵛ a, F x a ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ]) D x₀ ∧
          ∀ v : H, D v = ∫ᵛ a, F' x₀ a v ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  have hF'_int : Integrable (F' x₀) Ψ.variation := by
    refine bound_integrable.mono' hF'_meas ?_
    filter_upwards [h_bound] with a ha
    exact ha x₀ (mem_of_mem_nhds hs)
  have hF_int_nhds :=
    integrable_near_of_dominated hs hF_meas hF_int h_bound bound_integrable h_diff
  set μ₁ := (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.posPart
  set μ₂ := (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.negPart
  set μ₃ := (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.posPart
  set μ₄ := (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.negPart
  have hpart : ∀ (μ : Measure α) (hμ : μ ≤ Ψ.variation),
      HasFDerivAt (fun x ↦ ∫ a, F x a ∂μ) (∫ a, F' x₀ a ∂μ) x₀ := fun μ hμ ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs
      (hF_meas.mono fun _ h ↦ h.mono_measure hμ) (hF_int.mono_measure hμ)
      (hF'_meas.mono_measure hμ) (ae_mono hμ h_bound) (bound_integrable.mono_measure hμ)
      (ae_mono hμ h_diff)
  have hcomb : HasFDerivAt
      (fun x ↦ (∫ a, F x a ∂μ₁ - ∫ a, F x a ∂μ₂) +
        Complex.I * (∫ a, F x a ∂μ₃ - ∫ a, F x a ∂μ₄))
      ((∫ a, F' x₀ a ∂μ₁ - ∫ a, F' x₀ a ∂μ₂) +
        Complex.I • (∫ a, F' x₀ a ∂μ₃ - ∫ a, F' x₀ a ∂μ₄)) x₀ :=
    ((hpart μ₁ (jordan_re_pos_le Ψ)).sub (hpart μ₂ (jordan_re_neg_le Ψ))).add
      (((hpart μ₃ (jordan_im_pos_le Ψ)).sub (hpart μ₄ (jordan_im_neg_le Ψ))).const_mul Complex.I)
  have hev_eq :
      (fun x ↦ ∫ᵛ a, F x a ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ]) =ᶠ[𝓝 x₀]
        fun x ↦ (∫ a, F x a ∂μ₁ - ∫ a, F x a ∂μ₂) +
          Complex.I * (∫ a, F x a ∂μ₃ - ∫ a, F x a ∂μ₄) := by
    filter_upwards [hF_int_nhds] with x hx
    exact integral_mul_complex_eq_jordan Ψ hx
  refine ⟨hF'_int, _, hcomb.congr_of_eventuallyEq hev_eq, fun v ↦ ?_⟩
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply (hF'_int.mono_measure (jordan_re_pos_le Ψ)) v,
    ContinuousLinearMap.integral_apply (hF'_int.mono_measure (jordan_re_neg_le Ψ)) v,
    ContinuousLinearMap.integral_apply (hF'_int.mono_measure (jordan_im_pos_le Ψ)) v,
    ContinuousLinearMap.integral_apply (hF'_int.mono_measure (jordan_im_neg_le Ψ)) v]
  exact (integral_mul_complex_eq_jordan Ψ
    ((ContinuousLinearMap.apply ℝ ℂ v).integrable_comp hF'_int)).symm

/-- **Parametric scalar differentiation** in $t \in \mathbb{R}$ under a `ComplexMeasure` scalar
integral. -/
theorem hasDerivAt_scalarIntegral_of_dominated_of_deriv_le
    {α : Type*} [MeasurableSpace α] (Ψ : ComplexMeasure α)
    {F : ℝ → α → ℂ} {F' : ℝ → α → ℂ} {bound : α → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) Ψ.variation)
    (hF_int : Integrable (F t₀) Ψ.variation)
    (hF'_meas : AEStronglyMeasurable (F' t₀) Ψ.variation)
    (h_bound : ∀ᵐ a ∂Ψ.variation, ∀ t ∈ s, ‖F' t a‖ ≤ bound a)
    (bound_integrable : Integrable bound Ψ.variation)
    (h_diff : ∀ᵐ a ∂Ψ.variation, ∀ t ∈ s, HasDerivAt (fun t ↦ F t a) (F' t a) t) :
    Ψ.Integrable (F' t₀) ∧
      HasDerivAt (fun t ↦ ∫ᵛ a, F t a ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ])
        (∫ᵛ a, F' t₀ a ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ]) t₀ := by
  have hF'_int : Integrable (F' t₀) Ψ.variation := by
    refine bound_integrable.mono' hF'_meas ?_
    filter_upwards [h_bound] with a ha
    exact ha t₀ (mem_of_mem_nhds hs)
  have hF_int_nhds :=
    integrable_near_of_dominated_deriv hs hF_meas hF_int h_bound bound_integrable h_diff
  set μ₁ := (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.posPart
  set μ₂ := (VectorMeasure.scalarMeasureRealPart Ψ).toJordanDecomposition.negPart
  set μ₃ := (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.posPart
  set μ₄ := (VectorMeasure.scalarMeasureImagPart Ψ).toJordanDecomposition.negPart
  have hpart : ∀ (μ : Measure α) (hμ : μ ≤ Ψ.variation),
      HasDerivAt (fun t ↦ ∫ a, F t a ∂μ) (∫ a, F' t₀ a ∂μ) t₀ := fun μ hμ ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (hF_meas.mono fun _ h ↦ h.mono_measure hμ) (hF_int.mono_measure hμ)
      (hF'_meas.mono_measure hμ) (ae_mono hμ h_bound) (bound_integrable.mono_measure hμ)
      (ae_mono hμ h_diff)).2
  have hcomb : HasDerivAt
      (fun t ↦ (∫ a, F t a ∂μ₁ - ∫ a, F t a ∂μ₂) +
        Complex.I * (∫ a, F t a ∂μ₃ - ∫ a, F t a ∂μ₄))
      ((∫ a, F' t₀ a ∂μ₁ - ∫ a, F' t₀ a ∂μ₂) +
        Complex.I * (∫ a, F' t₀ a ∂μ₃ - ∫ a, F' t₀ a ∂μ₄)) t₀ :=
    ((hpart μ₁ (jordan_re_pos_le Ψ)).sub (hpart μ₂ (jordan_re_neg_le Ψ))).add
      (((hpart μ₃ (jordan_im_pos_le Ψ)).sub (hpart μ₄ (jordan_im_neg_le Ψ))).const_mul Complex.I)
  have hev_eq :
      (fun t ↦ ∫ᵛ a, F t a ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ]) =ᶠ[𝓝 t₀]
        fun t ↦ (∫ a, F t a ∂μ₁ - ∫ a, F t a ∂μ₂) +
          Complex.I * (∫ a, F t a ∂μ₃ - ∫ a, F t a ∂μ₄) := by
    filter_upwards [hF_int_nhds] with t ht
    exact integral_mul_complex_eq_jordan Ψ ht
  refine ⟨hF'_int, ?_⟩
  rw [integral_mul_complex_eq_jordan Ψ hF'_int]
  exact hcomb.congr_of_eventuallyEq hev_eq

end JordanDifferentiation

end Papers.arxiv_2312_13540
