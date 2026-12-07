module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Pagnini and Claudio Runfola,
   "Mellin definition of the fractional Laplacian", arXiv:2305.04251v2 (main.tex, 2023-05-07),
   https://arxiv.org/abs/2305.04251v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Papers.arxiv_2305_04251.RadialSchwartz
public import Papers.arxiv_2305_04251.MellinKernelConvolution

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Schwartz Regularity and Power-Law Decay of Left-Sided Caputo Derivatives

This module establishes the boundary regularity (`C^{0, \beta}` near `0^+`) and far-field
power-law decay (`O(r^{-(1 - \beta)})` as `r \to \infty`) needed to apply the Mellin kernel
operator `\mathcal{K}_\alpha` (`Papers.«arxiv-2305.04251».mellinKernelOp`) to left-sided
Caputo fractional derivatives of radial Schwartz functions in Gianni Pagnini and Claudio Runfola,
*Mellin definition of the fractional Laplacian* (`arXiv:2305.04251`,
`main.tex`, Section 3.2):

- `Papers.«arxiv-2305.04251».hasMellinKernelDecay_riemannLiouvilleIntegral_schwartz`:
  for `\eta \in \mathcal{S}(\mathbb{R}, \mathbb{C})` and `0 < \beta < 1`,
  `riemannLiouvilleIntegral \beta 0 \eta` satisfies `HasMellinKernelDecay · \beta (1 - \beta)`.
- `Papers.«arxiv-2305.04251».hasMellinKernelDecay_caputoDerivOrder_one_schwartz`:
  for `f \in \mathcal{S}(\mathbb{R}, \mathbb{C})` (`n = 1`) and `0 < \alpha < 1`,
  `caputoDerivOrder 1 \alpha 0 \phi` satisfies `HasMellinKernelDecay · (1 - \alpha) \alpha`.
- `Papers.«arxiv-2305.04251».hasMellinKernelDecay_caputoDerivOrder_two_schwartz`:
  for `f \in \mathcal{S}(\mathbb{R}, \mathbb{C})` (`n = 1`) and `1 < \alpha < 2`,
  `caputoDerivOrder 2 \alpha 0 \phi` satisfies `HasMellinKernelDecay · (2 - \alpha) (\alpha - 1)`.
- `Papers.«arxiv-2305.04251».integrableOn_folded_Ioi_of_inv_decay` and
  `Papers.«arxiv-2305.04251».hilbertTransformPV_eq_folded_integral_of_inv_decay`:
  folded Lebesgue integral representation of `Complex.hilbertTransformPV u` for `C^1` data `u`
  with inverse-linear decay `|y| ‖u y‖ \le C`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2305_04251

section CaputoDecay

private lemma schwartz_deriv_bound (η : 𝓢(ℝ, ℂ)) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ y : ℝ, ‖deriv (η : ℝ → ℂ) y‖ ≤ M₁ := by
  obtain ⟨C, hCpos, hC⟩ := η.decay 0 1
  refine ⟨C, hCpos.le, fun y ↦ ?_⟩
  have hy := hC y
  rw [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at hy
  exact hy

private lemma schwartz_rpow_decay_bound (η : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ y : ℝ, |y| ^ k * ‖(η : ℝ → ℂ) y‖ ≤ S := by
  obtain ⟨C, hCpos, hC⟩ := η.decay k 0
  refine ⟨C, hCpos.le, fun y ↦ ?_⟩
  have hy := hC y
  rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero] at hy
  exact hy

private lemma riemannLiouvilleIntegral_eq_mul_integral_Ioo {β r : ℝ} (hr0 : 0 < r)
    (h : ℝ → ℂ) :
    riemannLiouvilleIntegral β 0 h r =
      ((r ^ β / Real.Gamma β : ℝ) : ℂ) *
        ∫ u in Ioo (0 : ℝ) 1, ((1 - u) ^ (β - 1) : ℝ) • h (r * u) := by
  rw [riemannLiouvilleIntegral_def]
  let φ : ℝ → ℝ := fun u ↦ r * u
  have hφ_inj : InjOn φ (Ioo 0 1) := fun _ _ _ _ h1 ↦ mul_left_cancel₀ hr0.ne' h1
  have hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ r (Ioo 0 1) u := fun u _ ↦ by
    have hd : HasDerivAt φ r u := by simpa [φ] using (hasDerivAt_id u).const_mul r
    exact hd.hasDerivWithinAt
  have hφ_img : φ '' Ioo 0 1 = Ioo 0 r := by
    ext t; simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨mul_pos hr0 hu0, mul_lt_of_lt_one_right hr0 hu1⟩
    · intro ⟨ht0, htr⟩
      exact ⟨r⁻¹ * t, ⟨mul_pos (inv_pos.mpr hr0) ht0,
        (inv_mul_lt_iff₀ hr0).mpr (by simpa using htr)⟩, mul_inv_cancel_left₀ hr0.ne' t⟩
  rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hφ_deriv hφ_inj, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u (hu : u ∈ Ioo (0 : ℝ) 1) ↦ ?_
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hsub : r - r * u = r * (1 - u) := by ring
  dsimp only [φ]
  rw [abs_of_pos hr0, hsub, Real.mul_rpow hr0.le h1u.le, Complex.real_smul, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_div]
  have hrpow_eq : (r : ℂ) * ((r ^ (β - 1) : ℝ) : ℂ) = ((r ^ β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have h1 : r * r ^ (β - 1) = r ^ (1 : ℝ) * r ^ (β - 1) := by rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hr0]
    congr 1; ring
  calc (r : ℂ) * ((((r ^ (β - 1) : ℝ) : ℂ) * (((1 - u) ^ (β - 1) : ℝ) : ℂ) /
          (Real.Gamma β : ℂ)) * h (r * u))
      = (((r : ℂ) * ((r ^ (β - 1) : ℝ) : ℂ)) / (Real.Gamma β : ℂ)) *
          ((((1 - u) ^ (β - 1) : ℝ) : ℂ) * h (r * u)) := by ring
    _ = (((r ^ β : ℝ) : ℂ) / (Real.Gamma β : ℂ)) *
          ((((1 - u) ^ (β - 1) : ℝ) : ℂ) * h (r * u)) := by rw [hrpow_eq]

private lemma integrableOn_one_sub_rpow_Ioo {β : ℝ} (hβ0 : 0 < β) :
    IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (β - 1)) (Ioo 0 1) := by
  have hr : IntegrableOn (fun v : ℝ ↦ v ^ (β - 1)) (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hmp := (Measure.measurePreserving_sub_left volume (1 : ℝ)).integrableOn_comp_preimage
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding (s := Ioo 0 1) (f := fun v : ℝ ↦ v ^ (β - 1))
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext x; simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hpre] at hmp
  exact hmp.mpr hr

private lemma integral_one_sub_rpow_Ioo {β : ℝ} (hβ0 : 0 < β) :
    (∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (β - 1)) = β⁻¹ := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub := intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ (β - 1)) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  rw [sub_zero, sub_self] at hsub
  rw [hsub, integral_rpow (Or.inl (by linarith : -1 < β - 1)), sub_add_cancel,
    Real.zero_rpow hβ0.ne', Real.one_rpow, sub_zero, one_div]

private lemma hasDerivAt_and_continuous_integral_Ioo_schwartz (η : 𝓢(ℝ, ℂ)) {β : ℝ}
    (hβ0 : 0 < β) :
    let I : ℝ → ℂ := fun r ↦ ∫ u in Ioo (0 : ℝ) 1, ((1 - u) ^ (β - 1) : ℝ) • (η : ℝ → ℂ) (r * u)
    let I' : ℝ → ℂ :=
      fun r ↦ ∫ u in Ioo (0 : ℝ) 1, ((1 - u) ^ (β - 1) * u : ℝ) • deriv (η : ℝ → ℂ) (r * u)
    (∀ r : ℝ, HasDerivAt I (I' r) r) ∧ Continuous I' := by
  intro I I'
  obtain ⟨M₀, _, hM₀_all⟩ := schwartz_rpow_decay_bound η 0
  have hM₀ : ∀ y : ℝ, ‖(η : ℝ → ℂ) y‖ ≤ M₀ := fun y ↦ by
    have hy := hM₀_all y; rwa [pow_zero, one_mul] at hy
  obtain ⟨M₁, _, hM₁⟩ := schwartz_deriv_bound η
  have hkern_int : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (β - 1)) (Ioo 0 1) :=
    integrableOn_one_sub_rpow_Ioo hβ0
  let F : ℝ → ℝ → ℂ := fun r u ↦ ((1 - u) ^ (β - 1) : ℝ) • (η : ℝ → ℂ) (r * u)
  let F' : ℝ → ℝ → ℂ := fun r u ↦ ((1 - u) ^ (β - 1) * u : ℝ) • deriv (η : ℝ → ℂ) (r * u)
  have hF_meas : ∀ r : ℝ, AEStronglyMeasurable (F r) (volume.restrict (Ioo 0 1)) := fun r ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine (((continuous_const.sub continuous_id).continuousOn.rpow_const
      fun u (hu : u ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (show 1 - u ≠ 0 by linarith [hu.2]))).smul ?_
    exact η.continuous.comp (continuous_const.mul continuous_id) |>.continuousOn
  have hF'_meas : ∀ r : ℝ, AEStronglyMeasurable (F' r) (volume.restrict (Ioo 0 1)) := fun r ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ((((continuous_const.sub continuous_id).continuousOn.rpow_const
      fun u (hu : u ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (show 1 - u ≠ 0 by linarith [hu.2]))).mul
      continuousOn_id).smul ?_
    exact (SchwartzMap.derivCLM ℂ ℂ η).continuous.comp
      (continuous_const.mul continuous_id) |>.continuousOn
  have hF_int : ∀ r : ℝ, Integrable (F r) (volume.restrict (Ioo 0 1)) := fun r ↦ by
    refine (hkern_int.const_mul M₀).mono' (hF_meas r) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hu.2]) (β - 1)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM₀ _) (Real.rpow_nonneg (by linarith [hu.2]) (β - 1))
  have h_bound_all : ∀ r : ℝ, ∀ᵐ u ∂volume.restrict (Ioo 0 1),
      ‖F' r u‖ ≤ M₁ * (1 - u) ^ (β - 1) := by
    intro r
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h1u0 : 0 ≤ 1 - u := by linarith [hu.2]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1u0 _) hu.1.le)]
    calc (1 - u) ^ (β - 1) * u * ‖deriv (η : ℝ → ℂ) (r * u)‖
        ≤ (1 - u) ^ (β - 1) * 1 * M₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu.2.le (Real.rpow_nonneg h1u0 _))
            (hM₁ _) (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg h1u0 _) zero_le_one)
      _ = M₁ * (1 - u) ^ (β - 1) := by ring
  refine ⟨fun r ↦ ?_, ?_⟩
  · have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (x₀ := r) (s := Metric.ball r 1) (μ := volume.restrict (Ioo 0 1))
      (bound := fun u : ℝ ↦ M₁ * (1 - u) ^ (β - 1))
      (Metric.ball_mem_nhds r zero_lt_one)
      (Eventually.of_forall hF_meas)
      (hF_int r)
      (hF'_meas r)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu x _
        have h1u0 : 0 ≤ 1 - u := by linarith [hu.2]
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1u0 _) hu.1.le)]
        calc (1 - u) ^ (β - 1) * u * ‖deriv (η : ℝ → ℂ) (x * u)‖
            ≤ (1 - u) ^ (β - 1) * 1 * M₁ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu.2.le (Real.rpow_nonneg h1u0 _))
                (hM₁ _) (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg h1u0 _) zero_le_one)
          _ = M₁ * (1 - u) ^ (β - 1) := by ring)
      (hkern_int.const_mul M₁)
      (Eventually.of_forall fun u x _ ↦ by
        have hd_arg : HasDerivAt (fun t : ℝ ↦ t * u) u x := by
          simpa using (hasDerivAt_id x).mul_const u
        have hd_comp : HasDerivAt (fun t : ℝ ↦ (η : ℝ → ℂ) (t * u))
            (u • deriv (η : ℝ → ℂ) (x * u)) x :=
          η.differentiableAt.hasDerivAt.scomp x hd_arg
        convert hd_comp.const_smul ((1 - u) ^ (β - 1)) using 1
        dsimp only [F']
        rw [smul_smul])
    exact hder.2
  · rw [continuous_iff_continuousAt]
    intro r₀
    refine continuousAt_of_dominated (μ := volume.restrict (Ioo 0 1))
      (bound := fun u : ℝ ↦ M₁ * (1 - u) ^ (β - 1))
      (Eventually.of_forall hF'_meas)
      (Eventually.of_forall h_bound_all)
      (hkern_int.const_mul M₁)
      (Eventually.of_forall fun u ↦ ?_)
    have hcont_u : Continuous fun r : ℝ ↦ F' r u := by
      have heq : (fun r : ℝ ↦ F' r u) = fun r : ℝ ↦
          ((1 - u) ^ (β - 1) * u : ℝ) • ((SchwartzMap.derivCLM ℂ ℂ η : ℝ → ℂ) (r * u)) := by
        ext r; dsimp only [F']; rw [SchwartzMap.derivCLM_apply]
      rw [heq]
      exact (continuous_const (y := ((1 - u) ^ (β - 1) * u : ℝ))).smul
        ((SchwartzMap.derivCLM ℂ ℂ η).continuous.comp
          (continuous_id.mul continuous_const))
    exact hcont_u.continuousAt

/-- **Schwartz Caputo regularity and power-law decay**: for any `η : 𝓢(ℝ, ℂ)` and `0 < β < 1`,
the left-sided Riemann--Liouville fractional integral `riemannLiouvilleIntegral β 0 η` belongs to
`HasMellinKernelDecay · β (1 - β)`. -/
theorem hasMellinKernelDecay_riemannLiouvilleIntegral_schwartz (η : 𝓢(ℝ, ℂ))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasMellinKernelDecay (riemannLiouvilleIntegral β 0 (η : ℝ → ℂ)) β (1 - β) := by
  let g : ℝ → ℂ := riemannLiouvilleIntegral β 0 (η : ℝ → ℂ)
  let I : ℝ → ℂ := fun r ↦ ∫ u in Ioo (0 : ℝ) 1, ((1 - u) ^ (β - 1) : ℝ) • (η : ℝ → ℂ) (r * u)
  let I' : ℝ → ℂ :=
    fun r ↦ ∫ u in Ioo (0 : ℝ) 1, ((1 - u) ^ (β - 1) * u : ℝ) • deriv (η : ℝ → ℂ) (r * u)
  obtain ⟨hI_deriv, hI'_cont⟩ := hasDerivAt_and_continuous_integral_Ioo_schwartz η hβ0
  have hI_cont : Continuous I :=
    continuous_iff_continuousAt.mpr fun r ↦ (hI_deriv r).continuousAt
  have hG_pos : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hg_deriv_formula : ∀ r : ℝ, 0 < r →
      HasDerivAt g
        (((β * r ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * I r +
          ((r ^ β / Real.Gamma β : ℝ) : ℂ) * I' r) r := by
    intro r hr0
    have hpow_d : HasDerivAt (fun t : ℝ ↦ ((t ^ β / Real.Gamma β : ℝ) : ℂ))
        ((β * r ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) r := by
      have hp := ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hr0.ne')).div_const
        (Real.Gamma β)).ofReal_comp
      convert hp using 1
    have hprod := hpow_d.mul (hI_deriv r)
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr0] with t (ht : 0 < t)
    exact riemannLiouvilleIntegral_eq_mul_integral_Ioo ht (η : ℝ → ℂ)
  obtain ⟨M₀, hM₀0, hM₀_all⟩ := schwartz_rpow_decay_bound η 0
  have hM₀ : ∀ y : ℝ, ‖(η : ℝ → ℂ) y‖ ≤ M₀ := fun y ↦ by
    have hy := hM₀_all y; rwa [pow_zero, one_mul] at hy
  obtain ⟨S₁, hS₁0, hS₁_all⟩ := schwartz_rpow_decay_bound η 1
  have hS₁ : ∀ y : ℝ, |y| * ‖(η : ℝ → ℂ) y‖ ≤ S₁ := fun y ↦ by
    have hy := hS₁_all y; rwa [pow_one] at hy
  obtain ⟨S₂, hS₂0, hS₂⟩ := schwartz_rpow_decay_bound η 2
  obtain ⟨M₁, hM₁0, hM₁⟩ := schwartz_deriv_bound η
  obtain ⟨S'₂, hS'₂0, hS'₂⟩ := schwartz_rpow_decay_bound (SchwartzMap.derivCLM ℂ ℂ η) 2
  have hS'₂_d : ∀ y : ℝ, |y| ^ 2 * ‖deriv (η : ℝ → ℂ) y‖ ≤ S'₂ := fun y ↦ by
    have hy := hS'₂ y; rwa [SchwartzMap.derivCLM_apply] at hy
  have hL₀_int : IntegrableOn (fun t : ℝ ↦ ‖(η : ℝ → ℂ) t‖) (Ioi 0) :=
    η.integrable.norm.integrableOn
  let L₀ : ℝ := ∫ t in Ioi (0 : ℝ), ‖(η : ℝ → ℂ) t‖
  have hL₀0 : 0 ≤ L₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hkern_int : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (β - 1)) (Ioo 0 1) :=
    integrableOn_one_sub_rpow_Ioo hβ0
  have hkern_val : (∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (β - 1)) = β⁻¹ :=
    integral_one_sub_rpow_Ioo hβ0
  have hI_small : ∀ r : ℝ, ‖I r‖ ≤ M₀ * β⁻¹ := by
    intro r
    calc ‖I r‖ ≤ ∫ u in Ioo (0 : ℝ) 1, M₀ * (1 - u) ^ (β - 1) := by
          refine norm_integral_le_of_norm_le (hkern_int.const_mul M₀) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hu.2]) (β - 1)),
            mul_comm]
          exact mul_le_mul_of_nonneg_right (hM₀ _) (Real.rpow_nonneg (by linarith [hu.2]) (β - 1))
      _ = M₀ * β⁻¹ := by rw [integral_const_mul, hkern_val]
  have hI'_small : ∀ r : ℝ, ‖I' r‖ ≤ M₁ * β⁻¹ := by
    intro r
    calc ‖I' r‖ ≤ ∫ u in Ioo (0 : ℝ) 1, M₁ * (1 - u) ^ (β - 1) := by
          refine norm_integral_le_of_norm_le (hkern_int.const_mul M₁) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have h1u0 : 0 ≤ 1 - u := by linarith [hu.2]
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1u0 _) hu.1.le)]
          calc (1 - u) ^ (β - 1) * u * ‖deriv (η : ℝ → ℂ) (r * u)‖
              ≤ (1 - u) ^ (β - 1) * 1 * M₁ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hu.2.le (Real.rpow_nonneg h1u0 _))
                  (hM₁ _) (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg h1u0 _) zero_le_one)
            _ = M₁ * (1 - u) ^ (β - 1) := by ring
      _ = M₁ * β⁻¹ := by rw [integral_const_mul, hkern_val]
  let K₀ : ℝ := (1 / 2 : ℝ) ^ (β - 1) * L₀ + 4 * S₂ * β⁻¹
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hI_large : ∀ r : ℝ, 1 ≤ r → ‖I r‖ ≤ K₀ * r⁻¹ := by
    intro r hr1
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hunion : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 :=
      (Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ico (1 / 2) 1) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hI_int : IntegrableOn (fun u : ℝ ↦ ((1 - u) ^ (β - 1) : ℝ) • (η : ℝ → ℂ) (r * u))
        (Ioo 0 1) := by
      refine (hkern_int.const_mul M₀).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        exact (((continuous_const.sub continuous_id).continuousOn.rpow_const
          fun u (hu : u ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (show 1 - u ≠ 0 by linarith [hu.2]))).smul
          (η.continuous.comp (continuous_const.mul continuous_id)).continuousOn
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hu.2]) (β - 1)),
          mul_comm]
        exact mul_le_mul_of_nonneg_right (hM₀ _) (Real.rpow_nonneg (by linarith [hu.2]) (β - 1))
    have hsplit : I r =
        (∫ u in Ioo (0 : ℝ) (1 / 2), ((1 - u) ^ (β - 1) : ℝ) • (η : ℝ → ℂ) (r * u)) +
        (∫ u in Ico (1 / 2) 1, ((1 - u) ^ (β - 1) : ℝ) • (η : ℝ → ℂ) (r * u)) := by
      dsimp only [I]
      rw [hunion, setIntegral_union hdisj measurableSet_Ico
        (hI_int.mono_set (Ioo_subset_Ioo_right (by norm_num)))
        (hI_int.mono_set (Ico_subset_Ioo_left (by norm_num)))]
    have hb_left :
        ‖∫ u in Ioo (0 : ℝ) (1 / 2), ((1 - u) ^ (β - 1) : ℝ) • (η : ℝ → ℂ) (r * u)‖ ≤
          ((1 / 2 : ℝ) ^ (β - 1) * L₀) * r⁻¹ := by
      let φ : ℝ → ℝ := fun u ↦ r * u
      have hφ_inj : InjOn φ (Ioo 0 (1 / 2)) := fun _ _ _ _ h ↦ mul_left_cancel₀ hr0.ne' h
      have hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), HasDerivWithinAt φ r (Ioo 0 (1 / 2)) u :=
        fun u _ ↦ by simpa [φ] using ((hasDerivAt_id u).const_mul r).hasDerivWithinAt
      have hφ_img : φ '' Ioo 0 (1 / 2) = Ioo 0 (r / 2) := by
        ext t; simp only [mem_image, mem_Ioo, φ]
        constructor
        · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
          exact ⟨mul_pos hr0 hu0, by linarith [mul_lt_mul_of_pos_left hu1 hr0]⟩
        · intro ⟨ht0, htr⟩
          refine ⟨r⁻¹ * t, ⟨mul_pos (inv_pos.mpr hr0) ht0, ?_⟩, mul_inv_cancel_left₀ hr0.ne' t⟩
          rw [inv_mul_lt_iff₀ hr0]; linarith
      have hscale : (∫ u in Ioo (0 : ℝ) (1 / 2), ‖(η : ℝ → ℂ) (r * u)‖) =
          r⁻¹ * ∫ t in Ioo (0 : ℝ) (r / 2), ‖(η : ℝ → ℂ) t‖ := by
        have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
          measurableSet_Ioo hφ_deriv hφ_inj (fun t : ℝ ↦ ‖(η : ℝ → ℂ) t‖)
        rw [hφ_img, abs_of_pos hr0] at hch
        rw [hch]
        simp only [φ, smul_eq_mul]
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        rw [inv_mul_cancel_left₀ hr0.ne']
      have hint_u : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℝ) ^ (β - 1) * ‖(η : ℝ → ℂ) (r * u)‖)
          (Ioo 0 (1 / 2)) := by
        have h1 : IntegrableOn (fun t : ℝ ↦ ‖(η : ℝ → ℂ) t‖) (Ioo 0 (r / 2)) :=
          hL₀_int.mono_set Ioo_subset_Ioi_self
        have h2 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
          measurableSet_Ioo hφ_deriv hφ_inj (fun t : ℝ ↦ ‖(η : ℝ → ℂ) t‖)).mp (hφ_img.symm ▸ h1)
        refine (h2.smul (r⁻¹ * (1 / 2 : ℝ) ^ (β - 1))).congr
          (ae_restrict_mem measurableSet_Ioo |>.mono fun u _ ↦ ?_)
        dsimp only [Function.comp_def, Pi.smul_apply, φ]
        rw [abs_of_pos hr0, smul_eq_mul, smul_eq_mul]
        have hinv : r⁻¹ * (1 / 2 : ℝ) ^ (β - 1) * (r * ‖(η : ℝ → ℂ) (r * u)‖) =
            (1 / 2 : ℝ) ^ (β - 1) * (r⁻¹ * r) * ‖(η : ℝ → ℂ) (r * u)‖ := by ring
        rw [hinv, inv_mul_cancel₀ hr0.ne', mul_one]
      calc ‖∫ u in Ioo (0 : ℝ) (1 / 2), ((1 - u) ^ (β - 1) : ℝ) • (η : ℝ → ℂ) (r * u)‖
          ≤ ∫ u in Ioo (0 : ℝ) (1 / 2), (1 / 2 : ℝ) ^ (β - 1) * ‖(η : ℝ → ℂ) (r * u)‖ := by
            refine norm_integral_le_of_norm_le hint_u ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hu.2]) (β - 1))]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.2]) (by linarith)
        _ = (1 / 2 : ℝ) ^ (β - 1) * (r⁻¹ * ∫ t in Ioo (0 : ℝ) (r / 2), ‖(η : ℝ → ℂ) t‖) := by
            rw [integral_const_mul, hscale]
        _ ≤ (1 / 2 : ℝ) ^ (β - 1) * (r⁻¹ * L₀) := by
            have hmono : (∫ t in Ioo (0 : ℝ) (r / 2), ‖(η : ℝ → ℂ) t‖) ≤ L₀ :=
              setIntegral_mono_set hL₀_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
                Ioo_subset_Ioi_self.eventuallySubset
            gcongr
        _ = ((1 / 2 : ℝ) ^ (β - 1) * L₀) * r⁻¹ := by ring
    have hb_right :
        ‖∫ u in Ico (1 / 2) 1, ((1 - u) ^ (β - 1) : ℝ) • (η : ℝ → ℂ) (r * u)‖ ≤
          (4 * S₂ * β⁻¹) * r⁻¹ := by
      have hdom_r : IntegrableOn (fun u : ℝ ↦ (4 * S₂ * r⁻¹ ^ 2) * (1 - u) ^ (β - 1))
          (Ico (1 / 2) 1) :=
        (hkern_int.mono_set (Ico_subset_Ioo_left (by norm_num))).const_mul _
      calc ‖∫ u in Ico (1 / 2) 1, ((1 - u) ^ (β - 1) : ℝ) • (η : ℝ → ℂ) (r * u)‖
          ≤ ∫ u in Ico (1 / 2) 1, (4 * S₂ * r⁻¹ ^ 2) * (1 - u) ^ (β - 1) := by
            refine norm_integral_le_of_norm_le hdom_r ?_
            filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
            have hru_ge : r / 2 ≤ r * u := by nlinarith [hu.1]
            have hru_pos : 0 < r * u := by linarith [hr0, hru_ge]
            have hsq_ge : (r / 2) ^ 2 ≤ |r * u| ^ 2 := by
              rw [abs_of_pos hru_pos]; nlinarith
            have hη_le : ‖(η : ℝ → ℂ) (r * u)‖ ≤ 4 * S₂ * r⁻¹ ^ 2 := by
              have hb := hS₂ (r * u)
              have h1 : (r / 2) ^ 2 * ‖(η : ℝ → ℂ) (r * u)‖ ≤ S₂ :=
                (mul_le_mul_of_nonneg_right hsq_ge (norm_nonneg _)).trans hb
              rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)] at h1
              calc ‖(η : ℝ → ℂ) (r * u)‖ = (r ^ 2 * ‖(η : ℝ → ℂ) (r * u)‖) * r⁻¹ ^ 2 := by
                    field_simp [hr0.ne']
                _ ≤ (S₂ * 2 ^ 2) * r⁻¹ ^ 2 := by gcongr
                _ = 4 * S₂ * r⁻¹ ^ 2 := by ring
            rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hu.2]) (β - 1)),
              mul_comm]
            exact mul_le_mul_of_nonneg_right hη_le (Real.rpow_nonneg (by linarith [hu.2]) (β - 1))
        _ = (4 * S₂ * r⁻¹ ^ 2) * ∫ u in Ico (1 / 2) 1, (1 - u) ^ (β - 1) := integral_const_mul _ _
        _ ≤ (4 * S₂ * r⁻¹ ^ 2) * β⁻¹ := by
            have hle : (∫ u in Ico (1 / 2) 1, (1 - u) ^ (β - 1)) ≤ β⁻¹ := by
              rw [← hkern_val]
              exact setIntegral_mono_set hkern_int
                (ae_restrict_mem measurableSet_Ioo |>.mono fun u hu ↦
                  Real.rpow_nonneg (by linarith [hu.2]) (β - 1))
                (Ico_subset_Ioo_left (b := (1 : ℝ))
                  (by norm_num : (0 : ℝ) < 1 / 2)).eventuallySubset
            gcongr
        _ = (4 * S₂ * β⁻¹) * (r⁻¹ * r⁻¹) := by ring
        _ ≤ (4 * S₂ * β⁻¹) * (r⁻¹ * 1) := by
            have hrinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
            gcongr
        _ = (4 * S₂ * β⁻¹) * r⁻¹ := by ring
    calc ‖I r‖
        ≤ ‖∫ u in Ioo (0 : ℝ) (1 / 2), ((1 - u) ^ (β - 1) : ℝ) • (η : ℝ → ℂ) (r * u)‖ +
            ‖∫ u in Ico (1 / 2) 1, ((1 - u) ^ (β - 1) : ℝ) • (η : ℝ → ℂ) (r * u)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ((1 / 2 : ℝ) ^ (β - 1) * L₀) * r⁻¹ + (4 * S₂ * β⁻¹) * r⁻¹ := add_le_add hb_left hb_right
      _ = K₀ * r⁻¹ := by dsimp [K₀]; ring
  let B₁ : ℝ := (1 / 2 : ℝ) ^ (β - 1) + |β - 1| * (1 / 2 : ℝ) ^ (β - 2) * (1 / 2 : ℝ)
  have hB₁0 : 0 ≤ B₁ := by positivity
  let K₁ : ℝ := ((1 / 2 : ℝ) ^ β * (2 * S₁) + B₁ * L₀) + 4 * S'₂ * β⁻¹
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hI'_large : ∀ r : ℝ, 1 ≤ r → ‖I' r‖ ≤ K₁ * r⁻¹ ^ 2 := by
    intro r hr1
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hunion : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 :=
      (Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ico (1 / 2) 1) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hI'_int : IntegrableOn
        (fun u : ℝ ↦ ((1 - u) ^ (β - 1) * u : ℝ) • deriv (η : ℝ → ℂ) (r * u)) (Ioo 0 1) := by
      refine (hkern_int.const_mul M₁).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        exact ((((continuous_const.sub continuous_id).continuousOn.rpow_const
          fun u (hu : u ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (show 1 - u ≠ 0 by linarith [hu.2]))).mul
          continuousOn_id).smul
          ((SchwartzMap.derivCLM ℂ ℂ η).continuous.comp
            (continuous_const.mul continuous_id)).continuousOn
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have h1u0 : 0 ≤ 1 - u := by linarith [hu.2]
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1u0 _) hu.1.le)]
        calc (1 - u) ^ (β - 1) * u * ‖deriv (η : ℝ → ℂ) (r * u)‖
            ≤ (1 - u) ^ (β - 1) * 1 * M₁ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu.2.le (Real.rpow_nonneg h1u0 _))
                (hM₁ _) (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg h1u0 _) zero_le_one)
          _ = M₁ * (1 - u) ^ (β - 1) := by ring
    have hsplit : I' r =
        (∫ u in Ioo (0 : ℝ) (1 / 2), ((1 - u) ^ (β - 1) * u : ℝ) • deriv (η : ℝ → ℂ) (r * u)) +
        (∫ u in Ico (1 / 2) 1, ((1 - u) ^ (β - 1) * u : ℝ) • deriv (η : ℝ → ℂ) (r * u)) := by
      dsimp only [I']
      rw [hunion, setIntegral_union hdisj measurableSet_Ico
        (hI'_int.mono_set (Ioo_subset_Ioo_right (by norm_num)))
        (hI'_int.mono_set (Ico_subset_Ioo_left (by norm_num)))]
    have hb_left :
        ‖∫ u in Ioo (0 : ℝ) (1 / 2), ((1 - u) ^ (β - 1) * u : ℝ) • deriv (η : ℝ → ℂ) (r * u)‖ ≤
          (((1 / 2 : ℝ) ^ β * (2 * S₁) + B₁ * L₀)) * r⁻¹ ^ 2 := by
      let w : ℝ → ℂ := fun u ↦ (((1 - u) ^ (β - 1) * u : ℝ) : ℂ)
      let w' : ℝ → ℂ := fun u ↦
        (((1 - u) ^ (β - 1) - (β - 1) * (1 - u) ^ (β - 2) * u : ℝ) : ℂ)
      have hw_deriv : ∀ u ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt w (w' u) u := by
        intro u hu
        rw [uIcc_of_le (by norm_num)] at hu
        have h1u : 0 < 1 - u := by linarith [hu.2]
        have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
        have hd_pow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (β - 1))
            ((β - 1) * (1 - u) ^ (β - 1 - 1) * (-1)) u :=
          (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl h1u.ne')).comp u hd_sub
        have hd_mul := (hd_pow.mul (hasDerivAt_id u)).ofReal_comp
        convert hd_mul using 1
        · rfl
        · dsimp only [w', id_eq]
          congr 1
          have hexp : β - 1 - 1 = β - 2 := by ring
          rw [hexp]; ring
      let v : ℝ → ℂ := fun u ↦ (η : ℝ → ℂ) (r * u)
      let v' : ℝ → ℂ := fun u ↦ (r : ℂ) * deriv (η : ℝ → ℂ) (r * u)
      have hv_deriv : ∀ u ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt v (v' u) u := fun u _ ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ r * t) r u := by
          simpa using (hasDerivAt_id u).const_mul r
        have hc := η.differentiableAt.hasDerivAt.scomp u hd
        convert hc using 1
        rfl
      have hw'_cont : ContinuousOn w' (uIcc (0 : ℝ) (1 / 2)) := by
        rw [uIcc_of_le (by norm_num)]
        refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
        exact (((continuous_const.sub continuous_id).continuousOn.rpow_const
          fun u (hu : u ∈ Icc (0 : ℝ) (1 / 2)) ↦ Or.inl (show 1 - u ≠ 0 by linarith [hu.2])).sub
          ((continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.rpow_const
            fun u (hu : u ∈ Icc (0 : ℝ) (1 / 2)) ↦
              Or.inl (show 1 - u ≠ 0 by linarith [hu.2]))).mul
            continuousOn_id))
      have hv'_cont : ContinuousOn v' (uIcc (0 : ℝ) (1 / 2)) :=
        continuousOn_const.mul ((SchwartzMap.derivCLM ℂ ℂ η).continuous.comp
          (continuous_const.mul continuous_id)).continuousOn
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        hw_deriv hv_deriv hw'_cont.intervalIntegrable hv'_cont.intervalIntegrable
      have hmul_eq : (∫ u in Ioo (0 : ℝ) (1 / 2),
          ((1 - u) ^ (β - 1) * u : ℝ) • deriv (η : ℝ → ℂ) (r * u)) =
          (r : ℂ)⁻¹ * (w (1 / 2) * v (1 / 2) - w 0 * v 0 -
            ∫ u in (0 : ℝ)..(1 / 2), w' u * v u) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), ← hibp,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        dsimp only [w, v']
        rw [Complex.real_smul]
        field_simp [hrc_ne]
      have hw0 : w 0 = 0 := by simp [w]
      have hw12_norm : ‖w (1 / 2)‖ = (1 / 2 : ℝ) ^ β := by
        dsimp only [w]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
          show (1 / 2 : ℝ) ^ (β - 1) * (1 / 2) = (1 / 2 : ℝ) ^ (β - 1) * (1 / 2 : ℝ) ^ (1 : ℝ) by
            rw [Real.rpow_one],
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hv12_norm : ‖v (1 / 2)‖ ≤ (2 * S₁) * r⁻¹ := by
        dsimp only [v]
        have hb := hS₁ (r * (1 / 2))
        rw [abs_of_pos (by positivity)] at hb
        calc ‖(η : ℝ → ℂ) (r * (1 / 2))‖
            = 2 * ((r * (1 / 2)) * ‖(η : ℝ → ℂ) (r * (1 / 2))‖) * r⁻¹ := by field_simp [hr0.ne']
          _ ≤ 2 * S₁ * r⁻¹ := by gcongr
          _ = (2 * S₁) * r⁻¹ := by ring
      have hw'_bound : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), ‖w' u‖ ≤ B₁ := by
        intro u hu
        dsimp only [w', B₁]
        rw [Complex.norm_real, Real.norm_eq_abs]
        have h1 : (1 - u) ^ (β - 1) ≤ (1 / 2 : ℝ) ^ (β - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.2]) (by linarith)
        have h2 : (1 - u) ^ (β - 2) ≤ (1 / 2 : ℝ) ^ (β - 2) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.2]) (by linarith)
        calc |(1 - u) ^ (β - 1) - (β - 1) * (1 - u) ^ (β - 2) * u|
            ≤ |(1 - u) ^ (β - 1)| + |(β - 1) * (1 - u) ^ (β - 2) * u| := abs_sub _ _
          _ = (1 - u) ^ (β - 1) + |β - 1| * (1 - u) ^ (β - 2) * u := by
              rw [abs_of_nonneg (Real.rpow_nonneg (by linarith [hu.2]) (β - 1)),
                abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hu.2]) (β - 2)),
                abs_of_nonneg hu.1.le]
          _ ≤ (1 / 2 : ℝ) ^ (β - 1) + |β - 1| * (1 / 2 : ℝ) ^ (β - 2) * (1 / 2) := by
              gcongr
              · exact hu.1.le
              · exact hu.2.le
      have hint_w'v : ‖∫ u in (0 : ℝ)..(1 / 2), w' u * v u‖ ≤ (B₁ * L₀) * r⁻¹ := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        let φ : ℝ → ℝ := fun u ↦ r * u
        have hφ_inj : InjOn φ (Ioo 0 (1 / 2)) := fun _ _ _ _ h ↦ mul_left_cancel₀ hr0.ne' h
        have hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), HasDerivWithinAt φ r (Ioo 0 (1 / 2)) u :=
          fun u _ ↦ by simpa [φ] using ((hasDerivAt_id u).const_mul r).hasDerivWithinAt
        have hφ_img : φ '' Ioo 0 (1 / 2) = Ioo 0 (r / 2) := by
          ext t; simp only [mem_image, mem_Ioo, φ]
          constructor
          · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
            exact ⟨mul_pos hr0 hu0, by linarith [mul_lt_mul_of_pos_left hu1 hr0]⟩
          · intro ⟨ht0, htr⟩
            refine ⟨r⁻¹ * t, ⟨mul_pos (inv_pos.mpr hr0) ht0, ?_⟩, mul_inv_cancel_left₀ hr0.ne' t⟩
            rw [inv_mul_lt_iff₀ hr0]; linarith
        have hint_u : IntegrableOn (fun u : ℝ ↦ B₁ * ‖(η : ℝ → ℂ) (r * u)‖) (Ioo 0 (1 / 2)) := by
          have h1 : IntegrableOn (fun t : ℝ ↦ ‖(η : ℝ → ℂ) t‖) (Ioo 0 (r / 2)) :=
            hL₀_int.mono_set Ioo_subset_Ioi_self
          have h2 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
            measurableSet_Ioo hφ_deriv hφ_inj (fun t : ℝ ↦ ‖(η : ℝ → ℂ) t‖)).mp (hφ_img.symm ▸ h1)
          refine (h2.smul (r⁻¹ * B₁)).congr
            (ae_restrict_mem measurableSet_Ioo |>.mono fun u _ ↦ ?_)
          dsimp only [Function.comp_def, Pi.smul_apply, φ]
          rw [abs_of_pos hr0, smul_eq_mul, smul_eq_mul]
          have hinv : r⁻¹ * B₁ * (r * ‖(η : ℝ → ℂ) (r * u)‖) =
              B₁ * (r⁻¹ * r) * ‖(η : ℝ → ℂ) (r * u)‖ := by ring
          rw [hinv, inv_mul_cancel₀ hr0.ne', mul_one]
        have hscale : (∫ u in Ioo (0 : ℝ) (1 / 2), ‖(η : ℝ → ℂ) (r * u)‖) =
            r⁻¹ * ∫ t in Ioo (0 : ℝ) (r / 2), ‖(η : ℝ → ℂ) t‖ := by
          have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
            measurableSet_Ioo hφ_deriv hφ_inj (fun t : ℝ ↦ ‖(η : ℝ → ℂ) t‖)
          rw [hφ_img, abs_of_pos hr0] at hch
          rw [hch]
          simp only [φ, smul_eq_mul]
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          rw [inv_mul_cancel_left₀ hr0.ne']
        calc ‖∫ u in Ioo (0 : ℝ) (1 / 2), w' u * v u‖
            ≤ ∫ u in Ioo (0 : ℝ) (1 / 2), B₁ * ‖(η : ℝ → ℂ) (r * u)‖ := by
              refine norm_integral_le_of_norm_le hint_u ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hw'_bound u hu) (norm_nonneg _)
          _ = B₁ * (r⁻¹ * ∫ t in Ioo (0 : ℝ) (r / 2), ‖(η : ℝ → ℂ) t‖) := by
              rw [integral_const_mul, hscale]
          _ ≤ B₁ * (r⁻¹ * L₀) := by
              have hmono : (∫ t in Ioo (0 : ℝ) (r / 2), ‖(η : ℝ → ℂ) t‖) ≤ L₀ :=
                setIntegral_mono_set hL₀_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  Ioo_subset_Ioi_self.eventuallySubset
              gcongr
          _ = (B₁ * L₀) * r⁻¹ := by ring
      rw [hmul_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le, hw0,
        zero_mul, sub_zero]
      calc r⁻¹ * ‖w (1 / 2) * v (1 / 2) - ∫ u in (0 : ℝ)..(1 / 2), w' u * v u‖
          ≤ r⁻¹ * (‖w (1 / 2)‖ * ‖v (1 / 2)‖ + ‖∫ u in (0 : ℝ)..(1 / 2), w' u * v u‖) := by
            gcongr
            exact (norm_sub_le _ _).trans (by rw [norm_mul])
        _ ≤ r⁻¹ * ((1 / 2 : ℝ) ^ β * ((2 * S₁) * r⁻¹) + (B₁ * L₀) * r⁻¹) := by
            rw [hw12_norm]; gcongr
        _ = ((1 / 2 : ℝ) ^ β * (2 * S₁) + B₁ * L₀) * r⁻¹ ^ 2 := by ring
    have hb_right :
        ‖∫ u in Ico (1 / 2) 1, ((1 - u) ^ (β - 1) * u : ℝ) • deriv (η : ℝ → ℂ) (r * u)‖ ≤
          (4 * S'₂ * β⁻¹) * r⁻¹ ^ 2 := by
      have hdom_r : IntegrableOn (fun u : ℝ ↦ (4 * S'₂ * r⁻¹ ^ 2) * (1 - u) ^ (β - 1))
          (Ico (1 / 2) 1) :=
        (hkern_int.mono_set (Ico_subset_Ioo_left (by norm_num))).const_mul _
      calc ‖∫ u in Ico (1 / 2) 1, ((1 - u) ^ (β - 1) * u : ℝ) • deriv (η : ℝ → ℂ) (r * u)‖
          ≤ ∫ u in Ico (1 / 2) 1, (4 * S'₂ * r⁻¹ ^ 2) * (1 - u) ^ (β - 1) := by
            refine norm_integral_le_of_norm_le hdom_r ?_
            filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
            have hru_ge : r / 2 ≤ r * u := by nlinarith [hu.1]
            have hru_pos : 0 < r * u := by linarith [hr0, hru_ge]
            have hu0 : 0 ≤ u := by linarith [hu.1]
            have hsq_ge : (r / 2) ^ 2 ≤ |r * u| ^ 2 := by
              rw [abs_of_pos hru_pos]; nlinarith
            have hd_le : ‖deriv (η : ℝ → ℂ) (r * u)‖ ≤ 4 * S'₂ * r⁻¹ ^ 2 := by
              have hb := hS'₂_d (r * u)
              have h1 : (r / 2) ^ 2 * ‖deriv (η : ℝ → ℂ) (r * u)‖ ≤ S'₂ :=
                (mul_le_mul_of_nonneg_right hsq_ge (norm_nonneg _)).trans hb
              rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)] at h1
              calc ‖deriv (η : ℝ → ℂ) (r * u)‖
                  = (r ^ 2 * ‖deriv (η : ℝ → ℂ) (r * u)‖) * r⁻¹ ^ 2 := by
                    field_simp [hr0.ne']
                _ ≤ (S'₂ * 2 ^ 2) * r⁻¹ ^ 2 := by gcongr
                _ = 4 * S'₂ * r⁻¹ ^ 2 := by ring
            rw [norm_smul, Real.norm_of_nonneg
              (mul_nonneg (Real.rpow_nonneg (by linarith [hu.2]) (β - 1)) hu0)]
            calc (1 - u) ^ (β - 1) * u * ‖deriv (η : ℝ → ℂ) (r * u)‖
                ≤ (1 - u) ^ (β - 1) * 1 * (4 * S'₂ * r⁻¹ ^ 2) :=
                  mul_le_mul
                    (mul_le_mul_of_nonneg_left hu.2.le
                      (Real.rpow_nonneg (by linarith [hu.2]) (β - 1)))
                    hd_le (norm_nonneg _)
                    (mul_nonneg (Real.rpow_nonneg (by linarith [hu.2]) (β - 1)) zero_le_one)
              _ = (4 * S'₂ * r⁻¹ ^ 2) * (1 - u) ^ (β - 1) := by ring
        _ = (4 * S'₂ * r⁻¹ ^ 2) * ∫ u in Ico (1 / 2) 1, (1 - u) ^ (β - 1) := integral_const_mul _ _
        _ ≤ (4 * S'₂ * r⁻¹ ^ 2) * β⁻¹ := by
            have hle : (∫ u in Ico (1 / 2) 1, (1 - u) ^ (β - 1)) ≤ β⁻¹ := by
              rw [← hkern_val]
              exact setIntegral_mono_set hkern_int
                (ae_restrict_mem measurableSet_Ioo |>.mono fun u hu ↦
                  Real.rpow_nonneg (by linarith [hu.2]) (β - 1))
                (Ico_subset_Ioo_left (b := (1 : ℝ))
                  (by norm_num : (0 : ℝ) < 1 / 2)).eventuallySubset
            gcongr
        _ = (4 * S'₂ * β⁻¹) * r⁻¹ ^ 2 := by ring
    calc ‖I' r‖
        ≤ ‖∫ u in Ioo (0 : ℝ) (1 / 2), ((1 - u) ^ (β - 1) * u : ℝ) • deriv (η : ℝ → ℂ) (r * u)‖ +
            ‖∫ u in Ico (1 / 2) 1, ((1 - u) ^ (β - 1) * u : ℝ) • deriv (η : ℝ → ℂ) (r * u)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (((1 / 2 : ℝ) ^ β * (2 * S₁) + B₁ * L₀)) * r⁻¹ ^ 2 + (4 * S'₂ * β⁻¹) * r⁻¹ ^ 2 :=
        add_le_add hb_left hb_right
      _ = K₁ * r⁻¹ ^ 2 := by dsimp [K₁]; ring
  refine
    { hq := hβ0
      hp0 := sub_pos.mpr hβ1
      hp1 := by linarith
      cont_Ici := fun r (hr : 0 ≤ r) ↦ by
        have hIcc := MeasureTheory.continuousOn_riemannLiouvilleIntegral (a := (0 : ℝ))
          (b := r + 1) hβ0 (by linarith) η.continuous.continuousOn
        refine (hIcc r ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin ?_
        rw [← Ici_inter_Iic, Set.inter_comm, nhdsWithin]
        exact Filter.inter_mem_inf (Iic_mem_nhds (by linarith : r < r + 1))
          (Filter.mem_principal_self (Ici (0 : ℝ)))
      map_zero := riemannLiouvilleIntegral_same β 0 (η : ℝ → ℂ)
      diff_Ioi := fun r hr0 ↦ (hg_deriv_formula r hr0).differentiableAt
      cont_deriv_Ioi := ?_
      exists_bounds := ?_ }
  · have hformula_eq : EqOn (deriv g)
        (fun r : ℝ ↦ ((β * r ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * I r +
          ((r ^ β / Real.Gamma β : ℝ) : ℂ) * I' r) (Ioi 0) :=
      fun r (hr0 : 0 < r) ↦ (hg_deriv_formula r hr0).deriv
    refine ContinuousOn.congr ?_ hformula_eq
    have hc1 : ContinuousOn (fun r : ℝ ↦ ((β * r ^ (β - 1) / Real.Gamma β : ℝ) : ℂ)) (Ioi 0) :=
      Complex.continuous_ofReal.continuousOn.comp
        (((continuousOn_const.mul
          (continuousOn_id.rpow_const
            fun x (hx : 0 < x) ↦ Or.inl (show x ≠ 0 from hx.ne'))).div_const _))
        (mapsTo_univ _ _)
    have hc2 : ContinuousOn (fun r : ℝ ↦ ((r ^ β / Real.Gamma β : ℝ) : ℂ)) (Ioi 0) :=
      Complex.continuous_ofReal.continuousOn.comp
        ((continuousOn_id.rpow_const
          fun x (hx : 0 < x) ↦ Or.inl (show x ≠ 0 from hx.ne')).div_const _)
        (mapsTo_univ _ _)
    exact (hc1.mul hI_cont.continuousOn).add (hc2.mul hI'_cont.continuousOn)
  · refine ⟨M₀ * β⁻¹ / Real.Gamma β, (β * (M₀ * β⁻¹) + M₁ * β⁻¹) / Real.Gamma β,
      K₀ / Real.Gamma β, (β * K₀ + K₁) / Real.Gamma β,
      by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
    · intro r hr0 _
      rw [riemannLiouvilleIntegral_eq_mul_integral_Ioo hr0 (η : ℝ → ℂ), norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hr0.le _) hG_pos.le)]
      calc r ^ β / Real.Gamma β * ‖I r‖
          ≤ r ^ β / Real.Gamma β * (M₀ * β⁻¹) :=
            mul_le_mul_of_nonneg_left (hI_small r)
              (div_nonneg (Real.rpow_nonneg hr0.le _) hG_pos.le)
        _ = (M₀ * β⁻¹ / Real.Gamma β) * r ^ β := by ring
    · intro r hr0 hr1
      rw [(hg_deriv_formula r hr0).deriv]
      have hr_pow_le : r ^ β ≤ r ^ (β - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
      calc ‖((β * r ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * I r +
            ((r ^ β / Real.Gamma β : ℝ) : ℂ) * I' r‖
          ≤ ‖((β * r ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * I r‖ +
              ‖((r ^ β / Real.Gamma β : ℝ) : ℂ) * I' r‖ := norm_add_le _ _
        _ = (β * r ^ (β - 1) / Real.Gamma β) * ‖I r‖ + (r ^ β / Real.Gamma β) * ‖I' r‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        _ ≤ (β * r ^ (β - 1) / Real.Gamma β) * (M₀ * β⁻¹) +
              (r ^ (β - 1) / Real.Gamma β) * (M₁ * β⁻¹) := by
              gcongr
              · exact hI_small r
              · exact hI'_small r
        _ = ((β * (M₀ * β⁻¹) + M₁ * β⁻¹) / Real.Gamma β) * r ^ (β - 1) := by ring
    · intro r hr1
      have hr0 : 0 < r := zero_lt_one.trans_le hr1
      rw [riemannLiouvilleIntegral_eq_mul_integral_Ioo hr0 (η : ℝ → ℂ), norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hr0.le _) hG_pos.le)]
      calc r ^ β / Real.Gamma β * ‖I r‖
          ≤ r ^ β / Real.Gamma β * (K₀ * r⁻¹) :=
            mul_le_mul_of_nonneg_left (hI_large r hr1)
              (div_nonneg (Real.rpow_nonneg hr0.le _) hG_pos.le)
        _ = (K₀ / Real.Gamma β) * (r ^ β * r⁻¹) := by ring
        _ = (K₀ / Real.Gamma β) * r ^ (-(1 - β)) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hr0]
            congr 2; ring
    · intro r hr1
      have hr0 : 0 < r := zero_lt_one.trans_le hr1
      rw [(hg_deriv_formula r hr0).deriv]
      calc ‖((β * r ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * I r +
            ((r ^ β / Real.Gamma β : ℝ) : ℂ) * I' r‖
          ≤ ‖((β * r ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * I r‖ +
              ‖((r ^ β / Real.Gamma β : ℝ) : ℂ) * I' r‖ := norm_add_le _ _
        _ = (β * r ^ (β - 1) / Real.Gamma β) * ‖I r‖ + (r ^ β / Real.Gamma β) * ‖I' r‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        _ ≤ (β * r ^ (β - 1) / Real.Gamma β) * (K₀ * r⁻¹) +
              (r ^ β / Real.Gamma β) * (K₁ * r⁻¹ ^ 2) := by
              gcongr
              · exact hI_large r hr1
              · exact hI'_large r hr1
        _ = (β * K₀ / Real.Gamma β) * (r ^ (β - 1) * r⁻¹) +
              (K₁ / Real.Gamma β) * (r ^ β * (r⁻¹ * r⁻¹)) := by ring
        _ = ((β * K₀ + K₁) / Real.Gamma β) * r ^ (-(1 - β) - 1) := by
              have h1 : r ^ (β - 1) * r⁻¹ = r ^ (-(1 - β) - 1) := by
                rw [← Real.rpow_neg_one, ← Real.rpow_add hr0]; congr 1; ring
              have h2 : r ^ β * (r⁻¹ * r⁻¹) = r ^ (-(1 - β) - 1) := by
                rw [← Real.rpow_neg_one, ← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 1; ring
              rw [h1, h2]; ring

/-- For any Schwartz function `f` on `ℝ` (`n = 1`) and `0 < α < 1`, the order-`1` Caputo
derivative `caputoDerivOrder 1 α 0 φ` satisfies `HasMellinKernelDecay · (1 - α) α`. -/
theorem hasMellinKernelDecay_caputoDerivOrder_one_schwartz {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    HasMellinKernelDecay (caputoDerivOrder 1 α 0 φ) (1 - α) α := by
  intro φ
  let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
  let η₁ : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ ψ
  have hprof : φ = radialProfile (by decide : 0 < 1) f := by
    ext y
    dsimp only [φ]
    rw [radialProfile_apply, radialUnitVec_def]
    congr 1
    ext i
    fin_cases i
    simp [EuclideanSpace.single]
  have hψ_coe : (ψ : ℝ → ℂ) = φ := (coe_radialProfileCLM _ f).trans hprof.symm
  have hη₁_coe : (η₁ : ℝ → ℂ) = iteratedDeriv 1 φ := by
    ext y
    change ((SchwartzMap.derivCLM ℂ ℂ) ψ) y = iteratedDeriv 1 φ y
    rw [SchwartzMap.derivCLM_apply, ← iteratedDeriv_one, hψ_coe]
  have hcap_eq : caputoDerivOrder 1 α 0 φ = riemannLiouvilleIntegral (1 - α) 0 (η₁ : ℝ → ℂ) := by
    ext r; rw [caputoDerivOrder_def, Nat.cast_one, hη₁_coe]
  have hdec := hasMellinKernelDecay_riemannLiouvilleIntegral_schwartz η₁
    (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1)
  have h1sub : 1 - (1 - α) = α := by ring
  rw [h1sub] at hdec
  rwa [hcap_eq]

/-- For any Schwartz function `f` on `ℝ` (`n = 1`) and `1 < α < 2`, the order-`2` Caputo
derivative `caputoDerivOrder 2 α 0 φ` satisfies `HasMellinKernelDecay · (2 - α) (α - 1)`. -/
theorem hasMellinKernelDecay_caputoDerivOrder_two_schwartz {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    HasMellinKernelDecay (caputoDerivOrder 2 α 0 φ) (2 - α) (α - 1) := by
  intro φ
  let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
  let η₂ : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ)
  have hprof : φ = radialProfile (by decide : 0 < 1) f := by
    ext y
    dsimp only [φ]
    rw [radialProfile_apply, radialUnitVec_def]
    congr 1
    ext i
    fin_cases i
    simp [EuclideanSpace.single]
  have hψ_coe : (ψ : ℝ → ℂ) = φ := (coe_radialProfileCLM _ f).trans hprof.symm
  have hη₂_coe : (η₂ : ℝ → ℂ) = iteratedDeriv 2 φ := by
    ext y
    dsimp only [η₂]
    rw [SchwartzMap.derivCLM_apply, iteratedDeriv_succ, iteratedDeriv_one]
    congr 1
    ext z
    rw [SchwartzMap.derivCLM_apply, hψ_coe]
  have hcap_eq : caputoDerivOrder 2 α 0 φ = riemannLiouvilleIntegral (2 - α) 0 (η₂ : ℝ → ℂ) := by
    ext r; rw [caputoDerivOrder_def, Nat.cast_two, hη₂_coe]
  have hdec := hasMellinKernelDecay_riemannLiouvilleIntegral_schwartz η₂
    (by linarith : 0 < 2 - α) (by linarith : 2 - α < 1)
  have h1sub : 1 - (2 - α) = α - 1 := by ring
  rw [h1sub] at hdec
  rwa [hcap_eq]

private lemma norm_le_mul_inv_of_abs_mul_le {u : ℝ → ℂ} {C : ℝ}
    (hCu : ∀ y : ℝ, |y| * ‖u y‖ ≤ C) {y : ℝ} (hy : 0 < |y|) :
    ‖u y‖ ≤ C * |y|⁻¹ := by
  rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ hy, mul_comm]
  exact hCu y

private lemma integrableOn_cauchy_of_inv_decay {u : ℝ → ℂ} (hu : Continuous u)
    {C : ℝ} (hC0 : 0 ≤ C) (hCu : ∀ y : ℝ, |y| * ‖u y‖ ≤ C)
    (s : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set ℝ}
    (hA : MeasurableSet A) (hAsub : A ⊆ {s' : ℝ | δ ≤ |s - s'|}) :
    IntegrableOn (fun s' : ℝ ↦ u s' / ((s - s' : ℝ) : ℂ)) A := by
  let B : ℝ := max (2 * |s| + 1) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBs : 2 * |s| + 1 ≤ B := le_max_left _ _
  have hcont_all : ContinuousOn (fun s' : ℝ ↦ u s' / ((s - s' : ℝ) : ℂ)) A :=
    hu.continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
      fun s' hs' ↦ Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ.trans_le (hAsub hs')))
  have hsplit : A = (A ∩ Icc (-B) B) ∪ ((A ∩ Ioi B) ∪ (A ∩ Iio (-B))) := by
    ext s'; simp only [mem_union, mem_inter_iff, mem_Icc, mem_Ioi, mem_Iio]
    constructor
    · intro hs'
      by_cases h1 : s' ≤ B
      · by_cases h2 : -B ≤ s'
        · exact Or.inl ⟨hs', h2, h1⟩
        · exact Or.inr (Or.inr ⟨hs', not_le.mp h2⟩)
      · exact Or.inr (Or.inl ⟨hs', not_le.mp h1⟩)
    · rintro (⟨hs', _⟩ | ⟨hs', _⟩ | ⟨hs', _⟩) <;> exact hs'
  rw [hsplit]
  refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
  · have hcomp : IsCompact (Icc (-B) B ∩ {s' : ℝ | δ ≤ |s - s'|}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const
        (continuous_abs.comp (continuous_const.sub continuous_id)))
    have hcont_c : ContinuousOn (fun s' : ℝ ↦ u s' / ((s - s' : ℝ) : ℂ))
        (Icc (-B) B ∩ {s' : ℝ | δ ≤ |s - s'|}) :=
      hu.continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
        fun _ hs' ↦ Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ.trans_le hs'.2))
    exact (hcont_c.integrableOn_compact hcomp).mono_set fun _ hs' ↦ ⟨hs'.2, hAsub hs'.1⟩
  · have hdom : IntegrableOn (fun s' : ℝ ↦ (2 * C) * s' ^ (-2 : ℝ)) (Ioi B) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (zero_lt_one.trans_le hB1)).const_mul _
    refine (hdom.mono_set inter_subset_right).mono'
      ((hcont_all.mono inter_subset_left).aestronglyMeasurable
        (hA.inter measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem (hA.inter measurableSet_Ioi)] with s' ⟨_, (hs'B : B < s')⟩
    have hs'pos : 0 < s' := zero_lt_one.trans_le (hB1.trans hs'B.le)
    have hdiff_ge : s' / 2 ≤ |s - s'| := by
      have := abs_sub_abs_le_abs_sub s' s
      rw [abs_sub_comm, abs_of_pos hs'pos] at this
      linarith
    have hub : ‖u s'‖ ≤ C * s'⁻¹ := by
      simpa [abs_of_pos hs'pos] using norm_le_mul_inv_of_abs_mul_le hCu (abs_pos.mpr hs'pos.ne')
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    calc ‖u s'‖ / |s - s'|
        ≤ (C * s'⁻¹) / (s' / 2) := div_le_div₀ (by positivity) hub (by positivity) hdiff_ge
      _ = (2 * C) * (s'⁻¹ * s'⁻¹) := by ring
      _ = (2 * C) * s' ^ (-2 : ℝ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hs'pos]; ring_nf
  · have hdom : IntegrableOn (fun s' : ℝ ↦ (2 * C) * (-s') ^ (-2 : ℝ)) (Iio (-B)) := by
      have hpos : IntegrableOn (fun t : ℝ ↦ (2 * C) * t ^ (-2 : ℝ)) (Ioi B) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) (zero_lt_one.trans_le hB1)).const_mul _
      have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi B)
        (f := fun t : ℝ ↦ (2 * C) * t ^ (-2 : ℝ))
      have hpre : (fun t : ℝ ↦ -t) ⁻¹' Ioi B = Iio (-B) := by ext x; simp [lt_neg]
      rw [hpre] at hmp
      exact hmp.mpr hpos
    refine (hdom.mono_set inter_subset_right).mono'
      ((hcont_all.mono inter_subset_left).aestronglyMeasurable
        (hA.inter measurableSet_Iio)) ?_
    filter_upwards [ae_restrict_mem (hA.inter measurableSet_Iio)] with s' ⟨_, (hs'B : s' < -B)⟩
    have hs'neg : s' < 0 := by linarith [zero_lt_one.trans_le hB1]
    have hns'pos : 0 < -s' := neg_pos.mpr hs'neg
    have hdiff_ge : (-s') / 2 ≤ |s - s'| := by
      have := abs_sub_abs_le_abs_sub (-s') (-s)
      rw [abs_of_pos hns'pos, abs_neg, neg_sub_neg] at this
      linarith
    have hub : ‖u s'‖ ≤ C * (-s')⁻¹ := by
      simpa [abs_of_neg hs'neg] using norm_le_mul_inv_of_abs_mul_le hCu (abs_pos.mpr hs'neg.ne)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    calc ‖u s'‖ / |s - s'|
        ≤ (C * (-s')⁻¹) / ((-s') / 2) :=
          div_le_div₀ (by positivity) hub (by positivity) hdiff_ge
      _ = (2 * C) * ((-s')⁻¹ * (-s')⁻¹) := by ring
      _ = (2 * C) * (-s') ^ (-2 : ℝ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hns'pos]; ring_nf

/-- Integrability of the folded Cauchy kernel `(u (s - t) - u (s + t)) / t` on `(0, ∞)` for
`C¹` data `u : ℝ → ℂ` satisfying `|y| * ‖u y‖ ≤ C`. -/
theorem integrableOn_folded_Ioi_of_inv_decay {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u)
    {C : ℝ} (hC0 : 0 ≤ C) (hCu : ∀ y : ℝ, |y| * ‖u y‖ ≤ C) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (u (s - t) - u (s + t)) / (t : ℂ)) (Ioi 0) := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuous_deriv le_rfl).continuousOn (s := Icc (s - 1) (s + 1)))
  let B : ℝ := max (2 * |s| + 1) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBs : 2 * |s| + 1 ≤ B := le_max_left _ _
  have hcont : ContinuousOn (fun t : ℝ ↦ (u (s - t) - u (s + t)) / (t : ℂ)) (Ioi 0) :=
    (((hu.continuous.comp (continuous_const.sub continuous_id)).sub
      (hu.continuous.comp (continuous_const.add continuous_id))).continuousOn).div
      Complex.continuous_ofReal.continuousOn fun _ (ht : 0 < _) ↦
        Complex.ofReal_ne_zero.mpr ht.ne'
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ (Ioc 1 B ∪ Ioi B) := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht0
      by_cases h1 : t ≤ 1
      · exact Or.inl ⟨ht0, h1⟩
      · by_cases h2 : t ≤ B
        · exact Or.inr (Or.inl ⟨not_le.mp h1, h2⟩)
        · exact Or.inr (Or.inr (not_le.mp h2))
    · rintro (⟨ht0, _⟩ | ⟨ht1, _⟩ | ht2) <;> linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
  · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * L)).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.1.le, div_le_iff₀ ht.1]
    have hmvt := (convex_Icc (s - t) (s + t)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ ((hu.differentiable one_ne_zero) y).hasDerivAt.hasDerivWithinAt)
      (fun y hy ↦ hL y ⟨by linarith [hy.1, ht.2], by linarith [hy.2, ht.2]⟩)
      (right_mem_Icc.mpr (by linarith [ht.1])) (left_mem_Icc.mpr (by linarith [ht.1]))
    rw [Real.norm_of_nonpos (by linarith [ht.1] : s - t - (s + t) ≤ 0)] at hmvt
    linarith
  · exact (hcont.mono fun t (ht : t ∈ Icc 1 B) ↦
      show 0 < t by linarith [ht.1]).integrableOn_compact isCompact_Icc
      |>.mono_set Ioc_subset_Icc_self
  · have hdom : IntegrableOn (fun t : ℝ ↦ (4 * C) * t ^ (-2 : ℝ)) (Ioi B) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (zero_lt_one.trans_le hB1)).const_mul _
    refine hdom.mono'
      ((hcont.mono (Ioi_subset_Ioi (zero_lt_one.trans_le hB1).le)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : B < t)
    have ht0 : 0 < t := zero_lt_one.trans_le (hB1.trans ht.le)
    have h1_ge : t / 2 ≤ |s - t| := by
      have := abs_sub_abs_le_abs_sub t s
      rw [abs_sub_comm, abs_of_pos ht0] at this; linarith
    have h2_ge : t / 2 ≤ |s + t| := by
      have := abs_sub_abs_le_abs_sub t (-s)
      rw [sub_neg_eq_add, add_comm, abs_neg, abs_of_pos ht0] at this; linarith
    have hb1 : ‖u (s - t)‖ ≤ 2 * C * t⁻¹ := by
      calc ‖u (s - t)‖ ≤ C * |s - t|⁻¹ :=
            norm_le_mul_inv_of_abs_mul_le hCu (lt_of_lt_of_le (by positivity) h1_ge)
        _ ≤ C * (t / 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1_ge) hC0
        _ = 2 * C * t⁻¹ := by ring
    have hb2 : ‖u (s + t)‖ ≤ 2 * C * t⁻¹ := by
      calc ‖u (s + t)‖ ≤ C * |s + t|⁻¹ :=
            norm_le_mul_inv_of_abs_mul_le hCu (lt_of_lt_of_le (by positivity) h2_ge)
        _ ≤ C * (t / 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2_ge) hC0
        _ = 2 * C * t⁻¹ := by ring
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    calc ‖u (s - t) - u (s + t)‖ / t
        ≤ (‖u (s - t)‖ + ‖u (s + t)‖) / t := by gcongr; exact norm_sub_le _ _
      _ ≤ (4 * C * t⁻¹) / t := by gcongr; linarith
      _ = (4 * C) * (t⁻¹ * t⁻¹) := by ring
      _ = (4 * C) * t ^ (-2 : ℝ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; ring_nf

/-- Folded Lebesgue integral representation of `Complex.hilbertTransformPV u s` for `C¹` data
`u : ℝ → ℂ` satisfying `|y| * ‖u y‖ ≤ C`. -/
theorem hilbertTransformPV_eq_folded_integral_of_inv_decay {u : ℝ → ℂ}
    (hu : ContDiff ℝ 1 u) {C : ℝ} (hC0 : 0 ≤ C) (hCu : ∀ y : ℝ, |y| * ‖u y‖ ≤ C) (s : ℝ) :
    Complex.hilbertTransformPV u s =
      (Real.pi : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (u (s - t) - u (s + t)) / (t : ℂ) := by
  have htrunc : ∀ δ : ℝ, 0 < δ →
      (∫ s' in {s' : ℝ | δ ≤ |s - s'|}, u s' / ((s - s' : ℝ) : ℂ)) =
        ∫ t in Ici δ, (u (s - t) - u (s + t)) / (t : ℂ) := by
    intro δ hδ
    have hset : {s' : ℝ | δ ≤ |s - s'|} = Iic (s - δ) ∪ Ici (s + δ) := by
      ext s'; simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
      constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
    have hdisj : Disjoint (Iic (s - δ)) (Ici (s + δ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, mem_Ici.mp h2]
    rw [hset, setIntegral_union hdisj measurableSet_Ici
      (integrableOn_cauchy_of_inv_decay hu.continuous hC0 hCu s hδ measurableSet_Iic
        fun _ hx ↦ hset ▸ Or.inl hx)
      (integrableOn_cauchy_of_inv_decay hu.continuous hC0 hCu s hδ measurableSet_Ici
        fun _ hx ↦ hset ▸ Or.inr hx)]
    have hL : (∫ s' in Iic (s - δ), u s' / ((s - s' : ℝ) : ℂ)) =
        ∫ t in Ici δ, u (s - t) / (t : ℂ) := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
        ← MeasureTheory.integral_sub_left_eq_self (μ := volume) _ s]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      have hmem : s - t ∈ Iic (s - δ) ↔ t ∈ Ici δ := by
        simp only [mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
      dsimp only; by_cases ht : t ∈ Ici δ
      · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_sub_cancel]
      · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
    have hR : (∫ s' in Ici (s + δ), u s' / ((s - s' : ℝ) : ℂ)) =
        ∫ t in Ici δ, -(u (s + t) / (t : ℂ)) := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
        ← MeasureTheory.integral_add_left_eq_self (μ := volume) _ s]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      have hmem : s + t ∈ Ici (s + δ) ↔ t ∈ Ici δ := by
        simp only [mem_Ici]; constructor <;> intro h <;> linarith
      dsimp only; by_cases ht : t ∈ Ici δ
      · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_add_cancel_left,
          Complex.ofReal_neg, div_neg]
      · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
    have hint_shift : IntegrableOn (fun t : ℝ ↦ u (s - t) / (t : ℂ)) (Ici δ) := by
      have hmp := (Measure.measurePreserving_sub_left volume s).integrableOn_comp_preimage
        (Homeomorph.subLeft s).measurableEmbedding (s := Iic (s - δ))
        (f := fun s' : ℝ ↦ u s' / ((s - s' : ℝ) : ℂ))
      have hpre : (fun t : ℝ ↦ s - t) ⁻¹' Iic (s - δ) = Ici δ := by
        ext t; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
      rw [hpre] at hmp
      refine (hmp.mpr (integrableOn_cauchy_of_inv_decay hu.continuous hC0 hCu s hδ
        measurableSet_Iic fun _ hx ↦ hset ▸ Or.inl hx)).congr_fun (fun t _ ↦ ?_) measurableSet_Ici
      dsimp only [Function.comp_def]
      rw [sub_sub_cancel]
    have hint_shift_add : IntegrableOn (fun t : ℝ ↦ -(u (s + t) / (t : ℂ))) (Ici δ) := by
      have hmp := (MeasureTheory.measurePreserving_add_left volume s).integrableOn_comp_preimage
        (Homeomorph.addLeft s).measurableEmbedding (s := Ici (s + δ))
        (f := fun s' : ℝ ↦ u s' / ((s - s' : ℝ) : ℂ))
      have hpre : (fun t : ℝ ↦ s + t) ⁻¹' Ici (s + δ) = Ici δ := by
        ext t; simp only [mem_preimage, mem_Ici]; constructor <;> intro h <;> linarith
      rw [hpre] at hmp
      refine (hmp.mpr (integrableOn_cauchy_of_inv_decay hu.continuous hC0 hCu s hδ
        measurableSet_Ici fun _ hx ↦ hset ▸ Or.inr hx)).congr_fun (fun t _ ↦ ?_) measurableSet_Ici
      dsimp only [Function.comp_def]
      rw [sub_add_cancel_left, Complex.ofReal_neg, div_neg]
    rw [hL, hR, ← integral_add hint_shift hint_shift_add]
    exact setIntegral_congr_fun measurableSet_Ici fun _ _ ↦ by ring
  let q : ℝ → ℂ := fun t ↦ (u (s - t) - u (s + t)) / (t : ℂ)
  have hq : IntegrableOn q (Ioi (0 : ℝ)) := integrableOn_folded_Ioi_of_inv_decay hu hC0 hCu s
  have hlim : Tendsto (fun δ : ℝ ↦ ∫ t in Ioi (0 : ℝ), (Ici δ).indicator q t)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), q t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖q t‖)
      (Eventually.of_forall fun _ ↦ hq.aestronglyMeasurable.indicator measurableSet_Ici)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      hq.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
    exact (indicator_of_mem hδ.2.le q).symm
  have htend : Tendsto
      (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ s' in {s' : ℝ | δ ≤ |s - s'|}, u s' / ((s - s' : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), q t)) := by
    refine (hlim.const_mul (Real.pi : ℂ)⁻¹).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr hδ),
      htrunc δ hδ]
  exact htend.limUnder_eq

end CaputoDecay

end Papers.arxiv_2305_04251
