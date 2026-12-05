module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Nonergodic Brownian
   oscillator: High-frequency response", arXiv:2304.07371 (v1),
   https://arxiv.org/abs/2304.07371, DOI: https://doi.org/10.1103/PhysRevE.107.044107. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07371.GreenRegularity
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier

import PaperLib.Analysis.LaplaceTransform.DampedTrigonometric
import PaperLib.Analysis.LaplaceTransform.RealUniqueness
import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace Transforms of the Memory Kernel, Green's Function, and Response

Formalizes the Section 2 Laplace-transform identities from Alex V. Plyukhin,
*"Nonergodic Brownian oscillator: High-frequency response"*, `arXiv:2304.07371v1`
(Phys. Rev. E 107, 044107, 2023), lines 164–283:

- Laplace transform of the dissipation kernel $\int_0^\infty e^{-su} K(u)\,du = \tilde K(s)$
  (Eq. (2)).
- Laplace transform of the Green's function $\int_0^\infty e^{-su} G(u)\,du = \tilde G(s)$
  (Eq. (9)) and $L^1(0, \infty)$ exponential integrability of $e^{-su} G(u)$.
- Laplace transform of the sinusoidal driving force $\tilde F_{\mathrm{ex}}(s)$ (Eq. (6))
  and of the averaged displacement $\tilde q(s) = \frac{1}{m}\tilde G(s)\tilde F_{\mathrm{ex}}(s)$
  (Eq. (5)).

## Main declarations

- `Papers.arxiv_2304_07371.kernelLaplace_eq_integral`
- `Papers.arxiv_2304_07371.integrableOn_exp_neg_mul_greenFn`
- `Papers.arxiv_2304_07371.greenLaplace_eq_integral`
- `Papers.arxiv_2304_07371.realLaplaceTransform_drive`
- `Papers.arxiv_2304_07371.realLaplaceTransform_avgDisplacement`

## Source correspondence

From `paper.tex` (`arXiv:2304.07371v1`, lines 164–283):
- Eq. (2): `kernelLaplace_eq_integral`.
- Eq. (9): `integrableOn_exp_neg_mul_greenFn`, `greenLaplace_eq_integral`.
- Eq. (6): `realLaplaceTransform_drive`.
- Eq. (5): `realLaplaceTransform_avgDisplacement`.

## Formalization Notes

None in Section 2 (`paper.tex:164-283`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2304_07371

private lemma integral_Ioi_one_div_sq_mul_sq_add_sq {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    IntegrableOn (fun t : ℝ ↦ (c ^ 2 * t ^ 2 + d ^ 2)⁻¹) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (c ^ 2 * t ^ 2 + d ^ 2)⁻¹ = Real.pi / (2 * c * d) := by
  let F : ℝ → ℝ := fun t ↦ (c * d)⁻¹ * Real.arctan (c * t / d)
  have hdF : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F ((c ^ 2 * t ^ 2 + d ^ 2)⁻¹) t := by
    intro t _
    refine (((((hasDerivAt_id' t).const_mul c).div_const d).arctan).const_mul (c * d)⁻¹).congr_deriv
      ?_
    field_simp [hc.ne', hd.ne']; ring
  have hlim : Tendsto F atTop (𝓝 (Real.pi / (2 * c * d))) := by
    rw [show Real.pi / (2 * c * d) = (c * d)⁻¹ * (Real.pi / 2) by field_simp [hc.ne', hd.ne']]
    exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_id.const_mul_atTop hc).atTop_div_const hd)).const_mul (c * d)⁻¹
  have hint_int := integrableOn_Ioi_deriv_of_nonneg' hdF
    (fun t _ ↦ inv_nonneg.mpr (by positivity)) hlim
  exact ⟨hint_int,
    by simpa [F, div_eq_mul_inv] using integral_Ioi_of_hasDerivAt_of_tendsto' hdF hint_int hlim⟩

private lemma integral_Ioo_zero_one_eq_Ioi {f : ℝ → ℝ} (_hf : Measurable f) :
    ∫ x in Ioo (0 : ℝ) 1, f x =
      ∫ t in Ioi (0 : ℝ), f (t / Real.sqrt (1 + t ^ 2)) * (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) := by
  let φ : ℝ → ℝ := fun t ↦ t / Real.sqrt (1 + t ^ 2)
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x; simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    refine ⟨fun ⟨t, ht0, htx⟩ ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
    · have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      refine ⟨htx ▸ div_pos ht0 hs, ?_⟩
      rw [← htx, div_lt_one hs]
      exact (Real.le_sqrt_of_sq_le le_rfl).trans_lt (Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith))
    · have h1x : 0 < 1 - x ^ 2 := by nlinarith
      refine ⟨x / Real.sqrt (1 - x ^ 2), div_pos hx0 (Real.sqrt_pos.mpr h1x), ?_⟩
      have ht_sq : 1 + (x / Real.sqrt (1 - x ^ 2)) ^ 2 = (1 - x ^ 2)⁻¹ := by
        rw [div_pow, Real.sq_sqrt h1x.le]; field_simp [h1x.ne']; ring
      rw [ht_sq, Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr h1x).ne']
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ heq; dsimp [φ] at heq
    have ht₁' : 0 < t₁ := ht₁; have ht₂' : 0 < t₂ := ht₂
    have hs1 : 0 < Real.sqrt (1 + t₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < Real.sqrt (1 + t₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h1 : t₁ * Real.sqrt (1 + t₂ ^ 2) = t₂ * Real.sqrt (1 + t₁ ^ 2) := by
      rwa [div_eq_div_iff hs1.ne' hs2.ne'] at heq
    have h2 := congrArg (fun z : ℝ ↦ z ^ 2) h1
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
    nlinarith [sq_nonneg (t₁ - t₂), show (0 : ℝ) < t₁ + t₂ by linarith]
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt φ ((1 + t ^ 2) ^ (-(3 / 2 : ℝ))) (Ioi 0) t := by
    intro t _
    have hp : 0 < 1 + t ^ 2 := by positivity
    have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hp
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 + u ^ 2))
        ((2 * t) * (1 / 2 : ℝ) * (1 + t ^ 2) ^ ((1 / 2 : ℝ) - 1)) t := by
      simpa only [Real.sqrt_eq_rpow] using hd1.rpow_const (Or.inl hp.ne')
    refine (((hasDerivAt_id' t).div hd_sq hs.ne').congr_deriv ?_).hasDerivWithinAt
    rw [show (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) = ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))⁻¹ by
      rw [show -(3 / 2 : ℝ) = -(1 + 1 / 2) by ring, Real.rpow_neg hp.le,
        Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow],
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hp.le
    field_simp [hs.ne', hp.ne']; nlinarith [hsq]
  rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv
    hφ_inj f]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [smul_eq_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), mul_comm]

private lemma integral_Ioi_exp_neg_mul_dissipationKernel {ω₀ s : ℝ} (hω₀ : 0 < ω₀) (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * dissipationKernel ω₀ u = kernelLaplace ω₀ s := by
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-s * p.1) * (Real.sqrt (1 - p.2 ^ 2) * Real.cos (p.2 * ω₀ * p.1)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_prod
      (((by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)).intervalIntegrable
        (μ := volume) 0 1).1.mono_set Ioo_subset_Ioc_self)).mono'
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Real.exp (-s * p.1) *
          (Real.sqrt (1 - p.2 ^ 2) * Real.cos (p.2 * ω₀ * p.1))).aestronglyMeasurable)
      ?_
    refine Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)) (Real.exp_pos _).le
  have hfun : ∀ u : ℝ, Real.exp (-s * u) * dissipationKernel ω₀ u =
      ω₀ ^ 2 / Real.pi * ∫ x in Ioo (0 : ℝ) 1,
        Real.exp (-s * u) * (Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * u)) := by
    intro u; rw [dissipationKernel_eq_poisson, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← mul_assoc, mul_comm (Real.exp (-s * u)), mul_assoc,
      ← integral_const_mul]
  simp_rw [hfun]
  rw [integral_const_mul, MeasureTheory.integral_integral_swap hprod_int]
  have hswap :
      ∫ x in Ioo (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ),
          Real.exp (-s * u) * (Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * u)) =
        ∫ x in Ioo (0 : ℝ) 1, Real.sqrt (1 - x ^ 2) * (s / (s ^ 2 + (x * ω₀) ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [show (∫ u in Ioi (0 : ℝ),
        Real.exp (-s * u) * (Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * u))) =
        Real.sqrt (1 - x ^ 2) * ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * Real.cos (x * ω₀ * u) by
      rw [← integral_const_mul]; congr 1; ext u; ring,
      Real.integral_Ioi_exp_neg_mul_cos hs (x * ω₀)]
  rw [hswap, integral_Ioo_zero_one_eq_Ioi (by fun_prop)]
  have hsub :
      ∫ t in Ioi (0 : ℝ),
        Real.sqrt (1 - (t / Real.sqrt (1 + t ^ 2)) ^ 2) *
          (s / (s ^ 2 + (t / Real.sqrt (1 + t ^ 2) * ω₀) ^ 2)) *
          (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) =
      s / ω₀ ^ 2 * ∫ t in Ioi (0 : ℝ),
        ((s ^ 2 + ω₀ ^ 2) * ((s ^ 2 + ω₀ ^ 2) * t ^ 2 + s ^ 2)⁻¹ - (1 ^ 2 * t ^ 2 + 1 ^ 2)⁻¹) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hp : 0 < 1 + t ^ 2 := by positivity
    have hs1 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hp
    have hsq1 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hp.le
    have hrt : Real.sqrt (1 - (t / Real.sqrt (1 + t ^ 2)) ^ 2) = (Real.sqrt (1 + t ^ 2))⁻¹ := by
      rw [show 1 - (t / Real.sqrt (1 + t ^ 2)) ^ 2 = (1 + t ^ 2)⁻¹ by
        rw [div_pow, hsq1]; field_simp [hp.ne']; ring, Real.sqrt_inv]
    have hpow :
        (Real.sqrt (1 + t ^ 2))⁻¹ * (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + t ^ 2) ^ (-2 : ℤ) := by
      rw [show -(3 / 2 : ℝ) = -(1 + 1 / 2) by ring, Real.rpow_neg hp.le,
        Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow, zpow_neg]
      field_simp [hp.ne', hs1.ne']; nlinarith [hsq1]
    rw [hrt, mul_right_comm, hpow, show s ^ 2 + (t / Real.sqrt (1 + t ^ 2) * ω₀) ^ 2 =
        ((s ^ 2 + ω₀ ^ 2) * t ^ 2 + s ^ 2) / (1 + t ^ 2) by
      rw [mul_pow, div_pow, hsq1]; field_simp [hp.ne']; ring, zpow_neg]
    have hq1 : 0 < ((s ^ 2 + ω₀ ^ 2) * t ^ 2 + s ^ 2) := by positivity
    field_simp [hp.ne', hq1.ne', hω₀.ne']; ring
  rw [hsub]
  obtain ⟨hintA_int, hintA⟩ := integral_Ioi_one_div_sq_mul_sq_add_sq
    (c := Real.sqrt (s ^ 2 + ω₀ ^ 2)) (d := s) (Real.sqrt_pos.mpr (by positivity)) hs
  obtain ⟨hintB_int, hintB⟩ := integral_Ioi_one_div_sq_mul_sq_add_sq (c := 1) (d := 1)
    zero_lt_one zero_lt_one
  have hsqA : Real.sqrt (s ^ 2 + ω₀ ^ 2) ^ 2 = s ^ 2 + ω₀ ^ 2 := Real.sq_sqrt (by positivity)
  rw [hsqA] at hintA hintA_int
  rw [integral_sub (hintA_int.const_mul _) hintB_int, integral_const_mul,
    hintA, hintB, kernelLaplace_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsr : Real.sqrt (s ^ 2 + ω₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hpi, hω₀.ne', hs.ne', hsr]; nlinarith [hsqA]

private lemma integral_Ioi_one_div_one_add_sq_sq :
    IntegrableOn (fun t : ℝ ↦ ((1 + t ^ 2) ^ 2)⁻¹) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ((1 + t ^ 2) ^ 2)⁻¹ = Real.pi / 4 := by
  let F : ℝ → ℝ := fun t ↦ t / (2 * (1 + t ^ 2)) + 1 / 2 * Real.arctan t
  have hdF : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (((1 + t ^ 2) ^ 2)⁻¹) t := by
    intro t _
    have hp : 0 < 1 + t ^ 2 := by positivity
    have hd1 : HasDerivAt (fun u : ℝ ↦ 2 * (1 + u ^ 2)) (4 * t) t := by
      simpa using (((hasDerivAt_pow 2 t).const_add 1).const_mul 2).congr_deriv (by ring)
    refine (((hasDerivAt_id' t).div hd1 (by positivity)).add
      ((hasDerivAt_id' t).arctan.const_mul (1 / 2))).congr_deriv ?_
    field_simp [hp.ne']; ring
  have hlim : Tendsto F atTop (𝓝 (Real.pi / 4)) := by
    have h1 : Tendsto (fun t : ℝ ↦ t / (2 * (1 + t ^ 2))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using (tendsto_inv_atTop_zero.comp tendsto_id).const_mul (1 / 2 : ℝ)))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht,
        abs_of_pos (by positivity : 0 < 2 * (1 + t ^ 2)), div_le_iff₀ (by positivity)]
      have hsq : 0 ≤ t ^ 2 := sq_nonneg t
      have hle_step : t⁻¹ * t ^ 2 ≤ t⁻¹ * (1 + t ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.le)
      calc t = t⁻¹ * t ^ 2 := by rw [sq, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
        _ ≤ 2⁻¹ * t⁻¹ * (2 * (1 + t ^ 2)) := by
            have heq : 2⁻¹ * t⁻¹ * (2 * (1 + t ^ 2)) = t⁻¹ * (1 + t ^ 2) := by ring
            linarith
    have h2 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.arctan t) atTop (𝓝 (Real.pi / 4)) := by
      rw [show Real.pi / 4 = 1 / 2 * (Real.pi / 2) by ring]
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (1 / 2)
    simpa [F] using h1.add h2
  have hint_int := integrableOn_Ioi_deriv_of_nonneg' hdF
    (fun t _ ↦ inv_nonneg.mpr (by positivity)) hlim
  exact ⟨hint_int, by simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hdF hint_int hlim⟩

private lemma ring_sq_cancel {r A : ℝ} (hr : r ^ 2 = A) : r ^ 3 = r * A ∧ r ^ 4 = A ^ 2 :=
  ⟨by linear_combination r * hr, by linear_combination (r ^ 2 + A) * hr⟩

private lemma ergodicLaplace_eval {ω₀ l σ : ℝ} (hω₀ : 0 < ω₀) (hl : 0 < l) (hσ : 0 < σ)
    (hq : (4 * l ^ 2 - 1) * σ ^ 2 + 4 * l ^ 4 ≠ 0) :
    4 / Real.pi * (1 / ω₀ ^ 2) * ∫ t in Ioi (0 : ℝ),
        t ^ 2 / ((1 + t ^ 2) * ((σ ^ 2 + 1) * t ^ 2 + σ ^ 2) *
          ((1 - 2 * l ^ 2) ^ 2 * t ^ 2 + (2 * l ^ 2) ^ 2)) =
      if 2 * l ^ 2 ≤ 1 then
        2 / (ω₀ ^ 2 * (σ ^ 2 + σ * Real.sqrt (σ ^ 2 + 1) + 2 * l ^ 2))
      else
        2 / (ω₀ ^ 2 * (σ ^ 2 + σ * Real.sqrt (σ ^ 2 + 1) + 2 * l ^ 2)) -
          (8 * l ^ 2 - 4) / (ω₀ * (4 * l ^ 2 - 1) ^ ((3 : ℝ) / 2)) *
            (2 * l ^ 2 / Real.sqrt (4 * l ^ 2 - 1) * ω₀) /
            ((σ * ω₀) ^ 2 + (2 * l ^ 2 / Real.sqrt (4 * l ^ 2 - 1) * ω₀) ^ 2) := by
  obtain ⟨hint1_int, hint1⟩ := integral_Ioi_one_div_sq_mul_sq_add_sq (c := 1) (d := 1)
    zero_lt_one zero_lt_one
  obtain ⟨hint2_int, hint2⟩ := integral_Ioi_one_div_sq_mul_sq_add_sq
    (c := Real.sqrt (σ ^ 2 + 1)) (d := σ) (Real.sqrt_pos.mpr (by positivity)) hσ
  have hsq2 : Real.sqrt (σ ^ 2 + 1) ^ 2 = σ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  obtain ⟨hsq2_3, hsq2_4⟩ := ring_sq_cancel hsq2
  rw [hsq2] at hint2 hint2_int
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsr : Real.sqrt (σ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  by_cases hcrit : 2 * l ^ 2 = 1
  · have hle : 2 * l ^ 2 ≤ 1 := hcrit.le
    simp only [hle, ↓reduceIte]
    have hpf : ∀ t : ℝ,
        t ^ 2 / ((1 + t ^ 2) * ((σ ^ 2 + 1) * t ^ 2 + σ ^ 2) *
          ((1 - 2 * l ^ 2) ^ 2 * t ^ 2 + (2 * l ^ 2) ^ 2)) =
        (1 ^ 2 * t ^ 2 + 1 ^ 2)⁻¹ - σ ^ 2 * ((σ ^ 2 + 1) * t ^ 2 + σ ^ 2)⁻¹ := by
      intro t
      have hp : 0 < 1 + t ^ 2 := by positivity
      have hq1 : 0 < (σ ^ 2 + 1) * t ^ 2 + σ ^ 2 := by positivity
      rw [hcrit]; norm_num; field_simp [hp.ne', hq1.ne']; ring
    simp_rw [hpf]
    rw [integral_sub hint1_int (hint2_int.const_mul _), integral_const_mul, hint1, hint2, hcrit]
    generalize hr₁ : Real.sqrt (σ ^ 2 + 1) = r₁ at hsq2 hsr ⊢
    have hden : σ * (σ + r₁) + 1 ≠ 0 := by
      have : 0 < r₁ := hr₁ ▸ Real.sqrt_pos.mpr (by positivity); positivity
    field_simp [hpi, hω₀.ne', hσ.ne', hsr, hden]
    linear_combination 4 * σ * hsq2
  · by_cases hhalf : 4 * l ^ 2 = 1
    · have hle : 2 * l ^ 2 ≤ 1 := by linarith
      simp only [hle, ↓reduceIte]
      obtain ⟨hint4_int, hint4⟩ := integral_Ioi_one_div_one_add_sq_sq
      have hpf : ∀ t : ℝ,
          t ^ 2 / ((1 + t ^ 2) * ((σ ^ 2 + 1) * t ^ 2 + σ ^ 2) *
            ((1 - 2 * l ^ 2) ^ 2 * t ^ 2 + (2 * l ^ 2) ^ 2)) =
          4 * ((1 + t ^ 2) ^ 2)⁻¹ + 4 * σ ^ 2 * (1 ^ 2 * t ^ 2 + 1 ^ 2)⁻¹ -
            4 * σ ^ 2 * (σ ^ 2 + 1) * ((σ ^ 2 + 1) * t ^ 2 + σ ^ 2)⁻¹ := by
        intro t
        have hp : 0 < 1 + t ^ 2 := by positivity
        have hq1 : 0 < (σ ^ 2 + 1) * t ^ 2 + σ ^ 2 := by positivity
        have hl2 : l ^ 2 = 1 / 4 := by linarith
        rw [hl2]; norm_num; field_simp [hp.ne', hq1.ne']; ring
      simp_rw [hpf]
      rw [integral_sub, integral_add (hint4_int.const_mul _) (hint1_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hint4, hint1, hint2]
      · have hl2 : l ^ 2 = 1 / 4 := by linarith
        rw [hl2]
        generalize hr₁ : Real.sqrt (σ ^ 2 + 1) = r₁ at hsq2 hsq2_3 hsq2_4 hsr ⊢
        have hden : 4 * σ * (σ + r₁) + 2 ≠ 0 := by
          have : 0 < r₁ := hr₁ ▸ Real.sqrt_pos.mpr (by positivity); positivity
        field_simp [hpi, hω₀.ne', hσ.ne', hsr, hden]
        ring_nf; simp only [hsq2]; ring
      · exact (hint4_int.const_mul _).add (hint1_int.const_mul _)
      · exact hint2_int.const_mul _
    · let a : ℝ := |1 - 2 * l ^ 2|
      let b : ℝ := 2 * l ^ 2
      have ha : 0 < a := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hcrit))
      have hb : 0 < b := by dsimp [b]; positivity
      have ha_sq : a ^ 2 = (1 - 2 * l ^ 2) ^ 2 := sq_abs _
      have h4l_ne : 4 * l ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hhalf
      obtain ⟨hint3_int, hint3⟩ := integral_Ioi_one_div_sq_mul_sq_add_sq (c := a) (d := b) ha hb
      let D : ℝ := (4 * l ^ 2 - 1) * ((4 * l ^ 2 - 1) * σ ^ 2 + 4 * l ^ 4)
      have hD : D ≠ 0 := mul_ne_zero h4l_ne hq
      have hpf : ∀ t : ℝ,
          t ^ 2 / ((1 + t ^ 2) * ((σ ^ 2 + 1) * t ^ 2 + σ ^ 2) *
            ((1 - 2 * l ^ 2) ^ 2 * t ^ 2 + (2 * l ^ 2) ^ 2)) =
          (((4 * l ^ 2 - 1) * σ ^ 2 + 4 * l ^ 4) / D) * (1 ^ 2 * t ^ 2 + 1 ^ 2)⁻¹ -
            ((σ ^ 2 * (σ ^ 2 + 1) * (4 * l ^ 2 - 1)) / D) * ((σ ^ 2 + 1) * t ^ 2 + σ ^ 2)⁻¹ -
            (a ^ 2 * b ^ 2 / D) * (a ^ 2 * t ^ 2 + b ^ 2)⁻¹ := by
        intro t
        have hp : 0 < 1 + t ^ 2 := by positivity
        have hq1 : 0 < (σ ^ 2 + 1) * t ^ 2 + σ ^ 2 := by positivity
        have hq2 : 0 < a ^ 2 * t ^ 2 + b ^ 2 := by positivity
        rw [← ha_sq]
        change t ^ 2 / ((1 + t ^ 2) * ((σ ^ 2 + 1) * t ^ 2 + σ ^ 2) * (a ^ 2 * t ^ 2 + b ^ 2)) = _
        field_simp [hp.ne', hq1.ne', hq2.ne', hD]
        dsimp [D, b]; rw [ha_sq]; ring
      simp_rw [hpf]
      rw [integral_sub, integral_sub (hint1_int.const_mul _) (hint2_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hint1, hint2, hint3]
      · by_cases hle : 2 * l ^ 2 ≤ 1
        · simp only [hle, ↓reduceIte]
          rw [show a = 1 - 2 * l ^ 2 from abs_of_nonneg (by linarith)]
          dsimp [D, b]
          generalize hr₁ : Real.sqrt (σ ^ 2 + 1) = r₁ at hsq2 hsq2_3 hsq2_4 hsr ⊢
          have hr₁_pos : 0 < r₁ := hr₁ ▸ Real.sqrt_pos.mpr (by positivity)
          have hr₁_add : r₁ + σ ≠ 0 := by positivity
          have hden_pos : σ ^ 2 + σ * r₁ + 2 * l ^ 2 ≠ 0 := by positivity
          field_simp [hpi, hω₀.ne', hσ.ne', hsr, hr₁_add, ha.ne', h4l_ne, hq, hden_pos]
          ring_nf
          simp only [hsq2]
          ring
        · simp only [hle, ↓reduceIte]; push Not at hle
          rw [show a = 2 * l ^ 2 - 1 by dsimp [a]; rw [abs_of_neg (by linarith)]; ring]
          have hbase : 0 < 4 * l ^ 2 - 1 := by linarith
          have hsr_l : Real.sqrt (4 * l ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hbase).ne'
          have hsq_l : Real.sqrt (4 * l ^ 2 - 1) ^ 2 = 4 * l ^ 2 - 1 := Real.sq_sqrt hbase.le
          rw [show (4 * l ^ 2 - 1) ^ ((3 : ℝ) / 2) = (4 * l ^ 2 - 1) * Real.sqrt (4 * l ^ 2 - 1) by
            rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hbase, Real.rpow_one,
              ← Real.sqrt_eq_rpow]]
          dsimp [D, b]
          generalize hr₁ : Real.sqrt (σ ^ 2 + 1) = r₁ at hsq2 hsq2_3 hsq2_4 hsr ⊢
          generalize hr₂ : Real.sqrt (4 * l ^ 2 - 1) = r₂ at hsq_l hsr_l ⊢
          have hterm2 :
              (8 * l ^ 2 - 4) / (ω₀ * ((4 * l ^ 2 - 1) * r₂)) * (2 * l ^ 2 / r₂ * ω₀) /
                ((σ * ω₀) ^ 2 + (2 * l ^ 2 / r₂ * ω₀) ^ 2) =
              (8 * l ^ 2 - 4) * (2 * l ^ 2) /
                (ω₀ ^ 2 * (4 * l ^ 2 - 1) * ((4 * l ^ 2 - 1) * σ ^ 2 + 4 * l ^ 4)) := by
            have h4l_ne' : l ^ 2 * 4 - 1 ≠ 0 := by linarith
            have hq' : l ^ 2 * σ ^ 2 * 4 + l ^ 4 * 4 - σ ^ 2 ≠ 0 := by
              convert hq using 1; ring
            have hnum_cancel : (8 * l ^ 2 - 4) / (ω₀ * ((4 * l ^ 2 - 1) * r₂)) *
                (2 * l ^ 2 / r₂ * ω₀) = (8 * l ^ 2 - 4) * (2 * l ^ 2) /
                ((4 * l ^ 2 - 1) * r₂ ^ 2) := by
              field_simp [hω₀.ne', h4l_ne, hsr_l]
            have hden_cancel : (σ * ω₀) ^ 2 + (2 * l ^ 2 / r₂ * ω₀) ^ 2 =
                ω₀ ^ 2 * ((4 * l ^ 2 - 1) * σ ^ 2 + 4 * l ^ 4) / (4 * l ^ 2 - 1) := by
              rw [mul_pow, mul_pow, div_pow, hsq_l]; field_simp [h4l_ne, h4l_ne']; ring
            rw [hnum_cancel, hsq_l, hden_cancel]
            field_simp [hω₀.ne', h4l_ne, h4l_ne', hq, hq']
          rw [hterm2]
          have hr₁_pos : 0 < r₁ := hr₁ ▸ Real.sqrt_pos.mpr (by positivity)
          have hr₁_add : r₁ + σ ≠ 0 := by positivity
          have hden_pos : σ ^ 2 + σ * r₁ + 2 * l ^ 2 ≠ 0 := by positivity
          field_simp [hpi, hω₀.ne', hσ.ne', hsr, hr₁_add, ha.ne', h4l_ne, hq, hden_pos]
          ring_nf
          simp only [hsq2]
          ring
      · exact (hint1_int.const_mul _).sub (hint2_int.const_mul _)
      · exact hint3_int.const_mul _

private lemma integral_Ioi_exp_neg_mul_greenFn {ω₀ ω s : ℝ}
    (hω₀ : 0 < ω₀) (hω : 0 < ω) (hs : 0 < s)
    (hq : (4 * (ω / ω₀) ^ 2 - 1) * (s / ω₀) ^ 2 + 4 * (ω / ω₀) ^ 4 ≠ 0) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * greenFn ω₀ ω u = greenLaplace ω₀ ω s := by
  let w : ℝ → ℝ := fun x : ℝ ↦
    x * Real.sqrt (1 - x ^ 2) / ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4)
  have hw : IntegrableOn w (Ioo 0 1) := integrableOn_ergodicIntegrand hω₀ hω
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-s * p.1) * (Real.sin (p.2 * ω₀ * p.1) * w p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_prod hw).mono'
      ((AEStronglyMeasurable.mul
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Real.exp (-s * p.1) * Real.sin (p.2 * ω₀ * p.1)).aestronglyMeasurable)
        hw.aestronglyMeasurable.comp_snd).congr
        (Eventually.of_forall fun p ↦ by simp [mul_assoc])) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have hw_nn : 0 ≤ w p.2 := by
      dsimp [w]
      have hx1 : 0 < 1 - p.2 ^ 2 := by nlinarith [hp.2.1, hp.2.2]
      have hden : 0 < (1 - 4 * (ω / ω₀) ^ 2) * p.2 ^ 2 + 4 * (ω / ω₀) ^ 4 := by
        have hid : (1 - 4 * (ω / ω₀) ^ 2) * p.2 ^ 2 + 4 * (ω / ω₀) ^ 4 =
            (2 * (ω / ω₀) ^ 2 - p.2 ^ 2) ^ 2 + p.2 ^ 2 * (1 - p.2 ^ 2) := by ring
        rw [hid]; nlinarith [sq_nonneg (2 * (ω / ω₀) ^ 2 - p.2 ^ 2), sq_pos_of_pos hp.2.1]
      exact div_nonneg (mul_nonneg hp.2.1.le (Real.sqrt_nonneg _)) hden.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-s * p.1)),
      abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hw_nn (Real.abs_sin_le_one _)) (Real.exp_pos _).le
  have hfun : ∀ u : ℝ, Real.exp (-s * u) * ergodicGreen ω₀ ω u =
      4 / (Real.pi * ω₀) * ∫ x in Ioo (0 : ℝ) 1,
        Real.exp (-s * u) * (Real.sin (x * ω₀ * u) * w x) := by
    intro u; rw [ergodicGreen_def, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← mul_assoc, mul_comm (Real.exp (-s * u)), mul_assoc,
      ← integral_const_mul]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by dsimp [w]; ring
  have herg_lap :
      ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * ergodicGreen ω₀ ω u =
        if ω ≤ criticalFreq ω₀ then greenLaplace ω₀ ω s
        else greenLaplace ω₀ ω s -
          locModeAmp ω₀ ω * locModeFreq ω₀ ω / (s ^ 2 + (locModeFreq ω₀ ω) ^ 2) := by
    simp_rw [hfun]
    rw [integral_const_mul, MeasureTheory.integral_integral_swap hprod_int]
    have hswap :
        ∫ x in Ioo (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ),
            Real.exp (-s * u) * (Real.sin (x * ω₀ * u) * w x) =
          ω₀ * ∫ x in Ioo (0 : ℝ) 1, x * w x / (s ^ 2 + (x * ω₀) ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [show (∫ u in Ioi (0 : ℝ),
          Real.exp (-s * u) * (Real.sin (x * ω₀ * u) * w x)) =
          w x * ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * Real.sin (x * ω₀ * u) by
        rw [← integral_const_mul]; congr 1; ext u; ring,
        Real.integral_Ioi_exp_neg_mul_sin hs (x * ω₀)]; ring
    rw [hswap, show 4 / (Real.pi * ω₀) * (ω₀ * ∫ x in Ioo (0 : ℝ) 1,
        x * w x / (s ^ 2 + (x * ω₀) ^ 2)) =
        4 / Real.pi * ∫ x in Ioo (0 : ℝ) 1, x * w x / (s ^ 2 + (x * ω₀) ^ 2) by
      field_simp [hω₀.ne', Real.pi_ne_zero],
      integral_Ioo_zero_one_eq_Ioi (by dsimp [w]; fun_prop)]
    have hsub :
        ∫ t in Ioi (0 : ℝ),
          (t / Real.sqrt (1 + t ^ 2)) * w (t / Real.sqrt (1 + t ^ 2)) /
            (s ^ 2 + (t / Real.sqrt (1 + t ^ 2) * ω₀) ^ 2) * (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) =
        1 / ω₀ ^ 2 * ∫ t in Ioi (0 : ℝ),
          t ^ 2 / ((1 + t ^ 2) * (((s / ω₀) ^ 2 + 1) * t ^ 2 + (s / ω₀) ^ 2) *
            ((1 - 2 * (ω / ω₀) ^ 2) ^ 2 * t ^ 2 + (2 * (ω / ω₀) ^ 2) ^ 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hp : 0 < 1 + t ^ 2 := by positivity
      have hs1 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hp
      have hsq1 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hp.le
      have hrt : Real.sqrt (1 - (t / Real.sqrt (1 + t ^ 2)) ^ 2) = (Real.sqrt (1 + t ^ 2))⁻¹ := by
        rw [show 1 - (t / Real.sqrt (1 + t ^ 2)) ^ 2 = (1 + t ^ 2)⁻¹ by
          rw [div_pow, hsq1]; field_simp [hp.ne']; ring, Real.sqrt_inv]
      have hpow :
          (Real.sqrt (1 + t ^ 2))⁻¹ * (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + t ^ 2) ^ (-2 : ℤ) := by
        rw [show -(3 / 2 : ℝ) = -(1 + 1 / 2) by ring, Real.rpow_neg hp.le,
          Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow, zpow_neg]
        field_simp [hp.ne', hs1.ne']; nlinarith [hsq1]
      dsimp [w]; rw [hrt]
      rw [show (1 - 4 * (ω / ω₀) ^ 2) * (t / Real.sqrt (1 + t ^ 2)) ^ 2 + 4 * (ω / ω₀) ^ 4 =
          ((1 - 2 * (ω / ω₀) ^ 2) ^ 2 * t ^ 2 + (2 * (ω / ω₀) ^ 2) ^ 2) / (1 + t ^ 2) by
        rw [div_pow t, hsq1]; field_simp [hp.ne']; ring,
        show s ^ 2 + (t / Real.sqrt (1 + t ^ 2) * ω₀) ^ 2 =
          ω₀ ^ 2 * (((s / ω₀) ^ 2 + 1) * t ^ 2 + (s / ω₀) ^ 2) / (1 + t ^ 2) by
        rw [mul_pow, div_pow t, hsq1]; field_simp [hp.ne', hω₀.ne']; ring]
      have hq1 : 0 < ((s / ω₀) ^ 2 + 1) * t ^ 2 + (s / ω₀) ^ 2 := by positivity
      have hq2 : 0 < (1 - 2 * (ω / ω₀) ^ 2) ^ 2 * t ^ 2 + (2 * (ω / ω₀) ^ 2) ^ 2 := by
        have hl4 : 0 < 4 * (ω / ω₀) ^ 4 := by positivity
        nlinarith [sq_nonneg ((1 - 2 * (ω / ω₀) ^ 2) * t)]
      calc t / Real.sqrt (1 + t ^ 2) *
            (t / Real.sqrt (1 + t ^ 2) * (Real.sqrt (1 + t ^ 2))⁻¹ /
              (((1 - 2 * (ω / ω₀) ^ 2) ^ 2 * t ^ 2 + (2 * (ω / ω₀) ^ 2) ^ 2) / (1 + t ^ 2))) /
            (ω₀ ^ 2 * (((s / ω₀) ^ 2 + 1) * t ^ 2 + (s / ω₀) ^ 2) / (1 + t ^ 2)) *
            (1 + t ^ 2) ^ (-(3 / 2 : ℝ))
          = t ^ 2 / (((1 - 2 * (ω / ω₀) ^ 2) ^ 2 * t ^ 2 + (2 * (ω / ω₀) ^ 2) ^ 2) / (1 + t ^ 2)) /
              (ω₀ ^ 2 * (((s / ω₀) ^ 2 + 1) * t ^ 2 + (s / ω₀) ^ 2) / (1 + t ^ 2)) *
              ((Real.sqrt (1 + t ^ 2))⁻¹ * (1 + t ^ 2) ^ (-(3 / 2 : ℝ))) /
              (Real.sqrt (1 + t ^ 2) ^ 2) := by ring
        _ = 1 / ω₀ ^ 2 * (t ^ 2 / ((1 + t ^ 2) * (((s / ω₀) ^ 2 + 1) * t ^ 2 + (s / ω₀) ^ 2) *
              ((1 - 2 * (ω / ω₀) ^ 2) ^ 2 * t ^ 2 + (2 * (ω / ω₀) ^ 2) ^ 2))) := by
            rw [hpow, hsq1, zpow_neg]; field_simp [hp.ne', hq1.ne', hq2.ne', hω₀.ne']
    rw [hsub, ← mul_assoc, ergodicLaplace_eval hω₀ (div_pos hω hω₀) (div_pos hs hω₀) hq,
      greenLaplace_eq, locModeAmp_def, locModeFreq_def]
    have hsr2 : ω₀ * Real.sqrt ((s / ω₀) ^ 2 + 1) = Real.sqrt (s ^ 2 + ω₀ ^ 2) := by
      rw [show (s / ω₀) ^ 2 + 1 = (s ^ 2 + ω₀ ^ 2) / ω₀ ^ 2 by field_simp [hω₀.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_sq hω₀.le]; field_simp [hω₀.ne']
    have hden_eq : ω₀ ^ 2 * ((s / ω₀) ^ 2 + (s / ω₀) * Real.sqrt ((s / ω₀) ^ 2 + 1) +
        2 * (ω / ω₀) ^ 2) = s ^ 2 + s * Real.sqrt (s ^ 2 + ω₀ ^ 2) + 2 * ω ^ 2 := by
      calc ω₀ ^ 2 * ((s / ω₀) ^ 2 + (s / ω₀) * Real.sqrt ((s / ω₀) ^ 2 + 1) + 2 * (ω / ω₀) ^ 2)
          = s ^ 2 + s * (ω₀ * Real.sqrt ((s / ω₀) ^ 2 + 1)) + 2 * ω ^ 2 := by
            field_simp [hω₀.ne']
        _ = s ^ 2 + s * Real.sqrt (s ^ 2 + ω₀ ^ 2) + 2 * ω ^ 2 := by rw [hsr2]
    have hsω : s / ω₀ * ω₀ = s := div_mul_cancel₀ s hω₀.ne'
    by_cases hle : ω ≤ criticalFreq ω₀
    · have hl_le : 2 * (ω / ω₀) ^ 2 ≤ 1 := by
        have h1 := dimlessOscFreq_sq_le_half hω₀ hω.le hle; linarith
      simp only [hle, hl_le, ↓reduceIte, hden_eq]
    · push Not at hle
      have hl_gt : ¬2 * (ω / ω₀) ^ 2 ≤ 1 := by
        have h1 := half_lt_dimlessOscFreq_sq hω₀ hle; linarith
      simp only [not_le.mpr hle, hl_gt, ↓reduceIte, hden_eq, hsω]
  by_cases hle : ω ≤ criticalFreq ω₀
  · rw [show greenFn ω₀ ω = ergodicGreen ω₀ ω from funext (greenFn_eq_ergodicGreen hle),
      herg_lap, ite_eq_left hle]
  · push Not at hle
    simp_rw [fun u : ℝ ↦ show Real.exp (-s * u) * greenFn ω₀ ω u =
        Real.exp (-s * u) * ergodicGreen ω₀ ω u +
          locModeAmp ω₀ ω * (Real.exp (-s * u) * Real.sin (locModeFreq ω₀ ω * u)) by
      rw [greenFn_eq_ergodicGreen_add hle u]; ring]
    obtain ⟨M, _, hM⟩ := abs_ergodicGreen_le hω₀ hω
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * ergodicGreen ω₀ ω u) (Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul M).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (continuous_ergodicGreen hω₀ hω).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hM u) (Real.exp_pos _).le).trans_eq (mul_comm _ M)
    have h2 : IntegrableOn (fun u : ℝ ↦
        locModeAmp ω₀ ω * (Real.exp (-s * u) * Real.sin (locModeFreq ω₀ ω * u))) (Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul
        |locModeAmp ω₀ ω|).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)) (abs_nonneg _)
    rw [integral_add h1 h2, integral_const_mul, herg_lap, ite_eq_right (not_le.mpr hle),
      Real.integral_Ioi_exp_neg_mul_sin hs (locModeFreq ω₀ ω)]
    ring

/-- Laplace transform of the dissipation kernel (Eq. (2)):
$\int_0^\infty e^{-s u} K(u)\,du = \tilde K(s) = \frac{1}{2}(\sqrt{s^2 + \omega_0^2} - s)$
for $\omega_0 > 0$ and $s > 0$. -/
theorem kernelLaplace_eq_integral {ω₀ s : ℝ} (hω₀ : 0 < ω₀) (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * dissipationKernel ω₀ u = kernelLaplace ω₀ s :=
  integral_Ioi_exp_neg_mul_dissipationKernel hω₀ hs

/-- Exponential integrability of $u \mapsto e^{-su} G(u)$ on $(0, \infty)$ for $\omega_0 > 0$,
$\omega > 0$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_greenFn {ω₀ ω s : ℝ}
    (hω₀ : 0 < ω₀) (hω : 0 < ω) (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * greenFn ω₀ ω u) (Ioi 0) := by
  obtain ⟨hcd, M₂, _, _, _, hG_bdd⟩ := greenFn_contDiff_and_bounds hω₀ hω
  let B : ℝ → ℝ := fun u ↦
    |deriv (greenFn ω₀ ω) 0| * (u ^ 1 * Real.exp (-s * u)) +
      M₂ * (u ^ 2 * Real.exp (-s * u))
  have hB_int : IntegrableOn B (Ioi 0) :=
    ((LaplaceTransform.integrableOn_pow_mul_exp_neg hs 1).const_mul _).add
      ((LaplaceTransform.integrableOn_pow_mul_exp_neg hs 2).const_mul _)
  refine hB_int.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hcd.continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hGb : |greenFn ω₀ ω u| ≤ |deriv (greenFn ω₀ ω) 0| * u + M₂ * u ^ 2 := by
    simpa [abs_of_pos hu0] using hG_bdd u
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-s * u) * |greenFn ω₀ ω u|
      ≤ Real.exp (-s * u) * (|deriv (greenFn ω₀ ω) 0| * u + M₂ * u ^ 2) :=
        mul_le_mul_of_nonneg_left hGb (Real.exp_pos _).le
    _ = B u := by dsimp [B]; ring

/-- Laplace transform of the Green's function (Eq. (9)):
$\int_0^\infty e^{-s u} G(u)\,du = \tilde G(s) = \frac{1}{s^2 + s\tilde K(s) + \omega^2}$
for $\omega_0 > 0$, $\omega > 0$, and $s > 0$. -/
theorem greenLaplace_eq_integral {ω₀ ω s : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * greenFn ω₀ ω u = greenLaplace ω₀ ω s := by
  by_cases hq : (4 * (ω / ω₀) ^ 2 - 1) * (s / ω₀) ^ 2 + 4 * (ω / ω₀) ^ 4 ≠ 0
  · exact integral_Ioi_exp_neg_mul_greenFn hω₀ hω hs hq
  · push Not at hq
    obtain ⟨hcd, M₂, _, _, _, hG_bdd⟩ := greenFn_contDiff_and_bounds hω₀ hω
    let seq : ℕ → ℝ := fun n ↦ s + 1 / ((n : ℝ) + 1)
    have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ by dsimp [seq]; positivity
    have hseq_gt : ∀ n : ℕ, s < seq n := fun n ↦ by
      dsimp [seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hseq_tendsto : Tendsto seq atTop (𝓝 s) := by
      simpa [seq] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hq_n : ∀ n : ℕ, (4 * (ω / ω₀) ^ 2 - 1) * (seq n / ω₀) ^ 2 + 4 * (ω / ω₀) ^ 4 ≠ 0 := by
      intro n heq
      have hdiff : (4 * (ω / ω₀) ^ 2 - 1) * ((seq n / ω₀) ^ 2 - (s / ω₀) ^ 2) = 0 := by
        linear_combination heq - hq
      rcases mul_eq_zero.mp hdiff with h4 | hσ2
      · rw [h4, zero_mul, zero_add] at hq
        have hl : 0 < ω / ω₀ := div_pos hω hω₀
        linarith [show 0 < 4 * (ω / ω₀) ^ 4 by positivity]
      · have hgt : (s / ω₀) ^ 2 < (seq n / ω₀) ^ 2 := by gcongr; exact hseq_gt n
        linarith
    let B : ℝ → ℝ := fun u ↦
      |deriv (greenFn ω₀ ω) 0| * (u ^ 1 * Real.exp (-(s / 2) * u)) +
        M₂ * (u ^ 2 * Real.exp (-(s / 2) * u))
    have hB_int : IntegrableOn B (Ioi 0) :=
      ((LaplaceTransform.integrableOn_pow_mul_exp_neg (half_pos hs) 1).const_mul _).add
        ((LaplaceTransform.integrableOn_pow_mul_exp_neg (half_pos hs) 2).const_mul _)
    have hG_meas : AEStronglyMeasurable (greenFn ω₀ ω) (volume.restrict (Ioi 0)) :=
      hcd.continuous.aestronglyMeasurable
    have hlim_lhs : Tendsto
        (fun n : ℕ ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-seq n * u) * greenFn ω₀ ω u)
        atTop (𝓝 (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * greenFn ω₀ ω u)) := by
      refine tendsto_integral_filter_of_dominated_convergence B
        (Eventually.of_forall fun _ ↦
          (Continuous.aestronglyMeasurable (by fun_prop)).mul hG_meas)
        ?_ hB_int ?_
      · refine Eventually.of_forall fun n ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-seq n * u) ≤ Real.exp (-(s / 2) * u) :=
          Real.exp_le_exp.mpr (by nlinarith [hseq_gt n])
        have hGb : |greenFn ω₀ ω u| ≤ |deriv (greenFn ω₀ ω) 0| * u + M₂ * u ^ 2 := by
          simpa [abs_of_pos hu0] using hG_bdd u
        calc Real.exp (-seq n * u) * |greenFn ω₀ ω u|
            ≤ Real.exp (-(s / 2) * u) * (|deriv (greenFn ω₀ ω) 0| * u + M₂ * u ^ 2) :=
              mul_le_mul hexp hGb (abs_nonneg _) (Real.exp_pos _).le
          _ = B u := by dsimp [B]; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-seq n * u)) atTop (𝓝 (Real.exp (-s * u))) :=
          (Real.continuous_exp.tendsto _).comp ((Filter.Tendsto.neg hseq_tendsto).mul_const u)
        exact h0.mul_const (greenFn ω₀ ω u)
    have hlim_rhs : Tendsto (fun n : ℕ ↦ greenLaplace ω₀ ω (seq n))
        atTop (𝓝 (greenLaplace ω₀ ω s)) := by
      have hcont : ContinuousAt (greenLaplace ω₀ ω) s := by
        rw [show greenLaplace ω₀ ω = fun t : ℝ ↦
            2 / (t ^ 2 + t * Real.sqrt (t ^ 2 + ω₀ ^ 2) + 2 * ω ^ 2) from
          funext (greenLaplace_eq ω₀ ω)]
        refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
        have h1 : 0 < s ^ 2 := sq_pos_of_pos hs
        have h2 : 0 < s * Real.sqrt (s ^ 2 + ω₀ ^ 2) :=
          mul_pos hs (Real.sqrt_pos.mpr (by positivity))
        linarith [sq_nonneg ω]
      exact hcont.tendsto.comp hseq_tendsto
    have heq_seq : (fun n : ℕ ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-seq n * u) * greenFn ω₀ ω u) =
        fun n : ℕ ↦ greenLaplace ω₀ ω (seq n) :=
      funext fun n ↦ integral_Ioi_exp_neg_mul_greenFn hω₀ hω (hseq_pos n) (hq_n n)
    rw [heq_seq] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Unilateral real Laplace transform of the sinusoidal driving force (Eq. (6)):
$\mathcal{L}_{\mathbb{R}}\{t \mapsto F_0 \sin(\Omega t)\}(s) =
\tilde F_{\mathrm{ex}}(s) = \frac{F_0 \Omega}{s^2 + \Omega^2}$ for $s > 0$. -/
theorem realLaplaceTransform_drive (F₀ Ω : ℝ) {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ F₀ * Real.sin (Ω * t)) s =
      driveLaplace F₀ Ω s := by
  rw [LaplaceTransform.realLaplaceTransform_const_mul,
    LaplaceTransform.realLaplaceTransform_sin hs Ω, driveLaplace_def]

/-- Unilateral real Laplace transform of the average displacement (Eq. (5)):
$\mathcal{L}_{\mathbb{R}}\{q\}(s) = \tilde q(s) = \frac{1}{m}\tilde G(s)\tilde F_{\mathrm{ex}}(s)$
for $\omega_0 > 0$, $\omega > 0$, and $s > 0$. -/
theorem realLaplaceTransform_avgDisplacement (m ω₀ ω F₀ Ω : ℝ) (hω₀ : 0 < ω₀) (hω : 0 < ω)
    {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (avgDisplacement m ω₀ ω F₀ Ω) s =
      responseLaplace m ω₀ ω F₀ Ω s := by
  have hcongr : EqOn (avgDisplacement m ω₀ ω F₀ Ω)
      (fun t : ℝ ↦ F₀ / m * MeasureTheory.posConvolution (greenFn ω₀ ω)
        (fun τ : ℝ ↦ Real.sin (Ω * τ)) (ContinuousLinearMap.mul ℝ ℝ) volume t) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [avgDisplacement_def,
      MeasureTheory.posConvolution_mul_eq_intervalIntegral_swap_of_nonneg _ _ (le_of_lt ht)]
  have hG_meas : AEStronglyMeasurable (greenFn ω₀ ω) (volume.restrict (Ioi 0)) :=
    (greenFn_contDiff_and_bounds hω₀ hω).1.continuous.aestronglyMeasurable
  have hsin_meas : AEStronglyMeasurable (fun τ : ℝ ↦ Real.sin (Ω * τ))
      (volume.restrict (Ioi 0)) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hG_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * greenFn ω₀ ω u) (Ioi 0) :=
    integrableOn_exp_neg_mul_greenFn hω₀ hω hs
  have hsin_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * Real.sin (Ω * u)) (Ioi 0) :=
    Real.integrableOn_Ioi_exp_neg_mul_sin hs Ω
  have hconv := (LaplaceTransform.realLaplaceTransform_posConvolution
    hG_meas hsin_meas hG_int hsin_int).2
  rw [LaplaceTransform.realLaplaceTransform_congr hcongr s,
    LaplaceTransform.realLaplaceTransform_const_mul, hconv,
    LaplaceTransform.realLaplaceTransform_def (greenFn ω₀ ω) s,
    greenLaplace_eq_integral hω₀ hω hs, LaplaceTransform.realLaplaceTransform_sin hs Ω,
    responseLaplace_def, driveLaplace_def]
  ring

end Papers.arxiv_2304_07371

end
end
