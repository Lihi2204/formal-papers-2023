module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2307_05401.Pohozaev

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Integration by Parts and Pohozaev-Type Integral Identity

This module establishes radial integration by parts on Euclidean balls and on all of `ℝⁿ`,
differentiation under the integral sign for polyharmonic Riesz potentials of positive order
`2m - n > 0`, and the general Pohozaev-type integral identity for integral equations of the form
`u(x) = ∫ ‖x - y‖^{2m - n} Q(y) u(y)^{-α} dy`.

## Main declarations

* `Papers.«arxiv-2307.05401».integral_radial_div_ball`: radial divergence identity on `ball 0 R`
  via polar coordinates and the 1D fundamental theorem of calculus.
* `Papers.«arxiv-2307.05401».tendsto_pow_mul_integral_toSphere_of_decay`: vanishing of the radial
  boundary integral `R^n ∫_{S^{n-1}} h(R θ) dσ` under super-integrable decay `(1 + ‖x‖)^{-n - δ}`.
* `Papers.«arxiv-2307.05401».integrable_one_add_norm_rpow_neg`: integrability of
  `(1 + ‖x‖)^{-n - δ}` on `ℝⁿ` for `δ > 0`.
* `Papers.«arxiv-2307.05401».integral_radial_div_univ_eq_zero`,
  `Papers.«arxiv-2307.05401».integral_radial_div_univ_eq_zero_of_decay`: whole-space radial
  integration by parts `∫ ⟪x, ∇ h x⟫ = -n ∫ h`.
* `Papers.«arxiv-2307.05401».hasGradientAt_rieszPotential`,
  `Papers.«arxiv-2307.05401».inner_gradient_rieszPotential`: differentiation under the integral
  sign and Euler radial-derivative decomposition for Riesz potentials of order `2m - n > 0`.
* `Papers.«arxiv-2307.05401».pohozaev_integral_identity`: the Pohozaev-type integral identity
  `∫ ⟪x, ∇ Q x⟫ u(x)^{1 - α} = c_α ∫ Q(x) u(x)^{1 - α}`.

## Source correspondence

`main.tex` (`arXiv:2307.05401`):
* `\label{Poho-Rn}`, `\eqref{int-u-Q}`, `\eqref{Pohozaev-final}`:
  `Papers.«arxiv-2307.05401».inner_gradient_rieszPotential`,
  `Papers.«arxiv-2307.05401».integral_radial_div_ball`,
  `Papers.«arxiv-2307.05401».integral_radial_div_univ_eq_zero`,
  `Papers.«arxiv-2307.05401».pohozaev_integral_identity`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open Filter MeasureTheory Metric Set TauCeti Topology
open scoped Gradient InnerProductSpace

/-! ### Section 1: Radial Integration by Parts on Balls and Whole Space -/

private theorem hasDerivAt_pow_mul_radial {n : ℕ} (hn : 1 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ n * h (s • (θ : EuclideanSpace ℝ (Fin n))))
      (r ^ (n - 1) * (⟪r • (θ : EuclideanSpace ℝ (Fin n)),
        ∇ h (r • (θ : EuclideanSpace ℝ (Fin n)))⟫_ℝ +
          (n : ℝ) * h (r • (θ : EuclideanSpace ℝ (Fin n))))) r := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ n) ((n : ℝ) * r ^ (n - 1)) r := hasDerivAt_pow n r
  have hline : HasDerivAt (fun s : ℝ ↦ s • (θ : EuclideanSpace ℝ (Fin n)))
      (θ : EuclideanSpace ℝ (Fin n)) r := by
    simpa using (hasDerivAt_id r).smul_const (θ : EuclideanSpace ℝ (Fin n))
  have hh_diff : DifferentiableAt ℝ h (r • (θ : EuclideanSpace ℝ (Fin n))) :=
    (hh.differentiable (by simp)).differentiableAt
  have hmul : HasDerivAt (fun s : ℝ ↦ s ^ n * h (s • (θ : EuclideanSpace ℝ (Fin n))))
      ((n : ℝ) * r ^ (n - 1) * h (r • (θ : EuclideanSpace ℝ (Fin n))) +
        r ^ n * fderiv ℝ h (r • (θ : EuclideanSpace ℝ (Fin n)))
          (θ : EuclideanSpace ℝ (Fin n))) r :=
    hpow.mul (hh_diff.hasFDerivAt.comp_hasDerivAt r hline)
  have hrpow : r ^ n = r ^ (n - 1) * r := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  have hgrad : fderiv ℝ h (r • (θ : EuclideanSpace ℝ (Fin n)))
      (θ : EuclideanSpace ℝ (Fin n)) =
      ⟪(θ : EuclideanSpace ℝ (Fin n)), ∇ h (r • (θ : EuclideanSpace ℝ (Fin n)))⟫_ℝ := by
    simp [inner_gradient_right]
  convert hmul using 1
  rw [hgrad, real_inner_smul_left, hrpow]
  ring

/-- Radial integration by parts on an open Euclidean ball `ball 0 R` (`R > 0`, `n ≥ 1`):
`∫ x in ball 0 R, (⟪x, ∇ h x⟫ + n * h x) = R^n * ∫ θ : sphere 0 1, h (R • θ) ∂volume.toSphere`. -/
theorem integral_radial_div_ball {n : ℕ} (hn : 1 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h) {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, (⟪x, ∇ h x⟫_ℝ + (n : ℝ) * h x) =
      R ^ n * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        h (R • (θ : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪x, ∇ h x⟫_ℝ + (n : ℝ) * h x
  have hf_cont : Continuous f :=
    (continuous_id.inner (hh.continuous_gradient (by simp))).add
      (continuous_const.mul hh.continuous)
  have hf_int : IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin n)) R) volume :=
    (hf_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hpolar := TauCeti.setIntegral_ball_zero_eq_integral_Ioo
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (f := f) (R := R) hf_int
  rw [finrank_euclideanSpace_fin] at hpolar
  simp only [smul_eq_mul] at hpolar
  have hker_cont : Continuous
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        p.1 ^ (n - 1) * f (p.1 • (p.2 : EuclideanSpace ℝ (Fin n)))) :=
    (continuous_fst.pow (n - 1)).mul
      (hf_cont.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  have hker_int : Integrable
      (Function.uncurry fun s : ℝ ↦ fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        s ^ (n - 1) * f (s • (θ : EuclideanSpace ℝ (Fin n))))
      ((volume.restrict (uIoc 0 R)).prod
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
    let K : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := Icc (0 : ℝ) R ×ˢ univ
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      hker_cont.continuousOn (s := K)
    have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) R)) := ⟨by simp [Real.volume_uIoc]⟩
    refine (integrable_const M).mono' hker_cont.aestronglyMeasurable ?_
    have h1 : ∀ᵐ s : ℝ ∂volume.restrict (uIoc 0 R), s ∈ Icc (0 : ℝ) R := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun s hs ↦ ?_
      rw [uIoc_of_le hR.le] at hs
      exact ⟨hs.1.le, hs.2⟩
    exact (Measure.quasiMeasurePreserving_fst.ae h1).mono fun p hp ↦ hM p ⟨hp, trivial⟩
  have hstep1 :
      ∫ s in Ioo (0 : ℝ) R, s ^ (n - 1) *
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            f (s • (θ : EuclideanSpace ℝ (Fin n)))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        ∫ s in (0 : ℝ)..R,
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            s ^ (n - 1) * f (s • (θ : EuclideanSpace ℝ (Fin n)))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (integral_const_mul _ _).symm
  have hftc : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ s in (0 : ℝ)..R, s ^ (n - 1) * f (s • (θ : EuclideanSpace ℝ (Fin n))) =
        R ^ n * h (R • (θ : EuclideanSpace ℝ (Fin n))) := fun θ ↦ by
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ s ^ (n - 1) * f (s • (θ : EuclideanSpace ℝ (Fin n)))) volume 0 R :=
      ((continuous_id.pow (n - 1)).mul
        (hf_cont.comp (continuous_id.smul continuous_const))).intervalIntegrable 0 R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_pow_mul_radial hn hh θ s) hint,
      zero_pow (by omega : n ≠ 0), zero_mul, sub_zero]
  calc
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, f x
        = ∫ s in Ioo (0 : ℝ) R, s ^ (n - 1) *
            ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              f (s • (θ : EuclideanSpace ℝ (Fin n)))
                ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := hpolar
    _ = ∫ s in (0 : ℝ)..R,
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            s ^ (n - 1) * f (s • (θ : EuclideanSpace ℝ (Fin n)))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := hstep1
    _ = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (∫ s in (0 : ℝ)..R, s ^ (n - 1) * f (s • (θ : EuclideanSpace ℝ (Fin n))))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
        intervalIntegral_integral_swap hker_int
    _ = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          R ^ n * h (R • (θ : EuclideanSpace ℝ (Fin n)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by simp_rw [hftc]
    _ = R ^ n * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          h (R • (θ : EuclideanSpace ℝ (Fin n)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := integral_const_mul _ _

/-- Vanishing of the radial boundary term `R^n * ∫_{S^{n-1}} h(R θ) dσ` as `R → ∞` whenever
`|h x| ≤ C * (1 + ‖x‖)^{-n - δ}` for some `δ > 0`. -/
theorem tendsto_pow_mul_integral_toSphere_of_decay {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdecay : ∃ C δ : ℝ, 0 < δ ∧ ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ (-(n : ℝ) - δ)) :
    Filter.Tendsto
      (fun R : ℝ ↦ R ^ n * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        h (R • (θ : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      Filter.atTop (𝓝 0) := by
  rcases hdecay with ⟨C, δ, hδ, hbound⟩
  have hC0 : 0 ≤ C := by
    have h0 := hbound 0
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  let μs : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hlim : Tendsto (fun R : ℝ ↦ C * μs.real univ * (1 + R) ^ (-δ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun R : ℝ ↦ (1 + R) ^ (-δ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hδ).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa using h2.const_mul (C * μs.real univ)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h1R : 0 < 1 + R := by linarith
  have hsph : ‖∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      h (R • (θ : EuclideanSpace ℝ (Fin n))) ∂μs‖ ≤
      (C * (1 + R) ^ (-(n : ℝ) - δ)) * μs.real univ := by
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun θ ↦ ?_)
    have hnorm : ‖R • (θ : EuclideanSpace ℝ (Fin n))‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    rw [Real.norm_eq_abs]
    simpa [hnorm] using hbound (R • (θ : EuclideanSpace ℝ (Fin n)))
  have hRn : R ^ n ≤ (1 + R) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ hR.le (by linarith) n
  have hrpow : (1 + R) ^ (n : ℝ) * (1 + R) ^ (-(n : ℝ) - δ) = (1 + R) ^ (-δ) := by
    rw [← Real.rpow_add h1R]; ring_nf
  calc
    ‖R ^ n * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        h (R • (θ : EuclideanSpace ℝ (Fin n))) ∂μs‖
        = R ^ n * ‖∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            h (R • (θ : EuclideanSpace ℝ (Fin n))) ∂μs‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hR.le n)]
    _ ≤ (1 + R) ^ (n : ℝ) * ((C * (1 + R) ^ (-(n : ℝ) - δ)) * μs.real univ) := by gcongr
    _ = C * μs.real univ * ((1 + R) ^ (n : ℝ) * (1 + R) ^ (-(n : ℝ) - δ)) := by ring
    _ = C * μs.real univ * (1 + R) ^ (-δ) := by rw [hrpow]

/-- Integrability of `(1 + ‖x‖)^{-n - δ}` on `ℝⁿ` for every `δ > 0`. -/
theorem integrable_one_add_norm_rpow_neg {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ (-(n : ℝ) - δ)) volume := by
  have hr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (n : ℝ) + δ := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hjb : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((1 : ℝ) ^ 2 + ‖x‖ ^ 2) ^ (-((n : ℝ) + δ) / 2)) volume :=
    TauCeti.integrable_rpow_neg_sq_add_norm_sq volume one_ne_zero hr
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ (-(n : ℝ) - δ)) :=
    (continuous_const.add continuous_norm).rpow_const fun x ↦
      Or.inl (show (0 : ℝ) < 1 + ‖x‖ by positivity).ne'
  refine hjb.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have h1 : 0 < (1 : ℝ) + ‖x‖ := by positivity
  have h2 : (1 : ℝ) ^ 2 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  have hexp_nonpos : -((n : ℝ) + δ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h1 _)]
  have hrew : (1 + ‖x‖) ^ (-(n : ℝ) - δ) = ((1 + ‖x‖) ^ (2 : ℝ)) ^ (-((n : ℝ) + δ) / 2) := by
    rw [← Real.rpow_mul h1.le]; congr 1; ring
  rw [hrew, Real.rpow_two]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 hexp_nonpos

/-- Whole-space radial integration by parts: if `h` is `C¹` on `ℝⁿ` (`n ≥ 1`), both `h` and
`x ↦ ⟪x, ∇ h x⟫` are integrable, and the radial boundary integral `R^n ∫_{S^{n-1}} h(R θ)` tends
to `0` as `R → ∞`, then `∫ x, ⟪x, ∇ h x⟫ = -n * ∫ x, h x`. -/
theorem integral_radial_div_univ_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    (hh_int : Integrable h volume)
    (hgrad_int : Integrable (fun x ↦ ⟪x, ∇ h x⟫_ℝ) volume)
    (hbdry : Filter.Tendsto
      (fun R : ℝ ↦ R ^ n * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        h (R • (θ : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      Filter.atTop (𝓝 0)) :
    ∫ x, ⟪x, ∇ h x⟫_ℝ = -(n : ℝ) * ∫ x, h x := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪x, ∇ h x⟫_ℝ + (n : ℝ) * h x
  have hg_int : Integrable g volume := hgrad_int.add (hh_int.const_mul (n : ℝ))
  have hball_lim : Tendsto (fun R : ℝ ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, g x)
      atTop (𝓝 (∫ x, g x)) := by
    have h_eq : (fun R : ℝ ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, g x) =
        fun R : ℝ ↦ ∫ x, (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator g x :=
      funext fun R ↦ (integral_indicator measurableSet_ball).symm
    rw [h_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖) ?_ ?_ hg_int.norm ?_
    · exact Eventually.of_forall fun R ↦ hg_int.aestronglyMeasurable.indicator measurableSet_ball
    · exact Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦
        norm_indicator_le_norm_self _ _
    · refine Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖x‖] with R hR
      rw [indicator_of_mem (mem_ball_zero_iff.mpr hR)]
  have hball_zero : Tendsto (fun R : ℝ ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, g x)
      atTop (𝓝 0) := by
    refine hbdry.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (integral_radial_div_ball hn hh hR).symm
  have htot : ∫ x, g x = 0 := tendsto_nhds_unique hball_lim hball_zero
  have hsplit : ∫ x, g x = (∫ x, ⟪x, ∇ h x⟫_ℝ) + (n : ℝ) * ∫ x, h x := by
    change ∫ x, (⟪x, ∇ h x⟫_ℝ + (n : ℝ) * h x) = _
    rw [integral_add hgrad_int (hh_int.const_mul (n : ℝ)), integral_const_mul]
  linarith

/-- Whole-space radial integration by parts under super-integrable decay
`|h x| ≤ C * (1 + ‖x‖)^{-n - δ}` (`δ > 0`). -/
theorem integral_radial_div_univ_eq_zero_of_decay {n : ℕ} (hn : 1 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    (hdecay : ∃ C δ : ℝ, 0 < δ ∧ ∀ x, |h x| ≤ C * (1 + ‖x‖) ^ (-(n : ℝ) - δ))
    (hgrad_int : Integrable (fun x ↦ ⟪x, ∇ h x⟫_ℝ) volume) :
    ∫ x, ⟪x, ∇ h x⟫_ℝ = -(n : ℝ) * ∫ x, h x := by
  have hh_int : Integrable h volume := by
    rcases hdecay with ⟨C, δ, hδ, hbound⟩
    refine ((integrable_one_add_norm_rpow_neg hδ).const_mul C).mono'
      hh.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hbound x
  exact integral_radial_div_univ_eq_zero hn hh hh_int hgrad_int
    (tendsto_pow_mul_integral_toSphere_of_decay hdecay)

/-! ### Section 2: Differentiation Under the Integral Sign for Riesz Potentials -/

private theorem add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  rcases le_total a b with hab | hba
  · calc
      (a + b) ^ k ≤ (2 * b) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * b ^ k := mul_pow 2 b k
      _ ≤ 2 ^ k * (a ^ k + b ^ k) := by gcongr; linarith [pow_nonneg ha k]
  · calc
      (a + b) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * a ^ k := mul_pow 2 a k
      _ ≤ 2 ^ k * (a ^ k + b ^ k) := by gcongr; linarith [pow_nonneg hb k]

private theorem rpow_sub_two_mul_self {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    a ^ ((k : ℝ) - 2) * a = a ^ (k - 1) := by
  rw [← Real.rpow_add_one ha.ne']
  have hexp : ((k : ℝ) - 2) + 1 = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [hexp, Real.rpow_natCast]

private theorem norm_sub_add_one_pow_le {n : ℕ} (k : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    (‖x - y‖ + 1) ^ (k - 1) ≤ 2 ^ k * ((‖x‖ + 1) ^ k + 1) * (1 + ‖y‖ ^ k) := by
  have h1 : (‖x - y‖ + 1) ^ (k - 1) ≤ (‖x‖ + 1 + ‖y‖) ^ k :=
    le_trans (pow_le_pow_left₀ (by positivity) (by linarith [norm_sub_le x y]) (k - 1))
      (pow_le_pow_right₀ (by linarith [norm_nonneg x, norm_nonneg y]) (Nat.sub_le k 1))
  have h2 : (‖x‖ + 1 + ‖y‖) ^ k ≤ 2 ^ k * ((‖x‖ + 1) ^ k + ‖y‖ ^ k) :=
    add_pow_le_two_pow_mul (by positivity) (norm_nonneg y) k
  have h3 : (‖x‖ + 1) ^ k + ‖y‖ ^ k ≤ ((‖x‖ + 1) ^ k + 1) * (1 + ‖y‖ ^ k) := by
    nlinarith [pow_nonneg (show 0 ≤ ‖x‖ + 1 by positivity) k, pow_nonneg (norm_nonneg y) k]
  calc
    (‖x - y‖ + 1) ^ (k - 1) ≤ 2 ^ k * ((‖x‖ + 1) ^ k + ‖y‖ ^ k) := le_trans h1 h2
    _ ≤ 2 ^ k * (((‖x‖ + 1) ^ k + 1) * (1 + ‖y‖ ^ k)) := by gcongr
    _ = 2 ^ k * ((‖x‖ + 1) ^ k + 1) * (1 + ‖y‖ ^ k) := by ring

private theorem abs_pow_sub_pow_le {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haM : a ≤ M) (hbM : b ≤ M) (k : ℕ) :
    |a ^ k - b ^ k| ≤ |a - b| * ((k : ℝ) * M ^ (k - 1)) := by
  rcases k with _ | k
  · simp
  · have hM : 0 ≤ M := le_trans ha haM
    have hfac : a ^ (k + 1) - b ^ (k + 1) =
        (a - b) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
      simpa [mul_comm] using (geom_sum₂_mul a b (k + 1)).symm
    rw [hfac, abs_mul]
    gcongr
    calc
      |∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)|
          ≤ ∑ i ∈ Finset.range (k + 1), |a ^ i * b ^ (k - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (k + 1), M ^ k := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg ha i) (pow_nonneg hb (k - i)))]
          calc
            a ^ i * b ^ (k - i) ≤ M ^ i * M ^ (k - i) := by gcongr
            _ = M ^ (i + (k - i)) := (pow_add M i (k - i)).symm
            _ = M ^ k := by rw [Nat.add_sub_of_le hik]
      _ = ((k + 1 : ℕ) : ℝ) * M ^ k := by simp

private theorem hasGradientAt_norm_sub_pow {n k : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ k)
      (((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y)) x := by
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have h1 : HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ 2)
      ((2 : ℝ) • (x - y)) x := TauCeti.hasGradientAt_norm_sq_sub y x
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ ((k : ℝ) / 2))
      (((k : ℝ) / 2) * (‖x - y‖ ^ 2) ^ ((k : ℝ) / 2 - 1)) (‖x - y‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (sq_pos_of_pos hnorm_pos).ne')
  have hcomp := HasDerivAt.comp_hasGradientAt
    (f := fun s : ℝ ↦ s ^ ((k : ℝ) / 2))
    (g := fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ 2) h2 h1
  have hfun : (fun s : ℝ ↦ s ^ ((k : ℝ) / 2)) ∘
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ 2) =
      fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ k := by
    ext z
    simp only [Function.comp_apply]
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]
  have hcoef : (((k : ℝ) / 2) * (‖x - y‖ ^ 2) ^ ((k : ℝ) / 2 - 1)) • ((2 : ℝ) • (x - y)) =
      ((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y) := by
    rw [smul_smul, ← Real.rpow_two, ← Real.rpow_mul hnorm_pos.le]
    congr 1
    rw [show (2 : ℝ) * ((k : ℝ) / 2 - 1) = (k : ℝ) - 2 by ring]
    ring
  rw [hfun, hcoef] at hcomp
  exact hcomp

private theorem integrable_riesz_kernel_mul {n k : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun y ↦ (1 + ‖y‖ ^ k) * ‖g y‖) volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ ‖x - y‖ ^ k * g y) volume := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ k) :=
    (continuous_const.sub continuous_id).norm.pow k
  refine (hg_int.const_mul (2 ^ k * (‖x‖ ^ k + 1))).mono'
    (hcont.aestronglyMeasurable.mul hg_meas) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  have htri : ‖x - y‖ ^ k ≤ 2 ^ k * (‖x‖ ^ k + ‖y‖ ^ k) :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) k)
      (add_pow_le_two_pow_mul (norm_nonneg x) (norm_nonneg y) k)
  have hlin : ‖x‖ ^ k + ‖y‖ ^ k ≤ (‖x‖ ^ k + 1) * (1 + ‖y‖ ^ k) := by
    nlinarith [pow_nonneg (norm_nonneg x) k, pow_nonneg (norm_nonneg y) k]
  calc
    ‖x - y‖ ^ k * ‖g y‖ ≤ (2 ^ k * (‖x‖ ^ k + ‖y‖ ^ k)) * ‖g y‖ := by gcongr
    _ ≤ (2 ^ k * ((‖x‖ ^ k + 1) * (1 + ‖y‖ ^ k))) * ‖g y‖ := by gcongr
    _ = 2 ^ k * (‖x‖ ^ k + 1) * ((1 + ‖y‖ ^ k) * ‖g y‖) := by ring

private theorem integrable_riesz_gradKer {n k : ℕ} (hk : 1 ≤ k)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun y ↦ (1 + ‖y‖ ^ k) * ‖g y‖) volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) • (x - y))
      volume := by
  have hm1 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ (k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) :=
    measurable_const.mul (((measurable_const.sub measurable_id).norm).pow_const _)
  have hm2 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) :=
    measurable_const.sub measurable_id
  refine (hg_int.const_mul ((k : ℝ) * 2 ^ k * ((‖x‖ + 1) ^ k + 1))).mono'
    ((hm1.aestronglyMeasurable.mul hg_meas).smul hm2.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  by_cases hxy : x = y
  · subst hxy; simp only [sub_self, smul_zero, norm_zero]; positivity
  · have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hle : ‖x - y‖ ^ (k - 1) ≤ 2 ^ k * ((‖x‖ + 1) ^ k + 1) * (1 + ‖y‖ ^ k) :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) (by linarith) (k - 1))
        (norm_sub_add_one_pow_le k x y)
    simp only [norm_smul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
      abs_of_nonneg (Real.rpow_nonneg hd.le _)]
    calc
      (k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2) * |g y| * ‖x - y‖
          = (k : ℝ) * (‖x - y‖ ^ ((k : ℝ) - 2) * ‖x - y‖) * ‖g y‖ := by
            rw [Real.norm_eq_abs]; ring
      _ = (k : ℝ) * ‖x - y‖ ^ (k - 1) * ‖g y‖ := by rw [rpow_sub_two_mul_self hd hk]
      _ ≤ (k : ℝ) * (2 ^ k * ((‖x‖ + 1) ^ k + 1) * (1 + ‖y‖ ^ k)) * ‖g y‖ := by gcongr
      _ = (k : ℝ) * 2 ^ k * ((‖x‖ + 1) ^ k + 1) * ((1 + ‖y‖ ^ k) * ‖g y‖) := by ring

private theorem abs_sq_sub_sq_mul_rpow_le {n k : ℕ} (hk : 1 ≤ k)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |(‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2)| ≤
      2 ^ k * (1 + ‖x‖ ^ k) * (1 + ‖y‖ ^ k) := by
  by_cases hxy : x = y
  · subst hxy; simp only [sub_self, zero_mul, abs_zero]; positivity
  · have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hdiff : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
      have hfac : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y)
        (add_nonneg (norm_nonneg x) (norm_nonneg y))
    have hpow_comb : (‖x‖ + ‖y‖) * ‖x - y‖ ^ (k - 1) ≤ (‖x‖ + ‖y‖) ^ k :=
      calc
        (‖x‖ + ‖y‖) * ‖x - y‖ ^ (k - 1) ≤ (‖x‖ + ‖y‖) * (‖x‖ + ‖y‖) ^ (k - 1) := by
          gcongr; exact norm_sub_le x y
        _ = (‖x‖ + ‖y‖) ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hprod : ‖x‖ ^ k + ‖y‖ ^ k ≤ (1 + ‖x‖ ^ k) * (1 + ‖y‖ ^ k) := by
      nlinarith [pow_nonneg (norm_nonneg x) k, pow_nonneg (norm_nonneg y) k]
    calc
      |(‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2)|
          = |‖x‖ ^ 2 - ‖y‖ ^ 2| * ‖x - y‖ ^ ((k : ℝ) - 2) := by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hd.le _)]
      _ ≤ ((‖x‖ + ‖y‖) * ‖x - y‖) * ‖x - y‖ ^ ((k : ℝ) - 2) := by gcongr
      _ = (‖x‖ + ‖y‖) * (‖x - y‖ ^ ((k : ℝ) - 2) * ‖x - y‖) := by ring
      _ = (‖x‖ + ‖y‖) * ‖x - y‖ ^ (k - 1) := by rw [rpow_sub_two_mul_self hd hk]
      _ ≤ (‖x‖ + ‖y‖) ^ k := hpow_comb
      _ ≤ 2 ^ k * (‖x‖ ^ k + ‖y‖ ^ k) :=
            add_pow_le_two_pow_mul (norm_nonneg x) (norm_nonneg y) k
      _ ≤ 2 ^ k * ((1 + ‖x‖ ^ k) * (1 + ‖y‖ ^ k)) := by gcongr
      _ = 2 ^ k * (1 + ‖x‖ ^ k) * (1 + ‖y‖ ^ k) := by ring

/-- Differentiation under the integral sign for polyharmonic Riesz potentials of positive order
`2m - n > 0` on `ℝⁿ` (`n ≥ 1`): if `g` is a.e. strongly measurable and
`(1 + ‖y‖^{2m - n}) * ‖g y‖` is integrable, then `z ↦ ∫ y, ‖z - y‖^{2m - n} * g y` has gradient
`∫ y, ((2m - n) * ‖x - y‖^{2m - n - 2} * g y) • (x - y)` at every `x`. -/
theorem hasGradientAt_rieszPotential {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖g y‖) volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt
      (fun z ↦ ∫ y, ‖z - y‖ ^ (2 * m - n : ℕ) * g y)
      (∫ y, (((2 * m : ℝ) - n) * ‖x - y‖ ^ ((2 * m : ℝ) - n - 2) * g y) • (x - y))
      x := by
  let k : ℕ := 2 * m - n
  have hk : 1 ≤ k := by omega
  have hcast : (k : ℝ) = (2 * m : ℝ) - n := by rw [Nat.cast_sub hnm.le]; push_cast; ring
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let gradKer : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ ((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) • (x - y)
  have hgradKer_int : Integrable gradKer volume := integrable_riesz_gradKer hk hg_meas hg_int x
  rw [← hcast, hasGradientAt_iff_tendsto]
  let rem : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun z y ↦
    ‖z - x‖⁻¹ * |‖z - y‖ ^ k - ‖x - y‖ ^ k -
      ⟪((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y), z - x⟫_ℝ| * ‖g y‖
  let Cdom : ℝ := 2 * (k : ℝ) * 2 ^ k * ((‖x‖ + 1) ^ k + 1)
  have hrem_tendsto :
      Tendsto (fun z : EuclideanSpace ℝ (Fin n) ↦ ∫ y, rem z y) (𝓝[≠] x) (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _y : EuclideanSpace ℝ (Fin n), (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ Cdom * ((1 + ‖y‖ ^ k) * ‖g y‖)) ?_ ?_ (hg_int.const_mul Cdom) ?_
    · refine Eventually.of_forall fun z ↦ ?_
      have hA : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ k) :=
        ((measurable_const.sub measurable_id).norm).pow_const k
      have hB : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ k) :=
        ((measurable_const.sub measurable_id).norm).pow_const k
      have hC : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
          ((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y)) :=
        (measurable_const.mul (((measurable_const.sub measurable_id).norm).pow_const _)).smul
          (measurable_const.sub measurable_id)
      have hInn : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
          ⟪((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y), z - x⟫_ℝ) :=
        continuous_inner.measurable.comp (hC.prodMk measurable_const)
      exact (measurable_const.mul
        (continuous_abs.measurable.comp ((hA.sub hB).sub hInn))).aestronglyMeasurable.mul
        hg_meas.norm
    · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x zero_lt_one), self_mem_nhdsWithin]
        with z hz_ball hz_ne
      have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
      have hzx_le : ‖z - x‖ ≤ 1 := by simpa [dist_eq_norm] using (mem_ball.mp hz_ball).le
      refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hM : ‖z - y‖ ≤ ‖x - y‖ + 1 := by
        calc
          ‖z - y‖ = ‖(z - x) + (x - y)‖ := by abel_nf
          _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
          _ ≤ ‖x - y‖ + 1 := by linarith
      have hpart1 : |‖z - y‖ ^ k - ‖x - y‖ ^ k| ≤
          ‖z - x‖ * ((k : ℝ) * (‖x - y‖ + 1) ^ (k - 1)) := by
        have hsub := abs_pow_sub_pow_le (norm_nonneg (z - y)) (norm_nonneg (x - y))
          hM (by linarith) k
        have hdist : |‖z - y‖ - ‖x - y‖| ≤ ‖z - x‖ := by
          simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z - y) (x - y)
        exact le_trans hsub (by gcongr)
      have hpart2 : |⟪((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y), z - x⟫_ℝ| ≤
          ‖z - x‖ * ((k : ℝ) * (‖x - y‖ + 1) ^ (k - 1)) := by
        by_cases hxy : x = y
        · subst hxy; simp only [sub_self, smul_zero, inner_zero_left, abs_zero]; positivity
        · have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
          have hcs := abs_real_inner_le_norm
            (((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y)) (z - x)
          have hnv : ‖((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y)‖ =
              (k : ℝ) * ‖x - y‖ ^ (k - 1) := by
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.rpow_nonneg hd.le _)),
              mul_assoc, rpow_sub_two_mul_self hd hk]
          rw [hnv] at hcs
          have hmono : ‖x - y‖ ^ (k - 1) ≤ (‖x - y‖ + 1) ^ (k - 1) :=
            pow_le_pow_left₀ (norm_nonneg _) (by linarith) (k - 1)
          calc
            |⟪((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y), z - x⟫_ℝ|
                ≤ (k : ℝ) * ‖x - y‖ ^ (k - 1) * ‖z - x‖ := hcs
            _ ≤ (k : ℝ) * (‖x - y‖ + 1) ^ (k - 1) * ‖z - x‖ := by gcongr
            _ = ‖z - x‖ * ((k : ℝ) * (‖x - y‖ + 1) ^ (k - 1)) := by ring
      have hcomb : |‖z - y‖ ^ k - ‖x - y‖ ^ k -
          ⟪((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y), z - x⟫_ℝ| ≤
          ‖z - x‖ * (2 * (k : ℝ) * (‖x - y‖ + 1) ^ (k - 1)) := by
        linarith [abs_sub (‖z - y‖ ^ k - ‖x - y‖ ^ k)
          ⟪((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y), z - x⟫_ℝ]
      calc
        rem z y ≤ ‖z - x‖⁻¹ * (‖z - x‖ * (2 * (k : ℝ) * (‖x - y‖ + 1) ^ (k - 1))) * ‖g y‖ := by
              dsimp only [rem]; gcongr
        _ = 2 * (k : ℝ) * (‖x - y‖ + 1) ^ (k - 1) * ‖g y‖ := by
              rw [← mul_assoc, inv_mul_cancel₀ hzx_pos.ne', one_mul]
        _ ≤ 2 * (k : ℝ) * (2 ^ k * ((‖x‖ + 1) ^ k + 1) * (1 + ‖y‖ ^ k)) * ‖g y‖ := by
              gcongr; exact norm_sub_add_one_pow_le k x y
        _ = Cdom * ((1 + ‖y‖ ^ k) * ‖g y‖) := by dsimp only [Cdom]; ring
    · have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ≠ x :=
        compl_mem_ae_iff.mpr (measure_singleton x)
      refine hae.mono fun y hy ↦ ?_
      have hgy := (hasGradientAt_iff_tendsto.mp
        (hasGradientAt_norm_sub_pow (k := k) hy.symm)).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
      simpa [rem, Real.norm_eq_abs] using hgy.mul_const ‖g y‖
  have hle_rem : ∀ z : EuclideanSpace ℝ (Fin n),
      ‖z - x‖⁻¹ * ‖(∫ y, ‖z - y‖ ^ k * g y) - (∫ y, ‖x - y‖ ^ k * g y) -
          ⟪∫ y, gradKer y, z - x⟫_ℝ‖ ≤
        ∫ y, rem z y := by
    intro z
    have hiz := integrable_riesz_kernel_mul hg_meas hg_int z
    have hix := integrable_riesz_kernel_mul hg_meas hg_int x
    have hizx : Integrable (fun y ↦ ‖z - y‖ ^ k * g y - ‖x - y‖ ^ k * g y) volume := hiz.sub hix
    have hinner : ⟪∫ y, gradKer y, z - x⟫_ℝ =
        ∫ y, ⟪((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y), z - x⟫_ℝ * g y := by
      have hcomm : ∫ y, ⟪z - x, gradKer y⟫_ℝ = ⟪z - x, ∫ y, gradKer y⟫_ℝ := by
        simpa only [innerSL_apply_apply] using (innerSL ℝ (z - x)).integral_comp_comm hgradKer_int
      rw [real_inner_comm, ← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [gradKer]
      rw [real_inner_comm, real_inner_smul_left, real_inner_smul_left]
      ring
    have hint_in : Integrable
        (fun y ↦ ⟪((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y), z - x⟫_ℝ * g y) volume := by
      refine ((innerSL ℝ (z - x)).integrable_comp hgradKer_int).congr
        (Eventually.of_forall fun y ↦ ?_)
      simp only [innerSL_apply_apply, gradKer]
      rw [real_inner_comm, real_inner_smul_left, real_inner_smul_left]
      ring
    have hdiff :
        (∫ y, ‖z - y‖ ^ k * g y) - (∫ y, ‖x - y‖ ^ k * g y) - ⟪∫ y, gradKer y, z - x⟫_ℝ =
          ∫ y, (‖z - y‖ ^ k - ‖x - y‖ ^ k -
            ⟪((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y), z - x⟫_ℝ) * g y := by
      rw [hinner, ← integral_sub hiz hix, ← integral_sub hizx hint_in]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      ring
    rw [hdiff]
    calc
      ‖z - x‖⁻¹ * ‖∫ y, (‖z - y‖ ^ k - ‖x - y‖ ^ k -
            ⟪((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y), z - x⟫_ℝ) * g y‖
          ≤ ‖z - x‖⁻¹ * ∫ y, ‖(‖z - y‖ ^ k - ‖x - y‖ ^ k -
              ⟪((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2)) • (x - y), z - x⟫_ℝ) * g y‖ := by
            gcongr; exact norm_integral_le_integral_norm _
      _ = ∫ y, rem z y := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            dsimp only [rem]
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_assoc]
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hrem_tendsto ε hε
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_cases hzx : z = x
  · subst hzx; simpa using hε
  · have hlt := hball hzx hz
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun y ↦ by dsimp only [rem]; positivity)] at hlt
    exact lt_of_le_of_lt (hle_rem z) hlt

/-- Radial derivative identity for polyharmonic Riesz potentials of positive order `2m - n > 0`
on `ℝⁿ` (`n ≥ 1`):
`⟪x, ∇ u x⟫ = ((2m - n) / 2) * (u x + ∫ y, (‖x‖² - ‖y‖²) ‖x - y‖^{2m - n - 2} g y)`. -/
theorem inner_gradient_rieszPotential {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖g y‖) volume)
    (hu_eq : ∀ x, u x = ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * g y)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, ∇ u x⟫_ℝ =
      (((2 * m : ℝ) - n) / 2) * u x +
        (((2 * m : ℝ) - n) / 2) *
          ∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((2 * m : ℝ) - n - 2) * g y := by
  let k : ℕ := 2 * m - n
  have hk : 1 ≤ k := by omega
  have hcast : (k : ℝ) = (2 * m : ℝ) - n := by rw [Nat.cast_sub hnm.le]; push_cast; ring
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hgrad := hasGradientAt_rieszPotential hn hnm hg_meas hg_int x
  have hu_fun : u = fun z ↦ ∫ y, ‖z - y‖ ^ k * g y := funext hu_eq
  rw [hu_fun, hgrad.gradient, ← hcast]
  have hgradKer_int := integrable_riesz_gradKer hk hg_meas hg_int x
  have hcomm : ⟪x, ∫ y, ((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) • (x - y)⟫_ℝ =
      ∫ y, ⟪x, ((k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) • (x - y)⟫_ℝ := by
    simpa only [innerSL_apply_apply] using ((innerSL ℝ x).integral_comp_comm hgradKer_int).symm
  rw [hcomm]
  have h1_int := integrable_riesz_kernel_mul hg_meas hg_int x
  have h2_int : Integrable
      (fun y ↦ (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) volume := by
    have hm : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2)) :=
      ((measurable_const.sub (measurable_norm.pow_const 2)).mul
        (((measurable_const.sub measurable_id).norm).pow_const _))
    refine (hg_int.const_mul (2 ^ k * (1 + ‖x‖ ^ k))).mono'
      (hm.aestronglyMeasurable.mul hg_meas) (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc
      |(‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2)| * ‖g y‖
          ≤ (2 ^ k * (1 + ‖x‖ ^ k) * (1 + ‖y‖ ^ k)) * ‖g y‖ := by
            gcongr; exact abs_sq_sub_sq_mul_rpow_le hk x y
      _ = 2 ^ k * (1 + ‖x‖ ^ k) * ((1 + ‖y‖ ^ k) * ‖g y‖) := by ring
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1_int.const_mul ((k : ℝ) / 2)) (h2_int.const_mul ((k : ℝ) / 2))]
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ≠ x :=
    compl_mem_ae_iff.mpr (measure_singleton x)
  refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
  have hinner_id : 2 * ⟪x, x - y⟫_ℝ = ‖x - y‖ ^ 2 + (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have hpow : ‖x - y‖ ^ ((k : ℝ) - 2) * ‖x - y‖ ^ 2 = ‖x - y‖ ^ k := by
    rw [← Real.rpow_two ‖x - y‖, ← Real.rpow_add hd,
      show ((k : ℝ) - 2) + 2 = (k : ℝ) by ring, Real.rpow_natCast]
  dsimp only
  rw [real_inner_smul_right]
  calc
    (k : ℝ) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y * ⟪x, x - y⟫_ℝ
        = ((k : ℝ) / 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * (2 * ⟪x, x - y⟫_ℝ) * g y := by ring
    _ = ((k : ℝ) / 2) * (‖x - y‖ ^ ((k : ℝ) - 2) * ‖x - y‖ ^ 2 * g y) +
          ((k : ℝ) / 2) * ((‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) := by
          rw [hinner_id]; ring
    _ = ((k : ℝ) / 2) * (‖x - y‖ ^ k * g y) +
          ((k : ℝ) / 2) * ((‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) := by
          rw [hpow]

/-! ### Section 3: Pohozaev-Type Integral Identity -/

private theorem integrable_weighted_of_riesz_integrable {n k : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hint : ∀ x : EuclideanSpace ℝ (Fin n), Integrable (fun y ↦ ‖x - y‖ ^ k * g y) volume) :
    Integrable (fun y ↦ (1 + ‖y‖ ^ k) * ‖g y‖) volume := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, hn⟩
  have h0 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ k * ‖g y‖) volume := by
    refine (hint 0).norm.congr (Eventually.of_forall fun y ↦ ?_)
    simp [norm_mul]
  have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖e₀ - y‖ ^ k * ‖g y‖) volume := by
    refine (hint e₀).norm.congr (Eventually.of_forall fun y ↦ ?_)
    simp [norm_mul]
  have hm : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ k) * ‖g y‖) volume :=
    ((continuous_const.add (continuous_norm.pow k)).aestronglyMeasurable).mul hg_meas.norm
  refine ((h0.add h1).const_mul (2 ^ k + 1)).mono' hm (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri : (1 : ℝ) ≤ ‖e₀ - y‖ + ‖y‖ :=
    calc
      (1 : ℝ) = ‖e₀‖ := he₀.symm
      _ = ‖(e₀ - y) + y‖ := by abel_nf
      _ ≤ ‖e₀ - y‖ + ‖y‖ := norm_add_le _ _
  have hone : (1 : ℝ) ≤ 2 ^ k * (‖e₀ - y‖ ^ k + ‖y‖ ^ k) :=
    calc
      (1 : ℝ) = 1 ^ k := (one_pow k).symm
      _ ≤ (‖e₀ - y‖ + ‖y‖) ^ k := pow_le_pow_left₀ zero_le_one htri k
      _ ≤ 2 ^ k * (‖e₀ - y‖ ^ k + ‖y‖ ^ k) :=
          add_pow_le_two_pow_mul (norm_nonneg _) (norm_nonneg _) k
  have hbound : 1 + ‖y‖ ^ k ≤ (2 ^ k + 1) * (‖y‖ ^ k + ‖e₀ - y‖ ^ k) := by
    nlinarith [pow_nonneg (norm_nonneg y) k, pow_nonneg (norm_nonneg (e₀ - y)) k,
      show (0 : ℝ) ≤ 2 ^ k by positivity]
  calc
    (1 + ‖y‖ ^ k) * ‖g y‖ ≤ ((2 ^ k + 1) * (‖y‖ ^ k + ‖e₀ - y‖ ^ k)) * ‖g y‖ := by gcongr
    _ = (2 ^ k + 1) * (‖y‖ ^ k * ‖g y‖ + ‖e₀ - y‖ ^ k * ‖g y‖) := by ring

private theorem integrable_and_zero_antisym_riesz_double {n k : ℕ} (hk : 1 ≤ k)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun y ↦ (1 + ‖y‖ ^ k) * ‖g y‖) volume) :
    Integrable
        (fun x ↦ g x * ∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) volume ∧
      ∫ x, g x * ∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y = 0 := by
  let K : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) * ‖p.1 - p.2‖ ^ ((k : ℝ) - 2) * g p.1 * g p.2
  have hK_meas : AEStronglyMeasurable K (volume.prod volume) := by
    have hm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) * ‖p.1 - p.2‖ ^ ((k : ℝ) - 2)) :=
      (((measurable_norm.comp measurable_fst).pow_const 2).sub
          ((measurable_norm.comp measurable_snd).pow_const 2)).mul
        (((measurable_fst.sub measurable_snd).norm).pow_const _)
    exact (hm.aestronglyMeasurable.mul
      (hg_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
      (hg_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hK_int : Integrable K (volume.prod volume) := by
    refine ((hg_int.mul_prod hg_int).const_mul ((2 : ℝ) ^ k)).mono' hK_meas
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [K]
    rw [norm_mul, norm_mul, Real.norm_eq_abs]
    calc
      |(‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) * ‖p.1 - p.2‖ ^ ((k : ℝ) - 2)| * ‖g p.1‖ * ‖g p.2‖
          ≤ (2 ^ k * (1 + ‖p.1‖ ^ k) * (1 + ‖p.2‖ ^ k)) * ‖g p.1‖ * ‖g p.2‖ := by
            gcongr; exact abs_sq_sub_sq_mul_rpow_le hk p.1 p.2
      _ = 2 ^ k * (((1 + ‖p.1‖ ^ k) * ‖g p.1‖) * ((1 + ‖p.2‖ ^ k) * ‖g p.2‖)) := by ring
  have hslice_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      ∫ y, K (x, y) = g x * ∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y := fun x ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [K]; ring
  have hleft_int : Integrable
      (fun x ↦ g x * ∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) volume := by
    simpa only [hslice_eq] using hK_int.integral_prod_left
  have hantisym : ∀ x y : EuclideanSpace ℝ (Fin n), K (y, x) = -K (x, y) := fun x y ↦ by
    dsimp only [K]; rw [norm_sub_rev y x]; ring
  have hdouble_eq : ∫ x, ∫ y, K (x, y) = -(∫ x, ∫ y, K (x, y)) := by
    calc
      ∫ x, ∫ y, K (x, y) = ∫ p, K p ∂(volume.prod volume) := (integral_prod K hK_int).symm
      _ = ∫ y, ∫ x, K (x, y) := integral_prod_symm K hK_int
      _ = ∫ x, ∫ y, -K (x, y) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          exact integral_congr_ae (Eventually.of_forall fun y ↦ hantisym x y)
      _ = -(∫ x, ∫ y, K (x, y)) := by simp_rw [integral_neg]
  refine ⟨hleft_int, ?_⟩
  have hzero : ∫ x, ∫ y, K (x, y) = 0 := by linarith
  simpa only [hslice_eq] using hzero

private theorem inner_gradient_mul_rpow_eq {n : ℕ} {α : ℝ}
    {Q u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ : ContDiff ℝ 1 Q) (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, ∇ (fun y ↦ Q y * (u y) ^ (1 - α)) x⟫_ℝ =
      ⟪x, ∇ Q x⟫_ℝ * (u x) ^ (1 - α) +
        (1 - α) * (Q x * (u x) ^ (-α)) * ⟪x, ∇ u x⟫_ℝ := by
  have hQd : HasFDerivAt Q (fderiv ℝ Q x) x :=
    (hQ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hud : HasFDerivAt u (fderiv ℝ u x) x :=
    (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (1 - α)) ((1 - α) * (u x) ^ ((1 - α) - 1)) (u x) :=
    Real.hasDerivAt_rpow_const (Or.inl (hu_pos x).ne')
  have hmul : HasFDerivAt (fun y ↦ Q y * (u y) ^ (1 - α))
      (Q x • (((1 - α) * (u x) ^ ((1 - α) - 1)) • fderiv ℝ u x) +
        (u x) ^ (1 - α) • fderiv ℝ Q x) x :=
    hQd.mul (hrpow.comp_hasFDerivAt x hud)
  have hgrad_h : ⟪x, ∇ (fun y ↦ Q y * (u y) ^ (1 - α)) x⟫_ℝ =
      fderiv ℝ (fun y ↦ Q y * (u y) ^ (1 - α)) x x := by
    simp [inner_gradient_right]
  have hgrad_Q : ⟪x, ∇ Q x⟫_ℝ = fderiv ℝ Q x x := by
    simp [inner_gradient_right]
  have hgrad_u : ⟪x, ∇ u x⟫_ℝ = fderiv ℝ u x x := by
    simp [inner_gradient_right]
  simp only [hgrad_h, hmul.fderiv, add_apply, smul_apply, smul_eq_mul, ← hgrad_Q, ← hgrad_u,
    show (1 - α) - 1 = -α by ring]
  ring

/-- Pohozaev-type integral identity on `ℝⁿ` (`n ≥ 2`, `n < 2m`, `α > 0`, `α ≠ 1`): if `Q ∈ C¹(ℝⁿ)`
satisfies the decay bound `|Q x| ≤ C (1 + ‖x‖)^{-n + (α - 1)(2m - n) - δ}` for some `δ > 0`, and
`u ∈ C¹(ℝⁿ)` is a positive solution to the integral equation
`u(x) = ∫ ‖x - y‖^{2m - n} Q(y) u(y)^{-α} dy` with growth `u(x) ≥ c (1 + ‖x‖)^{2m - n}` when
`α > 1` and `u(x) ≤ C (1 + ‖x‖)^{2m - n}` when `0 < α < 1`, then
`∫ ⟪x, ∇ Q x⟫ u(x)^{1 - α} = cAlpha m n α * ∫ Q(x) u(x)^{1 - α}` provided the left-hand integrand
is integrable. -/
theorem pohozaev_integral_identity {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    {Q u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ_diff : ContDiff ℝ 1 Q)
    (hQ_decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ x,
      |Q x| ≤ C * (1 + ‖x‖) ^ (-(n : ℝ) + (α - 1) * ((2 * m : ℝ) - n) - δ))
    (hu_pos : ∀ x, 0 < u x)
    (hu_diff : ContDiff ℝ 1 u)
    (hu_int_able : ∀ x, Integrable (fun y ↦ ‖x - y‖ ^ (2 * m - n : ℕ) * (Q y * (u y) ^ (-α))))
    (hu_eq : ∀ x, u x = ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * (Q y * (u y) ^ (-α)))
    (hu_growth :
      (1 < α → ∃ c : ℝ, 0 < c ∧ ∀ x, c * (1 + ‖x‖) ^ (2 * m - n : ℕ) ≤ u x) ∧
      (0 < α ∧ α < 1 → ∃ C : ℝ, 0 < C ∧ ∀ x, u x ≤ C * (1 + ‖x‖) ^ (2 * m - n : ℕ)))
    (hgradQ_int : Integrable (fun x ↦ ⟪x, ∇ Q x⟫_ℝ * (u x) ^ (1 - α))) :
    ∫ x, ⟪x, ∇ Q x⟫_ℝ * (u x) ^ (1 - α) =
      cAlpha m n α * ∫ x, Q x * (u x) ^ (1 - α) := by
  let k : ℕ := 2 * m - n
  have hn1 : 1 ≤ n := by omega
  have hk : 1 ≤ k := by omega
  have hcast : (k : ℝ) = (2 * m : ℝ) - n := by rw [Nat.cast_sub hnm.le]; push_cast; ring
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Q y * (u y) ^ (-α)
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Q x * (u x) ^ (1 - α)
  have hg_cont : Continuous g :=
    hQ_diff.continuous.mul (hu_diff.continuous.rpow_const fun x ↦ Or.inl (hu_pos x).ne')
  have hg_int : Integrable (fun y ↦ (1 + ‖y‖ ^ k) * ‖g y‖) volume :=
    integrable_weighted_of_riesz_integrable hn1 hg_cont.aestronglyMeasurable hu_int_able
  have hh_diff : ContDiff ℝ 1 h :=
    hQ_diff.mul (hu_diff.rpow_const_of_ne fun x ↦ (hu_pos x).ne')
  have hur_bound : ∃ B : ℝ, 0 < B ∧
      ∀ x, (u x) ^ (1 - α) ≤ B * (1 + ‖x‖) ^ ((k : ℝ) * (1 - α)) := by
    rcases lt_or_gt_of_ne hα1 with hα_lt | hα_gt
    · rcases hu_growth.2 ⟨hα0, hα_lt⟩ with ⟨C₁, hC₁, hu_ub⟩
      refine ⟨C₁ ^ (1 - α), Real.rpow_pos_of_pos hC₁ _, fun x ↦ ?_⟩
      have h1x : 0 < 1 + ‖x‖ := by positivity
      calc
        (u x) ^ (1 - α) ≤ (C₁ * (1 + ‖x‖) ^ k) ^ (1 - α) :=
          Real.rpow_le_rpow (hu_pos x).le (hu_ub x) (by linarith)
        _ = C₁ ^ (1 - α) * ((1 + ‖x‖) ^ (k : ℝ)) ^ (1 - α) := by
          rw [Real.mul_rpow hC₁.le (pow_nonneg h1x.le k), Real.rpow_natCast]
        _ = C₁ ^ (1 - α) * (1 + ‖x‖) ^ ((k : ℝ) * (1 - α)) := by rw [← Real.rpow_mul h1x.le]
    · rcases hu_growth.1 hα_gt with ⟨c, hc, hu_lb⟩
      refine ⟨c ^ (1 - α), Real.rpow_pos_of_pos hc _, fun x ↦ ?_⟩
      have h1x : 0 < 1 + ‖x‖ := by positivity
      calc
        (u x) ^ (1 - α) ≤ (c * (1 + ‖x‖) ^ k) ^ (1 - α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (hu_lb x) (by linarith)
        _ = c ^ (1 - α) * ((1 + ‖x‖) ^ (k : ℝ)) ^ (1 - α) := by
          rw [Real.mul_rpow hc.le (pow_nonneg h1x.le k), Real.rpow_natCast]
        _ = c ^ (1 - α) * (1 + ‖x‖) ^ ((k : ℝ) * (1 - α)) := by rw [← Real.rpow_mul h1x.le]
  have hh_decay : ∃ C' δ : ℝ, 0 < δ ∧ ∀ x, |h x| ≤ C' * (1 + ‖x‖) ^ (-(n : ℝ) - δ) := by
    rcases hQ_decay with ⟨C, δ, hδ, hQbd⟩
    rcases hur_bound with ⟨B, hB, hur⟩
    have hC0 : 0 ≤ C := by
      have h0 := hQbd 0
      simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at h0
      exact le_trans (abs_nonneg _) h0
    refine ⟨C * B, δ, hδ, fun x ↦ ?_⟩
    have h1x : 0 < 1 + ‖x‖ := by positivity
    rw [show |h x| = |Q x| * (u x) ^ (1 - α) by
      dsimp only [h]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hu_pos x) _)]]
    calc
      |Q x| * (u x) ^ (1 - α)
          ≤ (C * (1 + ‖x‖) ^ (-(n : ℝ) + (α - 1) * ((2 * m : ℝ) - n) - δ)) *
              (B * (1 + ‖x‖) ^ ((k : ℝ) * (1 - α))) :=
            mul_le_mul (hQbd x) (hur x) (Real.rpow_nonneg (hu_pos x).le _) (by positivity)
      _ = (C * B) * ((1 + ‖x‖) ^ (-(n : ℝ) + (α - 1) * ((2 * m : ℝ) - n) - δ) *
            (1 + ‖x‖) ^ ((k : ℝ) * (1 - α))) := by ring
      _ = (C * B) * (1 + ‖x‖) ^ (-(n : ℝ) - δ) := by
            rw [← Real.rpow_add h1x, hcast]; congr 2; ring
  have hh_int : Integrable h volume := by
    rcases hh_decay with ⟨C', δ, hδ, hbd⟩
    refine ((integrable_one_add_norm_rpow_neg hδ).const_mul C').mono'
      hh_diff.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; exact hbd x
  obtain ⟨hdouble_int, hdouble_zero⟩ :=
    integrable_and_zero_antisym_riesz_double hk hg_cont.aestronglyMeasurable hg_int
  have hgrad_h_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪x, ∇ h x⟫_ℝ =
        ⟪x, ∇ Q x⟫_ℝ * (u x) ^ (1 - α) +
          ((1 - α) * ((k : ℝ) / 2)) * h x +
          ((1 - α) * ((k : ℝ) / 2)) *
            (g x * ∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) := by
    intro x
    rw [inner_gradient_mul_rpow_eq hQ_diff hu_diff hu_pos x,
      inner_gradient_rieszPotential hn1 hnm hg_cont.aestronglyMeasurable hg_int hu_eq x, ← hcast]
    have hgu : g x * u x = h x := by
      dsimp only [g, h]
      rw [mul_assoc, ← Real.rpow_add_one (hu_pos x).ne']; congr 2; ring
    calc
      ⟪x, ∇ Q x⟫_ℝ * (u x) ^ (1 - α) +
          (1 - α) * g x *
            (((k : ℝ) / 2) * u x +
              ((k : ℝ) / 2) *
                ∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y)
          = ⟪x, ∇ Q x⟫_ℝ * (u x) ^ (1 - α) +
              ((1 - α) * ((k : ℝ) / 2)) * (g x * u x) +
              ((1 - α) * ((k : ℝ) / 2)) *
                (g x * ∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) := by ring
      _ = _ := by rw [hgu]
  have hgrad_h_int : Integrable (fun x ↦ ⟪x, ∇ h x⟫_ℝ) volume :=
    ((hgradQ_int.add (hh_int.const_mul ((1 - α) * ((k : ℝ) / 2)))).add
      (hdouble_int.const_mul ((1 - α) * ((k : ℝ) / 2)))).congr
      (Eventually.of_forall fun x ↦ (hgrad_h_eq x).symm)
  have hibp := integral_radial_div_univ_eq_zero_of_decay hn1 hh_diff hh_decay hgrad_h_int
  have hint_eq : ∫ x, ⟪x, ∇ h x⟫_ℝ =
      (∫ x, ⟪x, ∇ Q x⟫_ℝ * (u x) ^ (1 - α)) +
        ((1 - α) * ((k : ℝ) / 2)) * ∫ x, h x := by
    have h1 := hgradQ_int.add (hh_int.const_mul ((1 - α) * ((k : ℝ) / 2)))
    have h2 := hdouble_int.const_mul ((1 - α) * ((k : ℝ) / 2))
    calc
      ∫ x, ⟪x, ∇ h x⟫_ℝ
          = ∫ x, (⟪x, ∇ Q x⟫_ℝ * (u x) ^ (1 - α) + ((1 - α) * ((k : ℝ) / 2)) * h x +
              ((1 - α) * ((k : ℝ) / 2)) *
                (g x * ∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y)) := by
            simp_rw [hgrad_h_eq]
      _ = (∫ x, (⟪x, ∇ Q x⟫_ℝ * (u x) ^ (1 - α) + ((1 - α) * ((k : ℝ) / 2)) * h x)) +
            ∫ x, ((1 - α) * ((k : ℝ) / 2)) *
              (g x * ∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) :=
            integral_add h1 h2
      _ = (∫ x, ⟪x, ∇ Q x⟫_ℝ * (u x) ^ (1 - α)) +
            ((1 - α) * ((k : ℝ) / 2)) * ∫ x, h x := by
            rw [integral_add hgradQ_int (hh_int.const_mul _),
              integral_const_mul, integral_const_mul, hdouble_zero, mul_zero, add_zero]
  have hcoef : -(n : ℝ) - (1 - α) * ((k : ℝ) / 2) = cAlpha m n α := by
    rw [cAlpha_def, hcast]; ring
  calc
    ∫ x, ⟪x, ∇ Q x⟫_ℝ * (u x) ^ (1 - α)
        = (-(n : ℝ) - (1 - α) * ((k : ℝ) / 2)) * ∫ x, h x := by linarith
    _ = cAlpha m n α * ∫ x, h x := by rw [hcoef]

end Papers.arxiv_2307_05401

end
