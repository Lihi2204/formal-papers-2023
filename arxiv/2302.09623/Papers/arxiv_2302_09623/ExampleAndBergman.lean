module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Miodrag Mateljević,
   "Estimates of partial derivatives for harmonic functions on the unit disc", arXiv:2302.09623,
   https://arxiv.org/abs/2302.09623v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09623.IntegralRepAndMain
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Example 3.2 and Theorem B (Bergman Space Partial Derivative Estimates)

This module proves Example 3.2 and Theorem B from Sections 2 and 3 of
Adel Khalfallah and Miodrag Mateljević, *Estimates of partial derivatives for harmonic functions on
the unit disc* (`arXiv:2302.09623v1`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2302_09623

local instance instProbUnitCircleEB :
    IsProbabilityMeasure Complex.unitCircleMeasure :=
  Complex.isProbabilityMeasure_unitCircleMeasure

/-! ### Measure-zero transfer between `Complex.unitCircleMeasure` and `ℝ` -/

private lemma ae_unitCircleMeasure_iff_ae_real {P : ℂ → Prop} :
    (∀ᵐ w ∂Complex.unitCircleMeasure, P w) ↔
      ∀ᵐ θ : ℝ ∂volume, P (Complex.unitCircleParam θ) := by
  rw [ae_unitCircleMeasure_iff_unitAddCircle, ae_iff, ← AddCircle.volume_preimage_coe_eq_zero_iff,
    ae_iff]
  have hpre : (((↑) : ℝ → UnitAddCircle) ⁻¹' {s : UnitAddCircle | ¬ P (toUnitCircle s)}) =
      (fun u : ℝ ↦ 2 * Real.pi * u) ⁻¹' {θ : ℝ | ¬ P (Complex.unitCircleParam θ)} := by
    ext u
    simp only [mem_preimage, mem_ofPred_eq, toUnitCircle_mk]
  rw [hpre, Real.volume_preimage_mul_left Real.two_pi_pos.ne', mul_eq_zero]
  have hne : ENNReal.ofReal |(2 * Real.pi)⁻¹| ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero Real.two_pi_pos.ne'))
  exact or_iff_right hne

private lemma ae_real_of_off_pi_multiples {Q : ℝ → Prop}
    (hQ : ∀ θ : ℝ, (∀ k : ℤ, θ ≠ (k : ℝ) * Real.pi) → Q θ) :
    ∀ᵐ θ : ℝ ∂volume, Q θ := by
  rw [ae_iff]
  refine measure_mono_null (t := range fun k : ℤ ↦ (k : ℝ) * Real.pi) ?_
    ((countable_range _).measure_zero volume)
  intro θ hnot
  by_contra hmem
  exact hnot (hQ θ fun k hk ↦ hmem ⟨k, hk.symm⟩)

private lemma integrable_rieszKernel_mul_bp {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun w ↦ (1 - z * conj w)⁻¹ * φ w) Complex.unitCircleMeasure := by
  have hconj_cont : Continuous (conj : ℂ → ℂ) := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
  have hK : ContinuousOn (fun w : ℂ ↦ (1 - z * conj w)⁻¹) Complex.unitCircleSet := by
    rw [Complex.unitCircleSet_def]
    refine (continuousOn_const.sub
      (continuousOn_const.mul hconj_cont.continuousOn)).inv₀ fun w hw h0 ↦ ?_
    dsimp only [Pi.sub_apply, Pi.mul_apply] at h0
    have h1 : ‖z * conj w‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hw, mul_one] at h1
    exact (mem_ball_zero_iff.mp hz).ne h1
  obtain ⟨MK, hMK⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK
  refine (hφ.norm.const_mul MK).mono'
    ((Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
      (hK.comp_continuous Complex.continuous_unitCircleParam
        Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable).mul
      hφ.aestronglyMeasurable) ?_
  filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hMK w hw) (norm_nonneg _)

private lemma differentiableOn_partials_bp {F : ℂ → ℂ}
    (hF : Integrable F Complex.unitCircleMeasure) :
    DifferentiableOn ℂ (Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral F))
        (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ
        (fun z ↦ conj (Complex.planarWirtingerDerivBar (Complex.complexPoissonIntegral F) z))
        (ball (0 : ℂ) 1) := by
  have hf := harmonicOnNhd_complexPoissonIntegral_of_integrable hF
  refine ⟨?_, ?_⟩
  · exact ((Complex.analyticOnNhd_harmonicAnalyticPart hf).deriv.congr isOpen_ball fun z hz ↦
      Complex.deriv_harmonicAnalyticPart hf hz).differentiableOn
  · exact ((Complex.analyticOnNhd_harmonicCoanalyticPart hf).deriv.congr isOpen_ball fun z hz ↦
      Complex.deriv_harmonicCoanalyticPart hf hz).differentiableOn

private lemma planarWirtingerDeriv_conj_comp_bp (g : ℂ → ℂ) (z : ℂ) :
    Complex.planarWirtingerDeriv (fun ζ ↦ conj (g ζ)) z =
      conj (Complex.planarWirtingerDerivBar g z) := by
  by_cases hg : DifferentiableAt ℝ g z
  · have hc : DifferentiableAt ℝ (conj : ℂ → ℂ) (g z) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt
    change Complex.planarWirtingerDeriv (conj ∘ g) z = _
    rw [Complex.planarWirtingerDeriv_comp hc hg,
      Complex.planarWirtingerDeriv_conj, Complex.planarWirtingerDerivBar_conj, zero_mul, zero_add,
      one_mul]
  · have hgc : ¬ DifferentiableAt ℝ (fun ζ ↦ conj (g ζ)) z := fun h ↦ hg (by
      have hc : DifferentiableAt ℝ (conj : ℂ → ℂ) (conj (g z)) :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt
      exact (hc.comp z h).congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ by simp))
    simp [Complex.planarWirtingerDeriv_eq_fderiv, Complex.planarWirtingerDerivBar_eq_fderiv,
      fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hgc]

/-! ### Example 3.2 (`main.tex:636-652`) -/

/-- The boundary function $F(w) := |\arg w|$ of **Example 3.2** (`main.tex:639`), satisfying
$F(e^{i\theta}) = |\theta|$ for all $\theta \in [-\pi, \pi]$. -/
noncomputable def example32Boundary (w : ℂ) : ℂ :=
  ((|Complex.arg w| : ℝ) : ℂ)

theorem example32Boundary_apply (w : ℂ) :
    example32Boundary w = ((|Complex.arg w| : ℝ) : ℂ) := by rfl

/-- Evaluation of `example32Boundary` on $e^{i\theta}$ for $\theta \in [-\pi, \pi]$:
$F(e^{i\theta}) = |\theta|$. -/
theorem example32Boundary_exp_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    example32Boundary (Complex.exp (Complex.I * (θ : ℂ))) = ((|θ| : ℝ) : ℂ) := by
  rw [example32Boundary_apply, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
  rcases eq_or_lt_of_le hθ.1 with rfl | hgt
  · have hexp : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      calc
        Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I)
            = Complex.exp ((Real.pi : ℂ) * Complex.I - (2 * Real.pi : ℂ) * Complex.I) := by
              congr 1; push_cast; ring
        _ = Complex.exp ((Real.pi : ℂ) * Complex.I) /
              Complex.exp ((2 * Real.pi : ℂ) * Complex.I) := Complex.exp_sub _ _
        _ = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
              rw [Complex.exp_two_pi_mul_I, div_one]
    rw [hexp, Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], le_rfl⟩, abs_neg]
  · rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨hgt, hθ.2⟩]

private lemma example32Boundary_exp_of_mem_Icc_two_pi {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    example32Boundary (Complex.exp (Complex.I * (t : ℂ))) =
      ((Real.pi - |t - Real.pi| : ℝ) : ℂ) := by
  rcases le_or_gt t Real.pi with hle | hgt
  · rw [example32Boundary_exp_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], hle⟩]
    congr 1
    rw [abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · have hexp : Complex.exp (Complex.I * (t : ℂ)) =
        Complex.exp (Complex.I * ((t - 2 * Real.pi : ℝ) : ℂ)) := by
      calc
        Complex.exp (Complex.I * (t : ℂ))
            = Complex.exp (Complex.I * ((t - 2 * Real.pi : ℝ) : ℂ) +
                (2 * Real.pi : ℂ) * Complex.I) := by
              congr 1; push_cast; ring
        _ = Complex.exp (Complex.I * ((t - 2 * Real.pi : ℝ) : ℂ)) *
              Complex.exp ((2 * Real.pi : ℂ) * Complex.I) := Complex.exp_add _ _
        _ = Complex.exp (Complex.I * ((t - 2 * Real.pi : ℝ) : ℂ)) := by
              rw [Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, example32Boundary_exp_of_mem_Icc ⟨by linarith, by linarith [ht.2]⟩]
    congr 1
    rw [abs_of_nonpos (by linarith [ht.2]), abs_of_pos (sub_pos.mpr hgt)]
    ring

/-- The boundary function $F(w) = |\arg w|$ of Example 3.2 is absolutely continuous on $\mathbb{T}$
(`main.tex:639`). -/
theorem isBoundaryAC_example32Boundary : IsBoundaryAC example32Boundary := by
  rw [isBoundaryAC_iff]
  let g : ℝ → ℂ := fun t ↦ ((Real.pi - |t - Real.pi| : ℝ) : ℂ)
  have hlip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
    dsimp only [g]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show Real.pi - |x - Real.pi| - (Real.pi - |y - Real.pi|) =
        |y - Real.pi| - |x - Real.pi| by ring]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [abs_sub_comm]; congr 1; ring)
  refine ((hlip.lipschitzOnWith (s := uIcc 0 (2 * Real.pi))).absolutelyContinuousOnInterval).congr
    ?_
  intro t ht
  rw [uIcc_of_le Real.two_pi_pos.le] at ht
  exact (example32Boundary_exp_of_mem_Icc_two_pi ht).symm

/-- On $(0, \pi)$, the angular derivative of `example32Boundary` equals $1$ (`main.tex:640`). -/
theorem boundaryAngularDeriv_example32Boundary_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    boundaryAngularDeriv example32Boundary (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [boundaryAngularDeriv_def]
  set δ : ℝ := min θ (Real.pi - θ)
  have hδ : 0 < δ := lt_min hθ.1 (sub_pos.mpr hθ.2)
  have hev : (fun t : ℝ ↦ example32Boundary
        (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (t : ℂ)))) =ᶠ[𝓝 0]
      fun t : ℝ ↦ ((θ + t : ℝ) : ℂ) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [mem_ball, Real.dist_eq, sub_zero] at ht
    have h1 : 0 < θ + t := by linarith [(abs_lt.mp (ht.trans_le (min_le_left _ _))).1]
    have h2 : θ + t < Real.pi := by linarith [(abs_lt.mp (ht.trans_le (min_le_right _ _))).2]
    rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + Complex.I * (t : ℂ) =
      Complex.I * ((θ + t : ℝ) : ℂ) by push_cast; ring,
      example32Boundary_exp_of_mem_Icc ⟨by linarith [Real.pi_pos], h2.le⟩, abs_of_pos h1]
  have hd : HasDerivAt (fun t : ℝ ↦ ((θ + t : ℝ) : ℂ)) 1 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add θ).ofReal_comp)
  exact (hd.congr_of_eventuallyEq hev).deriv

/-- On $(-\pi, 0)$, the angular derivative of `example32Boundary` equals $-1$ (`main.tex:640`). -/
theorem boundaryAngularDeriv_example32Boundary_neg {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) 0) :
    boundaryAngularDeriv example32Boundary (Complex.exp (Complex.I * (θ : ℂ))) = -1 := by
  rw [boundaryAngularDeriv_def]
  set δ : ℝ := min (-θ) (θ + Real.pi)
  have hδ : 0 < δ := lt_min (neg_pos.mpr hθ.2) (by linarith [hθ.1])
  have hev : (fun t : ℝ ↦ example32Boundary
        (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (t : ℂ)))) =ᶠ[𝓝 0]
      fun t : ℝ ↦ ((-(θ + t) : ℝ) : ℂ) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [mem_ball, Real.dist_eq, sub_zero] at ht
    have h1 : θ + t < 0 := by linarith [(abs_lt.mp (ht.trans_le (min_le_left _ _))).2]
    have h2 : -Real.pi < θ + t := by linarith [(abs_lt.mp (ht.trans_le (min_le_right _ _))).1]
    rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + Complex.I * (t : ℂ) =
      Complex.I * ((θ + t : ℝ) : ℂ) by push_cast; ring,
      example32Boundary_exp_of_mem_Icc ⟨h2.le, by linarith [Real.pi_pos]⟩, abs_of_neg h1]
  have hd : HasDerivAt (fun t : ℝ ↦ ((-(θ + t) : ℝ) : ℂ)) (-1) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).const_add θ).neg).ofReal_comp)
  exact (hd.congr_of_eventuallyEq hev).deriv

private lemma boundaryAngularDeriv_example32Boundary_off_pi {θ : ℝ}
    (hθ : ∀ k : ℤ, θ ≠ (k : ℝ) * Real.pi) :
    ‖boundaryAngularDeriv example32Boundary (Complex.unitCircleParam θ)‖ = 1 := by
  set n : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  set φ : ℝ := θ - (2 * (n : ℝ)) * Real.pi
  have hφ_ge : -Real.pi ≤ φ := by
    have hle := Int.floor_le ((θ + Real.pi) / (2 * Real.pi))
    have hm := mul_le_mul_of_nonneg_right hle Real.two_pi_pos.le
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hm
    dsimp only [φ, n]; linarith
  have hφ_lt : φ < Real.pi := by
    have hlt := Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi))
    have hm := mul_lt_mul_of_pos_right hlt Real.two_pi_pos
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hm
    dsimp only [φ, n]; linarith
  have hφ_ne_neg_pi : φ ≠ -Real.pi := fun heq ↦ hθ (2 * n - 1) (by
    dsimp only [φ] at heq; push_cast; linarith)
  have hφ_ne_zero : φ ≠ 0 := fun heq ↦ hθ (2 * n) (by
    dsimp only [φ] at heq; push_cast; linarith)
  have hexp : Complex.unitCircleParam θ = Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [Complex.unitCircleParam_def]
    calc
      Complex.exp (Complex.I * (θ : ℂ))
          = Complex.exp (Complex.I * (φ : ℂ) + (n : ℤ) * ((2 * Real.pi : ℂ) * Complex.I)) := by
            congr 1; dsimp only [φ]; push_cast; ring
      _ = Complex.exp (Complex.I * (φ : ℂ)) *
            (Complex.exp ((2 * Real.pi : ℂ) * Complex.I)) ^ n := by
            rw [Complex.exp_add, Complex.exp_int_mul]
      _ = Complex.exp (Complex.I * (φ : ℂ)) := by
            rw [Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  rw [hexp]
  rcases lt_or_gt_of_ne hφ_ne_zero with hneg | hpos
  · rw [boundaryAngularDeriv_example32Boundary_neg ⟨lt_of_le_of_ne hφ_ge hφ_ne_neg_pi.symm, hneg⟩]
    simp
  · rw [boundaryAngularDeriv_example32Boundary_pos ⟨hpos, hφ_lt⟩]
    simp

/-- The angular derivative $\dot{F}$ of `example32Boundary` belongs to $L^\infty(\mathbb{T})$ with
$\|\dot{F}\|_{L^\infty} = 1$ (`main.tex:637, 639`). -/
theorem memLp_top_example32Boundary :
    MemLp (boundaryAngularDeriv example32Boundary) ⊤ Complex.unitCircleMeasure ∧
      circleLpNorm ⊤ (boundaryAngularDeriv example32Boundary) = 1 := by
  have hae : ∀ᵐ w ∂Complex.unitCircleMeasure,
      ‖boundaryAngularDeriv example32Boundary w‖ = 1 :=
    ae_unitCircleMeasure_iff_ae_real.mpr
      (ae_real_of_off_pi_multiples fun _ h ↦ boundaryAngularDeriv_example32Boundary_off_pi h)
  have hm := isBoundaryAC_example32Boundary.integrable_boundaryAngularDeriv.aestronglyMeasurable
  have hmem : MemLp (boundaryAngularDeriv example32Boundary) ⊤ Complex.unitCircleMeasure :=
    memLp_top_of_bound hm 1 (hae.mono fun _ hw ↦ hw.le)
  refine ⟨hmem, ?_⟩
  rw [circleLpNorm_def]
  have heq : eLpNorm (boundaryAngularDeriv example32Boundary) ⊤ Complex.unitCircleMeasure =
      eLpNorm (fun _ : ℂ ↦ (1 : ℂ)) ⊤ Complex.unitCircleMeasure :=
    eLpNorm_congr_norm_ae hm aestronglyMeasurable_const (hae.mono fun _ hw ↦ by simpa using hw)
  rw [heq, eLpNorm_const _ ENNReal.top_ne_zero (IsProbabilityMeasure.ne_zero _)]
  simp

private lemma log_one_add_div_one_sub {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.log ((1 + z) / (1 - z)) = Complex.log (1 + z) - Complex.log (1 - z) := by
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre_add : 0 < (1 + z).re := by
    have h := Complex.abs_re_le_norm z
    simp only [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp h).1]
  have hre_sub : 0 < (1 - z).re := by
    have h := Complex.abs_re_le_norm z
    simp only [Complex.sub_re, Complex.one_re]
    linarith [(abs_le.mp h).2]
  have h1z_ne : 1 + z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre_add; linarith
  have h1mz_ne : 1 - z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre_sub; linarith
  have harg1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_add))
  have harg2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_sub))
  have harg_ne_pi : (1 - z).arg ≠ Real.pi := by linarith [harg2.2]
  have harg_inv : ((1 - z)⁻¹).arg = -(1 - z).arg := by
    simp [Complex.arg_inv, harg_ne_pi]
  rw [div_eq_mul_inv, Complex.log_mul h1z_ne (inv_ne_zero h1mz_ne)
      (by rw [harg_inv]; exact ⟨by linarith, by linarith⟩),
    Complex.log_inv (1 - z) harg_ne_pi]
  ring

private lemma hasSum_example32_odd_series {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (2 : ℂ) * (z ^ (2 * n + 1) / (2 * n + 1 : ℂ)))
      (Complex.log ((1 + z) / (1 - z))) := by
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [log_one_add_div_one_sub hz]
  have hs1 := Complex.hasSum_taylorSeries_neg_log' hnorm
  have hs2 := Complex.hasSum_taylorSeries_neg_log' (z := -z) (by simpa using hnorm)
  have hdiff : HasSum (fun k : ℕ ↦ z ^ (k + 1) / (k + 1 : ℂ) - (-z) ^ (k + 1) / (k + 1 : ℂ))
      (Complex.log (1 + z) - Complex.log (1 - z)) := by
    simpa [sub_eq_add_neg, add_comm] using hs1.sub hs2
  have hsum_norm : Summable (fun n : ℕ ↦ ‖(2 : ℂ) * (z ^ (2 * n + 1) / (2 * n + 1 : ℂ))‖) := by
    have hgeom : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n) :=
      summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg z])
    refine (hgeom.mul_left 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, Complex.norm_ofNat, norm_div, norm_pow, pow_add, pow_one, pow_mul]
    have hden : (1 : ℝ) ≤ ‖(2 * n + 1 : ℂ)‖ := by
      have : ((2 * n + 1 : ℕ) : ℂ) = (2 * n + 1 : ℂ) := by push_cast; ring
      rw [← this, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos (2 * n)
    have h1 : (‖z‖ ^ 2) ^ n * ‖z‖ / ‖(2 * n + 1 : ℂ)‖ ≤ (‖z‖ ^ 2) ^ n * 1 := by
      calc
        (‖z‖ ^ 2) ^ n * ‖z‖ / ‖(2 * n + 1 : ℂ)‖
            ≤ (‖z‖ ^ 2) ^ n * ‖z‖ / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
        _ ≤ (‖z‖ ^ 2) ^ n * 1 := by
              rw [div_one]
              exact mul_le_mul_of_nonneg_left hnorm.le (by positivity)
    linarith
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm]
  have hpair : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (2 : ℂ) * (z ^ (2 * n + 1) / (2 * n + 1 : ℂ))) =
        ∑ k ∈ Finset.range (2 * N),
          (z ^ (k + 1) / (k + 1 : ℂ) - (-z) ^ (k + 1) / (k + 1 : ℂ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      have heven : (-z) ^ (2 * N + 1 + 1) = z ^ (2 * N + 1 + 1) := by
        rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring, pow_mul, neg_sq, ← pow_mul]
      have hodd : (-z) ^ (2 * N + 1) = -(z ^ (2 * N + 1)) := by
        rw [pow_add, pow_mul, neg_sq, ← pow_mul, pow_one, mul_neg, ← pow_succ]
      rw [heven, sub_self, add_zero, hodd]
      push_cast
      ring
  simp_rw [hpair]
  exact hdiff.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun N : ℕ ↦ Nat.le_mul_of_pos_left N two_pos) tendsto_id)

private lemma rieszProj_example32_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    boundaryRieszProj (boundaryAngularDeriv example32Boundary) z =
      -(Complex.I / Real.pi) * Complex.log ((1 + z) / (1 - z)) := by
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [boundaryRieszProj_def, Complex.integral_unitCircleMeasure_eq]
  have hint_all : IntervalIntegrable
      (fun θ : ℝ ↦ (1 - z * conj (Complex.unitCircleParam θ))⁻¹ *
        boundaryAngularDeriv example32Boundary (Complex.unitCircleParam θ))
      volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    let g0 : ℂ → ℂ := fun w ↦
      (1 - z * conj w)⁻¹ * boundaryAngularDeriv example32Boundary w
    exact (Complex.integrable_unitCircleMeasure_iff (f := g0)).mp
      (integrable_rieszKernel_mul_bp
        isBoundaryAC_example32Boundary.integrable_boundaryAngularDeriv hz)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le Real.two_pi_pos.le]; exact
      ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)))
    (hint_all.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le Real.two_pi_pos.le]; exact
      ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)))).symm
  have hI1 : (∫ θ in (0 : ℝ)..Real.pi,
        (1 - z * conj (Complex.unitCircleParam θ))⁻¹ *
          boundaryAngularDeriv example32Boundary (Complex.unitCircleParam θ)) =
      ∫ t in (0 : ℝ)..Real.pi, (1 - z * Complex.exp (-Complex.I * (t : ℂ)))⁻¹ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_real_of_off_pi_multiples fun θ hθ ↦ hθ] with t ht hmem
    rw [uIoc_of_le Real.pi_pos.le] at hmem
    have hlt_pi : t < Real.pi := lt_of_le_of_ne hmem.2 fun heq ↦ ht 1 (by simp [heq])
    rw [Complex.unitCircleParam_def, boundaryAngularDeriv_example32Boundary_pos ⟨hmem.1, hlt_pi⟩,
      mul_one, ← Complex.exp_conj]
    simp
  have hI2 : (∫ θ in Real.pi..(2 * Real.pi),
        (1 - z * conj (Complex.unitCircleParam θ))⁻¹ *
          boundaryAngularDeriv example32Boundary (Complex.unitCircleParam θ)) =
      -(∫ t in (0 : ℝ)..Real.pi, (1 - z * Complex.exp (Complex.I * (t : ℂ)))⁻¹) := by
    have h1 : (∫ θ in Real.pi..(2 * Real.pi),
          (1 - z * conj (Complex.unitCircleParam θ))⁻¹ *
            boundaryAngularDeriv example32Boundary (Complex.unitCircleParam θ)) =
        ∫ θ in Real.pi..(2 * Real.pi), -(1 - z * Complex.exp (-Complex.I * (θ : ℂ)))⁻¹ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_real_of_off_pi_multiples fun θ hθ ↦ hθ] with t ht hmem
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hmem
      have hlt_2pi : t < 2 * Real.pi :=
        lt_of_le_of_ne hmem.2 fun heq ↦ ht 2 (by push_cast; linarith)
      have hexp : Complex.unitCircleParam t =
          Complex.exp (Complex.I * ((t - 2 * Real.pi : ℝ) : ℂ)) := by
        rw [Complex.unitCircleParam_def]
        calc
          Complex.exp (Complex.I * (t : ℂ))
              = Complex.exp (Complex.I * ((t - 2 * Real.pi : ℝ) : ℂ) +
                  (2 * Real.pi : ℂ) * Complex.I) := by congr 1; push_cast; ring
          _ = Complex.exp (Complex.I * ((t - 2 * Real.pi : ℝ) : ℂ)) *
                Complex.exp ((2 * Real.pi : ℂ) * Complex.I) := Complex.exp_add _ _
          _ = Complex.exp (Complex.I * ((t - 2 * Real.pi : ℝ) : ℂ)) := by
                rw [Complex.exp_two_pi_mul_I, mul_one]
      have hang : boundaryAngularDeriv example32Boundary (Complex.unitCircleParam t) = -1 := by
        rw [hexp]
        exact boundaryAngularDeriv_example32Boundary_neg ⟨by linarith [hmem.1], by linarith⟩
      rw [hang, Complex.unitCircleParam_def, ← Complex.exp_conj]
      simp
    rw [h1, intervalIntegral.integral_neg, neg_inj]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (1 - z * Complex.exp (Complex.I * (u : ℂ)))⁻¹) (2 * Real.pi)
      (a := Real.pi) (b := 2 * Real.pi)
    rw [sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp : Complex.exp (Complex.I * ((2 * Real.pi - t : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ)) := by
      calc
        Complex.exp (Complex.I * ((2 * Real.pi - t : ℝ) : ℂ))
            = Complex.exp (-Complex.I * (t : ℂ) + (2 * Real.pi : ℂ) * Complex.I) := by
              congr 1; push_cast; ring
        _ = Complex.exp (-Complex.I * (t : ℂ)) *
              Complex.exp ((2 * Real.pi : ℂ) * Complex.I) := Complex.exp_add _ _
        _ = Complex.exp (-Complex.I * (t : ℂ)) := by rw [Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hint_m : IntervalIntegrable
      (fun t : ℝ ↦ (1 - z * Complex.exp (-Complex.I * (t : ℂ)))⁻¹) volume 0 Real.pi := by
    refine Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) fun t h0 ↦ ?_) _ _
    have hn : ‖z * Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
      rw [(sub_eq_zero.mp h0).symm, norm_one]
    have he : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
      rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-t)
    rw [norm_mul, he, mul_one] at hn
    exact hnorm.ne hn
  have hint_p : IntervalIntegrable
      (fun t : ℝ ↦ (1 - z * Complex.exp (Complex.I * (t : ℂ)))⁻¹) volume 0 Real.pi := by
    refine Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) fun t h0 ↦ ?_) _ _
    have hn : ‖z * Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [(sub_eq_zero.mp h0).symm, norm_one]
    have he : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring]
      exact Complex.norm_exp_ofReal_mul_I t
    rw [norm_mul, he, mul_one] at hn
    exact hnorm.ne hn
  let Φ : ℝ → ℂ := fun t ↦
    Complex.log (1 - z * Complex.exp (-Complex.I * (t : ℂ))) +
      Complex.log (1 - z * Complex.exp (Complex.I * (t : ℂ)))
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
      (Complex.I * ((1 - z * Complex.exp (-Complex.I * (t : ℂ)))⁻¹ -
        (1 - z * Complex.exp (Complex.I * (t : ℂ)))⁻¹)) t := by
    intro t
    have hslit_m : 1 - z * Complex.exp (-Complex.I * (t : ℂ)) ∈ Complex.slitPlane := by
      rw [sub_eq_add_neg]
      refine Complex.mem_slitPlane_of_norm_lt_one ?_
      rw [norm_neg, norm_mul, show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hnorm
    have hslit_p : 1 - z * Complex.exp (Complex.I * (t : ℂ)) ∈ Complex.slitPlane := by
      rw [sub_eq_add_neg]
      refine Complex.mem_slitPlane_of_norm_lt_one ?_
      rw [norm_neg, norm_mul, show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hnorm
    have hne_m := Complex.slitPlane_ne_zero hslit_m
    have hne_p := Complex.slitPlane_ne_zero hslit_p
    have hd_m : HasDerivAt (fun u : ℝ ↦ 1 - z * Complex.exp (-Complex.I * (u : ℂ)))
        (Complex.I * z * Complex.exp (-Complex.I * (t : ℂ))) t := by
      have hl : HasDerivAt (fun w : ℂ ↦ -Complex.I * w) (-Complex.I) (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul (-Complex.I)
      have he := (Complex.hasDerivAt_exp (-Complex.I * (t : ℂ))).comp (t : ℂ) hl
      exact (((he.const_mul z).const_sub (1 : ℂ)).congr_deriv (by ring)).comp_ofReal
    have hd_p : HasDerivAt (fun u : ℝ ↦ 1 - z * Complex.exp (Complex.I * (u : ℂ)))
        (-(Complex.I * z * Complex.exp (Complex.I * (t : ℂ)))) t := by
      have hl : HasDerivAt (fun w : ℂ ↦ Complex.I * w) Complex.I (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul Complex.I
      have he := (Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).comp (t : ℂ) hl
      exact (((he.const_mul z).const_sub (1 : ℂ)).congr_deriv (by ring)).comp_ofReal
    have hne_m' : 1 - z * Complex.exp (-(Complex.I * (t : ℂ))) ≠ 0 := by rwa [← neg_mul]
    refine ((hd_m.clog_real hslit_m).add (hd_p.clog_real hslit_p)).congr_deriv ?_
    field_simp [hne_m, hne_m', hne_p]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hΦ_deriv t) ((hint_m.sub hint_p).const_mul Complex.I)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hΦ_diff : Φ Real.pi - Φ 0 = 2 * Complex.log ((1 + z) / (1 - z)) := by
    have he_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    have he_mpi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    dsimp only [Φ]
    rw [he_pi, he_mpi, log_one_add_div_one_sub hz]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_neg, sub_neg_eq_add]
    ring
  rw [hΦ_diff] at hftc
  have hint_diff : (∫ t in (0 : ℝ)..Real.pi,
        (1 - z * Complex.exp (-Complex.I * (t : ℂ)))⁻¹ -
          (1 - z * Complex.exp (Complex.I * (t : ℂ)))⁻¹) =
      -(2 * Complex.I) * Complex.log ((1 + z) / (1 - z)) := by
    exact mul_left_cancel₀ Complex.I_ne_zero (by
      rw [hftc, show Complex.I * (-(2 * Complex.I) * Complex.log ((1 + z) / (1 - z))) =
        -(2 * (Complex.I * Complex.I)) * Complex.log ((1 + z) / (1 - z)) by ring,
        Complex.I_mul_I]
      ring)
  rw [hsplit, hI1, hI2, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hint_m hint_p,
    hint_diff, Complex.real_smul]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp [hpi_ne]

private lemma norm_one_sub_div_one_add_exp {θ : ℝ}
    (hθ : ∀ k : ℤ, θ ≠ (k : ℝ) * Real.pi) :
    ‖1 - Complex.unitCircleParam θ‖ / ‖1 + Complex.unitCircleParam θ‖ =
      |Real.tan (θ / 2)| := by
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := fun hs ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
    exact hθ (2 * k) (by push_cast; linarith)
  have hcos_ne : Real.cos (θ / 2) ≠ 0 := fun hc ↦ by
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc
    exact hθ (2 * k + 1) (by push_cast; linarith)
  rw [Complex.unitCircleParam_def]
  have hhalf : Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hinv : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show ((θ / 2 : ℝ) : ℂ) * Complex.I +
      (-((θ / 2 : ℝ) : ℂ) * Complex.I) = 0 by ring, Complex.exp_zero]
  have hsin_eq : -2 * Complex.I * (Real.sin (θ / 2) : ℂ) =
      Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  have hcos_eq : 2 * (Real.cos (θ / 2) : ℂ) =
      Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.cos]
    field_simp
    ring
  have h1m : 1 - Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        (-2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    rw [hsin_eq, mul_sub, hinv, ← hhalf]
  have h1p : 1 + Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        (2 * (Real.cos (θ / 2) : ℂ)) := by
    rw [hcos_eq, mul_add, hinv, ← hhalf]
  simp only [h1m, h1p, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_one]
  rw [mul_div_mul_left _ _ two_ne_zero, Real.tan_eq_sin_div_cos, abs_div]

/-- **Example 3.2** (`main.tex:636-652`): for $F = \text{example32Boundary}$ ($F(e^{i\theta}) =
|\theta|$ on $[-\pi, \pi]$) and $f = P[F]$:
1. $F$ is absolutely continuous on $\mathbb{T}$ with $\dot{F} \in L^\infty(\mathbb{T})$,
2. for all $z \in \mathbb{D}$,
   $i z f_z(z) = -\frac{2i}{\pi} \sum_{n \ge 0} \frac{z^{2n+1}}{2n+1} =
   -\frac{i}{\pi} \log\frac{1+z}{1-z}$ and
   $2 i z f_z(z) = -\frac{2i}{\pi} \log\frac{1+z}{1-z}$,
3. $\|f_z(r)\| \to \infty$ as $r \to 1^-$,
4. neither $f_z$ nor $\overline{f_{\bar{z}}}$ belongs to $H^\infty(\mathbb{D})$ or
   $\mathcal{B}^\infty(\mathbb{D})$ (nor does $f_{\bar{z}}$ belong to $\mathcal{B}^\infty$), and
5. $H(\dot{F})(e^{i\theta}) = \frac{2}{\pi} \ln|\tan(\theta/2)|$ for Lebesgue-a.e.
   $\theta \in \mathbb{R}$, with $H(\dot{F}) \notin L^\infty(\mathbb{T})$. -/
theorem example3_2_partials_and_hilbert :
    let F : ℂ → ℂ := example32Boundary
    let f : ℂ → ℂ := Complex.complexPoissonIntegral F
    IsBoundaryAC F ∧
      MemLp (boundaryAngularDeriv F) ⊤ Complex.unitCircleMeasure ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ -(2 * Complex.I / Real.pi) * (z ^ (2 * n + 1) / (2 * n + 1 : ℂ)))
            (Complex.I * z * Complex.planarWirtingerDeriv f z) ∧
          Complex.I * z * Complex.planarWirtingerDeriv f z =
            -(Complex.I / Real.pi) * Complex.log ((1 + z) / (1 - z)) ∧
          2 * Complex.I * z * Complex.planarWirtingerDeriv f z =
            -(2 * Complex.I / Real.pi) * Complex.log ((1 + z) / (1 - z))) ∧
      Tendsto (fun r : ℝ ↦ ‖Complex.planarWirtingerDeriv f (r : ℂ)‖) (𝓝[<] 1) atTop ∧
      ¬ MemAnalyticHardy ⊤ (Complex.planarWirtingerDeriv f) ∧
      ¬ MemAnalyticHardy ⊤ (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) ∧
      ¬ MemBergman ⊤ (Complex.planarWirtingerDeriv f) ∧
      ¬ MemBergman ⊤ (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) ∧
      ¬ MemLp (Complex.planarWirtingerDerivBar f) ⊤ (volume.restrict (ball (0 : ℂ) 1)) ∧
      (∀ᵐ θ : ℝ ∂volume,
        circleHilbertTransform (boundaryAngularDeriv F) (Complex.unitCircleParam θ) =
          (((2 / Real.pi) * Real.log |Real.tan (θ / 2)| : ℝ) : ℂ)) ∧
      ¬ MemLp (circleHilbertTransform (boundaryAngularDeriv F)) ⊤ Complex.unitCircleMeasure := by
  intro F f
  have hAC : IsBoundaryAC F := isBoundaryAC_example32Boundary
  have hMem : MemLp (boundaryAngularDeriv F) ⊤ Complex.unitCircleMeasure :=
    memLp_top_example32Boundary.1
  have hform : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ -(2 * Complex.I / Real.pi) * (z ^ (2 * n + 1) / (2 * n + 1 : ℂ)))
          (Complex.I * z * Complex.planarWirtingerDeriv f z) ∧
        Complex.I * z * Complex.planarWirtingerDeriv f z =
          -(Complex.I / Real.pi) * Complex.log ((1 + z) / (1 - z)) ∧
        2 * Complex.I * z * Complex.planarWirtingerDeriv f z =
          -(2 * Complex.I / Real.pi) * Complex.log ((1 + z) / (1 - z)) := by
    intro z hz
    have h1 := (prop_integral_rep_partials hAC hz).2.2.1
    rw [rieszProj_example32_eq hz] at h1
    have h2 : 2 * Complex.I * z * Complex.planarWirtingerDeriv f z =
        -(2 * Complex.I / Real.pi) * Complex.log ((1 + z) / (1 - z)) := by
      linear_combination 2 * h1
    have hs := (hasSum_example32_odd_series hz).mul_left (-(Complex.I / Real.pi))
    have hs' : HasSum
        (fun n : ℕ ↦ -(2 * Complex.I / Real.pi) * (z ^ (2 * n + 1) / (2 * n + 1 : ℂ)))
        (Complex.I * z * Complex.planarWirtingerDeriv f z) := by
      rw [h1]
      refine hs.congr_fun fun n ↦ ?_
      ring
    exact ⟨hs', h1, h2⟩
  have hblowup : Tendsto (fun r : ℝ ↦ ‖Complex.planarWirtingerDeriv f (r : ℂ)‖)
      (𝓝[<] 1) atTop := by
    have ht_div : Tendsto (fun r : ℝ ↦ (1 + r) / (1 - r)) (𝓝[<] 1) atTop := by
      have hnum : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] (1 : ℝ)) (𝓝 2) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num]
        exact (Continuous.continuousWithinAt (by fun_prop)).tendsto
      have hden : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by rw [show (0 : ℝ) = 1 - 1 by norm_num]
              exact (Continuous.continuousWithinAt (by fun_prop)).tendsto,
            eventually_nhdsWithin_of_forall fun r hr ↦ sub_pos.mpr hr⟩
      exact Tendsto.pos_mul_atTop zero_lt_two hnum (tendsto_inv_nhdsGT_zero.comp hden)
    have ht_log : Tendsto (fun r : ℝ ↦ Real.pi⁻¹ * Real.log ((1 + r) / (1 - r)))
        (𝓝[<] 1) atTop :=
      (Real.tendsto_log_atTop.comp ht_div).const_mul_atTop (inv_pos.mpr Real.pi_pos)
    refine tendsto_atTop_mono' (𝓝[<] 1) ?_ ht_log
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r ⟨hr_half, hr1⟩
    have hr0 : 0 < r := by linarith
    have hzr : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr1
    have h1 := (hform (r : ℂ) hzr).2.1
    have hnorm_eq := congrArg norm h1
    have hdiv_pos : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
    have hcast_div : ((1 : ℂ) + (r : ℂ)) / (1 - (r : ℂ)) = (((1 + r) / (1 - r) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hr0.le,
      hcast_div, ← Complex.ofReal_log hdiv_pos.le, norm_mul, norm_neg, norm_div,
      Complex.norm_I, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))),
      one_div] at hnorm_eq
    have hle : r * ‖Complex.planarWirtingerDeriv f (r : ℂ)‖ ≤
        1 * ‖Complex.planarWirtingerDeriv f (r : ℂ)‖ :=
      mul_le_mul_of_nonneg_right hr1.le (norm_nonneg _)
    linarith
  have hnot_Htop_fz : ¬ MemAnalyticHardy ⊤ (Complex.planarWirtingerDeriv f) := by
    intro hmem
    have hfin := (memAnalyticHardy_iff.mp hmem).2.2
    set M : ℝ := (hardyENorm ⊤ (Complex.planarWirtingerDeriv f)).toReal
    have hle : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖Complex.planarWirtingerDeriv f (r : ℂ)‖ ≤ M := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hzr : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr1
      have hs : (‖Complex.planarWirtingerDeriv f (r : ℂ)‖₊ : ℝ≥0∞) ≤
          hardyENorm ⊤ (Complex.planarWirtingerDeriv f) := by
        rw [hardyENorm_top]
        exact le_iSup (fun ζ : ball (0 : ℂ) 1 ↦
          (‖Complex.planarWirtingerDeriv f ζ.1‖₊ : ℝ≥0∞)) ⟨(r : ℂ), hzr⟩
      rw [← eNorm_eq_nnNorm, ← ofReal_norm] at hs
      exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hs
    obtain ⟨r, ⟨hr_gt, hr_le⟩⟩ := ((tendsto_atTop.mp hblowup (M + 1)).and hle).exists
    linarith
  obtain ⟨hfz_iff, hfzb_iff, _, _⟩ := main1_part2_general le_top hAC hMem
  have hnot_Hilb : ¬ MemLp (circleHilbertTransform (boundaryAngularDeriv F)) ⊤
      Complex.unitCircleMeasure := fun hH ↦ hnot_Htop_fz (hfz_iff.mpr hH)
  have hnot_Htop_fzb : ¬ MemAnalyticHardy ⊤
      (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) :=
    fun hm ↦ hnot_Hilb (hfzb_iff.mp hm)
  obtain ⟨hdfz, hdfzb⟩ := differentiableOn_partials_bp hAC.integrable_self
  have hnot_Btop_fz : ¬ MemBergman ⊤ (Complex.planarWirtingerDeriv f) :=
    fun hb ↦ hnot_Htop_fz (memBergman_top_iff_memAnalyticHardy_top.mp hb)
  have hnot_Btop_fzb : ¬ MemBergman ⊤
      (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) :=
    fun hb ↦ hnot_Htop_fzb (memBergman_top_iff_memAnalyticHardy_top.mp hb)
  have hnot_Btop_raw : ¬ MemLp (Complex.planarWirtingerDerivBar f) ⊤
      (volume.restrict (ball (0 : ℂ) 1)) := by
    intro hb
    apply hnot_Htop_fzb
    rw [memAnalyticHardy_iff, hardyENorm_top]
    set μ : Measure ℂ := volume.restrict (ball (0 : ℂ) 1)
    set B : ℝ := (eLpNorm (Complex.planarWirtingerDerivBar f) ⊤ μ).toReal
    have hpt_le : ∀ z ∈ ball (0 : ℂ) 1,
        ‖conj (Complex.planarWirtingerDerivBar f z)‖ ≤ B := by
      intro z hz
      by_contra hgt
      rw [not_le] at hgt
      have hcont_at : ContinuousAt
          (fun ζ ↦ ‖conj (Complex.planarWirtingerDerivBar f ζ)‖) z :=
        (hdfzb.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).norm
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at
        ((‖conj (Complex.planarWirtingerDerivBar f z)‖ - B) / 2) (by linarith)
      let S : Set ℂ := {ζ | ‖Complex.planarWirtingerDerivBar f ζ‖ₑ ≤
        eLpNorm (Complex.planarWirtingerDerivBar f) ⊤ μ}
      have hae_le : ∀ᵐ ζ ∂μ, ζ ∈ S :=
        ae_le_eLpNormEssSup.mono fun _ h ↦ h.trans eLpNormEssSup_le_eLpNorm_top
      have hnull : μ Sᶜ = 0 := ae_iff.mp hae_le
      have hopen_pos : 0 < μ (ball z δ ∩ ball (0 : ℂ) 1) := by
        rw [Measure.restrict_apply (measurableSet_ball.inter measurableSet_ball),
          inter_assoc, inter_self]
        exact (isOpen_ball.inter isOpen_ball).measure_pos volume ⟨z, mem_ball_self hδ_pos, hz⟩
      have hdiff_ne : μ ((ball z δ ∩ ball (0 : ℂ) 1) \ Sᶜ) ≠ 0 := by
        rw [measure_sdiff_null hnull]
        exact hopen_pos.ne'
      obtain ⟨ζ, hζU, hζS⟩ := nonempty_of_measure_ne_zero hdiff_ne
      have hζ_mem : ‖Complex.planarWirtingerDerivBar f ζ‖ₑ ≤
          eLpNorm (Complex.planarWirtingerDerivBar f) ⊤ μ := by
        by_contra hnot
        exact hζS hnot
      rw [← ofReal_norm] at hζ_mem
      have hζ_le : ‖conj (Complex.planarWirtingerDerivBar f ζ)‖ ≤ B := by
        rw [RCLike.norm_conj]
        exact (ENNReal.ofReal_le_iff_le_toReal hb.eLpNorm_lt_top.ne).mp hζ_mem
      have hdist := hδ (mem_ball.mp hζU.1)
      rw [Real.dist_eq] at hdist
      linarith [abs_lt.mp hdist]
    refine ⟨le_top, hdfzb, lt_of_le_of_lt (b := ENNReal.ofReal B) (iSup_le fun ⟨z, hz⟩ ↦ ?_)
      ENNReal.ofReal_lt_top⟩
    rw [← eNorm_eq_nnNorm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hpt_le z hz)
  have hHilb_formula : ∀ᵐ θ : ℝ ∂volume,
      circleHilbertTransform (boundaryAngularDeriv F) (Complex.unitCircleParam θ) =
        (((2 / Real.pi) * Real.log |Real.tan (θ / 2)| : ℝ) : ℂ) := by
    have hFd_int := hAC.integrable_boundaryAngularDeriv
    have hFd_real : ∀ w : ℂ, conj (boundaryAngularDeriv F w) = boundaryAngularDeriv F w := by
      intro w
      rw [← boundaryAngularDeriv_conj]
      have hFc : (fun ζ ↦ conj (F ζ)) = F := by ext ζ; simp [F, example32Boundary_apply]
      rw [hFc]
    have hQ_eq : ∀ z ∈ ball (0 : ℂ) 1,
        conjPoissonIntegral (boundaryAngularDeriv F) z =
          (((2 / Real.pi) * Real.log (‖1 - z‖ / ‖1 + z‖) : ℝ) : ℂ) := by
      intro z hz
      have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hP0 : Complex.complexPoissonIntegral (boundaryAngularDeriv F) 0 = 0 := by
        rw [complexPoissonIntegral_zero hFd_int, hAC.integral_boundaryAngularDeriv_eq_zero]
      have hrel := (complexPoissonIntegral_add_I_mul_conjPoissonIntegral hFd_int hz).symm
      rw [hP0, neg_zero, zero_add] at hrel
      have h2iz : 2 * boundaryRieszProj (boundaryAngularDeriv F) z =
          -(2 * Complex.I / Real.pi) * Complex.log ((1 + z) / (1 - z)) := by
        rw [← (prop_integral_rep_partials hAC hz).2.2.1, ← mul_assoc, ← mul_assoc]
        exact (hform z hz).2.2
      rw [h2iz] at hrel
      have hP_im : (Complex.complexPoissonIntegral (boundaryAngularDeriv F) z).im = 0 := by
        have hc := complexPoissonIntegral_conj hFd_int hz
        simp_rw [hFd_real] at hc
        exact Complex.conj_eq_iff_im.mp hc.symm
      have hQ_im : (conjPoissonIntegral (boundaryAngularDeriv F) z).im = 0 := by
        rw [conjPoissonIntegral_def]
        have hint : Integrable
            (fun w ↦ (conjPoissonKernel (z * conj w) : ℂ) * boundaryAngularDeriv F w)
            Complex.unitCircleMeasure := by
          have hconj_cont : Continuous (conj : ℂ → ℂ) :=
            (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous
          have hK : ContinuousOn (fun w : ℂ ↦ (conjPoissonKernel (z * conj w) : ℂ))
              Complex.unitCircleSet := by
            rw [Complex.unitCircleSet_def]
            simp_rw [conjPoissonKernel_def]
            refine Complex.continuous_ofReal.comp_continuousOn
              (Complex.continuous_im.comp_continuousOn ?_)
            refine (continuousOn_const.add (continuousOn_const.mul hconj_cont.continuousOn)).div
              (continuousOn_const.sub (continuousOn_const.mul hconj_cont.continuousOn)) ?_
            intro w hw h0
            have hn : ‖z * conj w‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
            rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hw, mul_one] at hn
            exact hnorm.ne hn
          obtain ⟨MK, hMK⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK
          refine (hFd_int.norm.const_mul MK).mono'
            ((Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
              (hK.comp_continuous Complex.continuous_unitCircleParam
                Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable).mul
              hFd_int.aestronglyMeasurable) ?_
          filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hMK w hw) (norm_nonneg _)
        have hcomm := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint).symm
        dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
          Complex.conjCLE_apply] at hcomm
        refine Complex.conj_eq_iff_im.mp ?_
        rw [hcomm]
        refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
        dsimp only
        rw [map_mul, Complex.conj_ofReal, hFd_real w]
      have h1p_pos : 0 < ‖1 + z‖ := norm_pos_iff.mpr fun h0 ↦ by
        have : ‖z‖ = 1 := by
          rw [show z = -1 + (1 + z) by ring, h0, add_zero, norm_neg, norm_one]
        exact hnorm.ne this
      have h1m_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr fun h0 ↦ by
        have : ‖z‖ = 1 := by
          rw [show z = 1 - (1 - z) by ring, h0, sub_zero, norm_one]
        exact hnorm.ne this
      have hrhs_im : (-(2 * Complex.I / (Real.pi : ℂ)) * Complex.log ((1 + z) / (1 - z))).im =
          (2 / Real.pi) * Real.log (‖1 - z‖ / ‖1 + z‖) := by
        rw [show -(2 * Complex.I / (Real.pi : ℂ)) =
          ((-(2 / Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_assoc,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.I_mul_im, Complex.log_re, norm_div,
          Real.log_div h1p_pos.ne' h1m_pos.ne', Real.log_div h1m_pos.ne' h1p_pos.ne']
        ring
      have hrhs_im2 : (Complex.complexPoissonIntegral (boundaryAngularDeriv F) z +
          Complex.I * conjPoissonIntegral (boundaryAngularDeriv F) z).im =
          (conjPoissonIntegral (boundaryAngularDeriv F) z).re := by
        rw [Complex.add_im, hP_im, zero_add, Complex.I_mul_im]
      have him := congrArg Complex.im hrel
      rw [hrhs_im, hrhs_im2] at him
      exact Complex.ext him.symm hQ_im
    have hpriv := ae_unitCircleMeasure_iff_ae_real.mp
      (ae_tendsto_conjPoissonIntegral_radial hFd_int)
    filter_upwards [hpriv, ae_real_of_off_pi_multiples fun θ hθ ↦ hθ] with θ hlim hθ_off
    set w : ℂ := Complex.unitCircleParam θ
    have h1mw : 1 - w ≠ 0 := fun h0 ↦ by
      have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
      have htan := norm_one_sub_div_one_add_exp hθ_off
      change ‖1 - w‖ / ‖1 + w‖ = |Real.tan (θ / 2)| at htan
      rw [hw1, sub_self, norm_zero, zero_div, eq_comm, abs_eq_zero,
        Real.tan_eq_sin_div_cos, div_eq_zero_iff] at htan
      rcases htan with hs | hc
      · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
        exact hθ_off (2 * k) (by push_cast; linarith)
      · obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc
        exact hθ_off (2 * k + 1) (by push_cast; linarith)
    have h1pw : 1 + w ≠ 0 := fun h0 ↦ by
      have hwm1 : w = -1 := eq_neg_of_add_eq_zero_right h0
      have htan := (norm_one_sub_div_one_add_exp hθ_off).symm
      change |Real.tan (θ / 2)| = ‖1 - w‖ / ‖1 + w‖ at htan
      rw [hwm1, add_neg_cancel, norm_zero, div_zero] at htan
      have hsin_ne : Real.sin (θ / 2) ≠ 0 := fun hs ↦ by
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
        exact hθ_off (2 * k) (by push_cast; linarith)
      have hcos_ne : Real.cos (θ / 2) ≠ 0 := fun hc ↦ by
        obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc
        exact hθ_off (2 * k + 1) (by push_cast; linarith)
      exact div_ne_zero hsin_ne hcos_ne (abs_eq_zero.mp (by rwa [Real.tan_eq_sin_div_cos] at htan))
    have hlim2 : Tendsto (fun r : ℝ ↦ conjPoissonIntegral (boundaryAngularDeriv F) ((r : ℂ) * w))
        (𝓝[<] 1) (𝓝 (((2 / Real.pi) * Real.log |Real.tan (θ / 2)| : ℝ) : ℂ)) := by
      rw [← norm_one_sub_div_one_add_exp hθ_off]
      have hrad : Tendsto (fun r : ℝ ↦ (r : ℂ) * w) (𝓝[<] (1 : ℝ)) (𝓝 w) := by
        have hrad0 : Tendsto (fun r : ℝ ↦ (r : ℂ) * w) (𝓝[<] (1 : ℝ))
            (𝓝 (((1 : ℝ) : ℂ) * w)) :=
          (Continuous.continuousWithinAt (by fun_prop)).tendsto
        rwa [Complex.ofReal_one, one_mul] at hrad0
      have hdiv_ne : ‖1 - w‖ / ‖1 + w‖ ≠ 0 :=
        div_ne_zero (norm_ne_zero_iff.mpr h1mw) (norm_ne_zero_iff.mpr h1pw)
      have hquot_at : ContinuousAt (fun ζ : ℂ ↦ ‖1 - ζ‖ / ‖1 + ζ‖) w :=
        ((continuous_const.sub continuous_id).norm.continuousAt).div
          ((continuous_const.add continuous_id).norm.continuousAt) (norm_ne_zero_iff.mpr h1pw)
      have hc_at : ContinuousAt
          (fun ζ : ℂ ↦ (((2 / Real.pi) * Real.log (‖1 - ζ‖ / ‖1 + ζ‖) : ℝ) : ℂ)) w :=
        ContinuousAt.comp (x := w) Complex.continuous_ofReal.continuousAt
          (continuousAt_const.mul
            (ContinuousAt.comp (x := w) (Real.continuousAt_log hdiv_ne) hquot_at))
      refine (hc_at.tendsto.comp hrad).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hzr : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
        dsimp only [w]
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le,
          Complex.unitCircleParam_def, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr1
      exact (hQ_eq _ hzr).symm
    exact tendsto_nhds_unique hlim hlim2
  exact ⟨hAC, hMem, hform, hblowup, hnot_Htop_fz, hnot_Htop_fzb, hnot_Btop_fz, hnot_Btop_fzb,
    hnot_Btop_raw, hHilb_formula, hnot_Hilb⟩

/-- Counterexample to the un-halved logarithm factor in `main.tex:646`: for
$F = \text{example32Boundary}$, $f = P[F]$, and $z = 1/2 \in \mathbb{D}$,
$i z f_z(1/2) = -\frac{i}{\pi} \ln 3 \ne -\frac{2i}{\pi} \ln 3$ (reflecting
$\mathrm{arctanh}(z) = \frac{1}{2} \log\frac{1+z}{1-z}$, whereas
$2 i z f_z(z) = -\frac{2i}{\pi} \log\frac{1+z}{1-z}$). -/
theorem example3_2_printed_log_factor_counterexample :
    let F : ℂ → ℂ := example32Boundary
    let f : ℂ → ℂ := Complex.complexPoissonIntegral F
    let z : ℂ := 1 / 2
    z ∈ ball (0 : ℂ) 1 ∧
      Complex.I * z * Complex.planarWirtingerDeriv f z =
        -(Complex.I / Real.pi) * Complex.log ((1 + z) / (1 - z)) ∧
      Complex.I * z * Complex.planarWirtingerDeriv f z ≠
        -(2 * Complex.I / Real.pi) * Complex.log ((1 + z) / (1 - z)) := by
  intro F f z
  have hz : z ∈ ball (0 : ℂ) 1 := by simp [z]; norm_num
  have h1 := (example3_2_partials_and_hilbert.2.2.1 z hz).2.1
  refine ⟨hz, h1, ?_⟩
  rw [h1]
  intro heq
  have hlog_zero : Complex.log ((1 + z) / (1 - z)) = 0 := by
    have hdiff : (Complex.I / (Real.pi : ℂ)) * Complex.log ((1 + z) / (1 - z)) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp hdiff).resolve_left
      (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have hval : (1 + z) / (1 - z) = ((3 : ℝ) : ℂ) := by dsimp only [z]; norm_num
  rw [hval, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 3), Complex.ofReal_eq_zero] at hlog_zero
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne' hlog_zero

/-! ### Theorem B (`\label{Zhu-1}`, `main.tex:486-496, 654-671`) -/

private lemma lintegral_ball_inv_enorm_sub_le {w : ℂ} (hw : ‖w‖ = 1) :
    ∫⁻ z in ball (0 : ℂ) 1, (‖w - z‖ₑ)⁻¹ ≤ ENNReal.ofReal (8 * Real.pi) := by
  have htrans : ∫⁻ z in ball (0 : ℂ) 1, (‖w - z‖ₑ)⁻¹ =
      ∫⁻ u in ball w 1, (‖u‖ₑ)⁻¹ := by
    have hmp : MeasurePreserving (fun z : ℂ ↦ w - z) volume volume := by
      have hfn : (fun z : ℂ ↦ w - z) = (fun u : ℂ ↦ w + u) ∘ Neg.neg := by
        ext z; exact sub_eq_add_neg w z
      rw [hfn]
      exact (measurePreserving_add_left (volume : Measure ℂ) w).comp
        (Measure.measurePreserving_neg (volume : Measure ℂ))
    have hemb : MeasurableEmbedding (fun z : ℂ ↦ w - z) :=
      (Homeomorph.neg ℂ |>.trans (Homeomorph.addLeft w)).measurableEmbedding
    have himg : (fun z : ℂ ↦ w - z) '' ball (0 : ℂ) 1 = ball w 1 := by
      ext u
      simp only [mem_image, mem_ball, dist_zero_right]
      refine ⟨fun ⟨z, hz, hzw⟩ ↦ by rw [← hzw, dist_eq_norm]; simpa using hz,
        fun hu ↦ ⟨w - u, ?_, by ring⟩⟩
      rw [dist_eq_norm] at hu
      simpa [sub_sub_cancel, norm_sub_rev] using hu
    have hmeas_u : AEMeasurable (fun u : ℂ ↦ (‖u‖ₑ)⁻¹)
        (Measure.map (fun z : ℂ ↦ w - z) (volume.restrict (ball (0 : ℂ) 1))) :=
      (measurable_id.eNorm.inv).aemeasurable
    rw [← himg, ← (hmp.restrict_image_emb hemb (ball (0 : ℂ) 1)).map_eq,
      lintegral_map' hmeas_u hemb.measurable.aemeasurable]
  rw [htrans]
  have hsub : ball w 1 ⊆ ball (0 : ℂ) 2 := fun u hu ↦ by
    rw [mem_ball, dist_zero_right]
    calc
      ‖u‖ = ‖(u - w) + w‖ := by ring_nf
      _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
      _ < 1 + 1 := add_lt_add_of_lt_of_le (by simpa [dist_eq_norm] using hu) hw.le
      _ = 2 := by norm_num
  refine (lintegral_mono_set hsub).trans ?_
  let A : ℕ → Set ℂ := fun k ↦ ball (0 : ℂ) ((2 : ℝ) ^ (1 - (k : ℤ))) \
    ball (0 : ℂ) ((2 : ℝ) ^ (-(k : ℤ)))
  have hcover : ball (0 : ℂ) 2 ⊆ {(0 : ℂ)} ∪ ⋃ k : ℕ, A k := by
    intro u hu2
    by_cases hu0 : u = 0
    · exact Or.inl (mem_singleton_iff.mpr hu0)
    · right
      have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      rw [mem_ball_zero_iff] at hu2
      let P : ℕ → Prop := fun m ↦ (2 : ℝ) ^ (-(m : ℤ)) ≤ ‖u‖
      have hex : ∃ m : ℕ, P m := by
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨k, (le_of_eq ?_).trans hk.le⟩
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      classical
      let k₀ := Nat.find hex
      have hk₀_ge : (2 : ℝ) ^ (-(k₀ : ℤ)) ≤ ‖u‖ := Nat.find_spec hex
      have hk₀_lt : ‖u‖ < (2 : ℝ) ^ (1 - (k₀ : ℤ)) := by
        rcases eq_or_ne k₀ 0 with h0 | hpos_k
        · simpa [h0] using hu2
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos_k
          have hnot := Nat.find_min hex (hm ▸ Nat.lt_succ_self m)
          dsimp only [P] at hnot
          rw [not_le] at hnot
          simpa [hm, show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) by push_cast; ring] using hnot
      exact mem_iUnion.mpr ⟨k₀, mem_ball_zero_iff.mpr hk₀_lt,
        fun hlt ↦ (mem_ball_zero_iff.mp hlt).not_ge hk₀_ge⟩
  have hnull0 : volume ({(0 : ℂ)} : Set ℂ) = 0 := by simp
  have hunion : ∫⁻ u in {(0 : ℂ)} ∪ ⋃ k : ℕ, A k, (‖u‖ₑ)⁻¹ ≤
      ∫⁻ u in ⋃ k : ℕ, A k, (‖u‖ₑ)⁻¹ := by
    refine (lintegral_union_le _ _ _).trans ?_
    rw [setLIntegral_measure_zero _ _ hnull0, zero_add]
  refine (lintegral_mono_set hcover).trans (hunion.trans ((lintegral_iUnion_le _ _).trans ?_))
  have hterm : ∀ k : ℕ, ∫⁻ u in A k, (‖u‖ₑ)⁻¹ ≤
      ENNReal.ofReal (4 * Real.pi * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hbound : ∀ u ∈ A k, (‖u‖ₑ)⁻¹ ≤ ENNReal.ofReal ((2 : ℝ) ^ k) := by
      intro u ⟨_, hunot⟩
      rw [mem_ball_zero_iff, not_lt] at hunot
      have hr_pos : 0 < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
      rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos (hr_pos.trans_le hunot)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hi := inv_anti₀ hr_pos hunot
      rwa [zpow_neg, zpow_natCast, inv_inv] at hi
    refine (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball)
      (fun u hu ↦ hbound u hu)).trans ?_
    rw [setLIntegral_const]
    have hvol : volume (A k) ≤ volume (ball (0 : ℂ) ((2 : ℝ) ^ (1 - (k : ℤ)))) :=
      measure_mono sdiff_subset
    refine (mul_le_mul_right hvol _).trans ?_
    rw [Complex.volume_ball, ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi]
    have hr_nn : 0 ≤ (2 : ℝ) ^ (1 - (k : ℤ)) := by positivity
    rw [← ENNReal.ofReal_pow hr_nn, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h1 : ((2 : ℝ) ^ (1 - (k : ℤ))) ^ 2 = 4 * ((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one, zpow_neg, zpow_natCast, mul_pow]
      simp only [one_div, inv_pow]
      ring
    have h2 : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 2 : ℝ) ^ k := by
      rw [sq, ← mul_assoc, ← mul_pow]
      norm_num
    rw [h1]
    calc
      (2 : ℝ) ^ k * (4 * ((1 / 2 : ℝ) ^ k) ^ 2 * Real.pi)
          = 4 * Real.pi * ((2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ 2) := by ring
      _ = 4 * Real.pi * (1 / 2 : ℝ) ^ k := by rw [h2]
  refine (tsum_le_tsum hterm).trans ?_
  have hsum : HasSum (fun k : ℕ ↦ 4 * Real.pi * (1 / 2 : ℝ) ^ k) (8 * Real.pi) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (4 * Real.pi)
    convert hg using 1
    norm_num
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq]

/-- **Theorem B (1)** (`main.tex:489-490, 656-671`, citing Zhu and
Chen--Ponnusamy--Wang): for every $p \in [1, \infty)$, if $F$ is absolutely continuous on
$\mathbb{T}$ with $\dot{F} \in L^p(\mathbb{T})$ and $f = P[F]$, then both $f_z$ and
$\overline{f_{\bar{z}}}$ belong to $\mathcal{B}^p(\mathbb{D})$. -/
theorem zhu_cpw_theoremB_part1 {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p < ⊤) {F : ℂ → ℂ}
    (hF : IsBoundaryAC F) (hF' : MemLp (boundaryAngularDeriv F) p Complex.unitCircleMeasure) :
    let f : ℂ → ℂ := Complex.complexPoissonIntegral F
    MemBergman p (Complex.planarWirtingerDeriv f) ∧
      MemBergman p (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) := by
  intro f
  rcases eq_or_lt_of_le hp1 with rfl | hgt1
  · have hcore : ∀ {G : ℂ → ℂ}, IsBoundaryAC G →
        MemBergman 1 (Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G)) := by
      intro G hG
      obtain ⟨hdG, _⟩ := differentiableOn_partials_bp hG.integrable_self
      have haesm : AEStronglyMeasurable
          (Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G))
          Complex.diskAreaMeasure := by
        rw [Complex.diskAreaMeasure_def]
        exact (hdG.continuousOn.aestronglyMeasurable measurableSet_ball).smul_measure _
      rw [memBergman_iff, bergmanENorm_of_ne_top ENNReal.one_ne_top,
        eLpNorm_one_eq_lintegral_eNorm haesm, Complex.diskAreaMeasure_def, lintegral_smul_measure,
        smul_eq_mul]
      refine ⟨le_rfl, hdG, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
      have hGd := hG.integrable_boundaryAngularDeriv
      have hpt : ∀ z ∈ ball (0 : ℂ) 1,
          ‖Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral G) z‖ₑ ≤
            ∫⁻ w, ‖boundaryAngularDeriv G w‖ₑ * (‖w - z‖ₑ)⁻¹ ∂Complex.unitCircleMeasure := by
        intro z hz
        rw [(prop_integral_rep_partials hG hz).1, eNorm_mul,
          show ‖Complex.I⁻¹‖ₑ = 1 by simp [← ofReal_norm], one_mul]
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        refine lintegral_mono_ae ?_
        filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
        rw [Complex.unitCircleSet_def] at hw
        have hwz : w - z ≠ 0 := fun h0 ↦
          (mem_ball_zero_iff.mp hz).ne
            (by rw [← (sub_eq_zero.mp h0), mem_sphere_zero_iff_norm.mp hw])
        rw [div_eq_mul_inv, eNorm_mul, eNorm_inv hwz]
      have hprod_meas : AEMeasurable
          (fun p : ℂ × ℂ ↦ ‖boundaryAngularDeriv G p.2‖ₑ * (‖p.2 - p.1‖ₑ)⁻¹)
          ((volume.restrict (ball (0 : ℂ) 1)).prod Complex.unitCircleMeasure) :=
        (hGd.aestronglyMeasurable.eNorm.comp_snd).mul
          ((measurable_snd.sub measurable_fst).eNorm.inv.aemeasurable)
      refine (setLIntegral_mono' measurableSet_ball hpt).trans_lt ?_
      change ∫⁻ z, ∫⁻ w, ‖boundaryAngularDeriv G w‖ₑ * (‖w - z‖ₑ)⁻¹ ∂Complex.unitCircleMeasure
          ∂(volume.restrict (ball (0 : ℂ) 1)) < ⊤
      rw [lintegral_lintegral_swap hprod_meas]
      have hae_w : ∀ᵐ w ∂Complex.unitCircleMeasure,
          (∫⁻ z in ball (0 : ℂ) 1, ‖boundaryAngularDeriv G w‖ₑ * (‖w - z‖ₑ)⁻¹) ≤
            ‖boundaryAngularDeriv G w‖ₑ * ENNReal.ofReal (8 * Real.pi) := by
        filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
        rw [Complex.unitCircleSet_def, mem_sphere_zero_iff_norm] at hw
        have hmeas_z : AEMeasurable (fun z : ℂ ↦ (‖w - z‖ₑ)⁻¹)
            (volume.restrict (ball (0 : ℂ) 1)) :=
          ((measurable_const.sub measurable_id).eNorm.inv).aemeasurable
        rw [lintegral_const_mul'' _ hmeas_z]
        exact mul_le_mul_right (lintegral_ball_inv_enorm_sub_le hw) _
      refine lt_of_le_of_lt (lintegral_mono_ae hae_w) ?_
      rw [lintegral_mul_const'' _ hGd.aestronglyMeasurable.eNorm]
      exact ENNReal.mul_lt_top hGd.2 ENNReal.ofReal_lt_top
    have hb1 := hcore hF
    let Fc : ℂ → ℂ := fun w ↦ conj (F w)
    have hb2_Fc := hcore hF.conj_comp
    obtain ⟨_, hdfzb⟩ := differentiableOn_partials_bp hF.integrable_self
    have heq_fzb : EqOn (Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral Fc))
        (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) (ball (0 : ℂ) 1) := by
      intro z hz
      have heq_nhds : Complex.complexPoissonIntegral Fc =ᶠ[𝓝 z] fun ζ ↦ conj (f ζ) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
        exact complexPoissonIntegral_conj hF.integrable_self hζ
      rw [heq_nhds.planarWirtingerDeriv]
      exact planarWirtingerDeriv_conj_comp_bp f z
    have hb2 : MemBergman 1 (fun z ↦ conj (Complex.planarWirtingerDerivBar f z)) := by
      rw [memBergman_iff, bergmanENorm_of_ne_top ENNReal.one_ne_top]
      have hb2_iff := memBergman_iff.mp hb2_Fc
      rw [bergmanENorm_of_ne_top ENNReal.one_ne_top] at hb2_iff
      have hae : Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral Fc) =ᵐ[
          Complex.diskAreaMeasure] fun z ↦ conj (Complex.planarWirtingerDerivBar f z) :=
        Complex.ae_mem_ball_diskAreaMeasure.mono heq_fzb
      rw [← eLpNorm_congr_ae hae]
      exact ⟨le_rfl, hdfzb, hb2_iff.2.2⟩
    exact ⟨hb1, hb2⟩
  · obtain ⟨_, _, hm⟩ := main1_part1 hgt1 hptop
    obtain ⟨hm1, hm2, _⟩ := hm F hF hF'
    exact ⟨hm1.memBergman, hm2.memBergman⟩

/-- **Theorem B (2)** (`main.tex:491-495`, citing Zhu and
Chen--Ponnusamy--Wang): at $p = \infty$, there exists an absolutely continuous boundary function
$F$ on $\mathbb{T}$ with $\dot{F} \in L^\infty(\mathbb{T})$ such that for $f = P[F]$, neither
$f_z$ nor $\overline{f_{\bar{z}}}$ belongs to $\mathcal{B}^\infty(\mathbb{D})$. -/
theorem zhu_cpw_theoremB_part2 :
    ∃ F : ℂ → ℂ, IsBoundaryAC F ∧
      MemLp (boundaryAngularDeriv F) ⊤ Complex.unitCircleMeasure ∧
      ¬ MemBergman ⊤ (Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral F)) ∧
      ¬ MemBergman ⊤
        (fun z ↦ conj (Complex.planarWirtingerDerivBar (Complex.complexPoissonIntegral F) z)) := by
  have hex := example3_2_partials_and_hilbert
  exact ⟨example32Boundary, hex.1, hex.2.1, hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.1⟩

end Papers.arxiv_2302_09623
