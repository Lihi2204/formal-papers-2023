module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2302_13772.MultilinearDifferences

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# 1D Linear Wave Propagators and Weighted Fourier Multipliers

This module formalizes the 1D linear wave propagators and bounded weighted Fourier multipliers on
cone-supported Sobolev spaces `H^s_Γ(ℝ)` for Section 6 of Heiko Gimperlein
and Michael Oberguggenberger, *"Solutions to semilinear wave equations of very low regularity"*
(`arXiv:2302.13772`):

* `Papers.arxiv_2302_13772.cosWaveOp`, `Papers.arxiv_2302_13772.sincWaveOp`,
  `Papers.arxiv_2302_13772.cosDerivWaveOp`, `Papers.arxiv_2302_13772.spatialLaplacianConeOp`:
  1D linear wave propagators and spatial Laplacian on
  `ConeSobolevSpace (EuclideanSpace ℝ (Fin 1)) Γ s` with operator norm bounds.
* `Papers.arxiv_2302_13772.continuous_cosWaveOp`,
  `Papers.arxiv_2302_13772.continuous_sincWaveOp`,
  `Papers.arxiv_2302_13772.continuous_sincWaveOp_uncurry`: strong and joint continuity
  (first and second time-derivatives are formalized in `WavePropagatorsDerivs1D`).

## Source correspondence

`main.tex`:
* Section 6 (`\label{sec:1DNLW}`, Theorem `\ref{thm:1DNLW}`, lines 531–585).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace BoundedContinuousFunction ContDiff Distributions ENNReal
  FourierTransform NNReal RealInnerProductSpace SchwartzMap


section WavePropagators1D

/-- 1D spatial Euclidean space `ℝ^1`. -/
abbrev Space1D := EuclideanSpace ℝ (Fin 1)

private theorem real_sqrt_integral_norm_sq_eq_norm (f : Lp ℂ 2 (volume : Measure Space1D)) :
    Real.sqrt (∫ x : Space1D, ‖(f : Space1D → ℂ) x‖ ^ 2) = ‖f‖ := by
  have he := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [ENNReal.toReal_ofNat] at he
  rw [Lp.norm_def, he, ENNReal.toReal_ofReal (by positivity)]
  simp [Real.sqrt_eq_rpow]

private theorem abs_mul_sinc_le_one (x : ℝ) : |x * Real.sinc x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]
    exact Real.abs_sin_le_one x

private theorem sinc_eq_integral_cos (x : ℝ) :
    Real.sinc x = ∫ u in (0 : ℝ)..1, Real.cos (u * x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx]
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ Real.sin (u * x) / x) (Real.cos (u * x)) u := by
      intro u _
      have h1 : HasDerivAt (fun u : ℝ ↦ u * x) x u := by
        simpa using (hasDerivAt_id u).mul_const x
      refine ((h1.sin).div_const x).congr_deriv ?_
      field_simp
    have hint : IntervalIntegrable (fun u : ℝ ↦ Real.cos (u * x)) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp

private theorem iteratedDeriv_sinc_eq_integral (n : ℕ) (x : ℝ) :
    iteratedDeriv n Real.sinc x =
      ∫ u in (0 : ℝ)..1, u ^ n * Real.cos (u * x + (n : ℝ) * (Real.pi / 2)) := by
  induction n generalizing x with
  | zero => simp [sinc_eq_integral_cos]
  | succ n ih =>
    have hfun : iteratedDeriv n Real.sinc =
        fun y : ℝ ↦ ∫ u in (0 : ℝ)..1, u ^ n * Real.cos (u * y + (n : ℝ) * (Real.pi / 2)) :=
      funext ih
    rw [iteratedDeriv_succ, hfun]
    have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
        (fun u : ℝ ↦ u ^ n * Real.cos (u * y + (n : ℝ) * (Real.pi / 2)))
        (volume.restrict (uIoc 0 1)) :=
      Filter.Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable
    have hF_int : IntervalIntegrable
        (fun u : ℝ ↦ u ^ n * Real.cos (u * x + (n : ℝ) * (Real.pi / 2))) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hF'_meas : AEStronglyMeasurable
        (fun u : ℝ ↦ u ^ (n + 1) * Real.cos (u * x + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2)))
        (volume.restrict (uIoc 0 1)) :=
      (by fun_prop : Continuous _).aestronglyMeasurable
    have hbound_int : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
      intervalIntegrable_const
    have h_bound : ∀ᵐ u ∂volume, u ∈ uIoc (0 : ℝ) 1 → ∀ y ∈ Metric.ball x 1,
        ‖u ^ (n + 1) * Real.cos (u * y + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2))‖ ≤ (1 : ℝ) := by
      refine Filter.Eventually.of_forall fun u hu y _ ↦ ?_
      rw [uIoc_of_le zero_le_one] at hu
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu.1.le]
      calc
        u ^ (n + 1) * |Real.cos (u * y + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2))|
            ≤ 1 ^ (n + 1) * 1 := by
              rw [one_pow]
              exact mul_le_mul (pow_le_one₀ hu.1.le hu.2) (Real.abs_cos_le_one _)
                (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    have h_diff : ∀ᵐ u ∂volume, u ∈ uIoc (0 : ℝ) 1 → ∀ y ∈ Metric.ball x 1,
        HasDerivAt (fun y : ℝ ↦ u ^ n * Real.cos (u * y + (n : ℝ) * (Real.pi / 2)))
          (u ^ (n + 1) * Real.cos (u * y + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2))) y := by
      refine Filter.Eventually.of_forall fun u _ y _ ↦ ?_
      have harg : HasDerivAt (fun y : ℝ ↦ u * y + (n : ℝ) * (Real.pi / 2)) u y := by
        simpa using ((hasDerivAt_id y).const_mul u).add_const ((n : ℝ) * (Real.pi / 2))
      refine ((harg.cos).const_mul (u ^ n)).congr_deriv ?_
      have hshift : u * y + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2) =
          (u * y + (n : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by
        push_cast; ring
      rw [hshift, Real.cos_add_pi_div_two, pow_succ]
      ring
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x zero_lt_one)
      hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2.deriv

/-- `Real.sinc` has temperate growth on `ℝ` (all iterated derivatives are bounded by `1`). -/
theorem hasTemperateGrowth_sinc : Function.HasTemperateGrowth Real.sinc := by
  have hcont : ContDiff ℝ ∞ Real.sinc := by
    rw [Real.sinc_eq_dslope, contDiff_iff_contDiffAt]
    exact fun x ↦ ((Real.analyticAt_sin (x := x)).dslope 0).contDiffAt
  refine ⟨hcont, fun n ↦ ⟨0, 1, fun x ↦ ?_⟩⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_sinc_eq_integral,
    pow_zero, mul_one]
  have hle : ‖∫ u in (0 : ℝ)..1,
      u ^ n * Real.cos (u * x + (n : ℝ) * (Real.pi / 2))‖ ≤ (1 : ℝ) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu.1.le]
    calc
      u ^ n * |Real.cos (u * x + (n : ℝ) * (Real.pi / 2))|
          ≤ 1 ^ n * 1 := by
            rw [one_pow]
            exact mul_le_mul (pow_le_one₀ hu.1.le hu.2) (Real.abs_cos_le_one _)
              (abs_nonneg _) zero_le_one
      _ = 1 := by ring
  simpa using hle

/-- Cosine propagator symbol `ξ ↦ cos(2π t ξ₀)`. -/
def cosMultiplier (t : ℝ) (ξ : Space1D) : ℂ :=
  ((Real.cos (2 * Real.pi * t * ξ 0) : ℝ) : ℂ)

theorem cosMultiplier_def (t : ℝ) (ξ : Space1D) :
    cosMultiplier t ξ = ((Real.cos (2 * Real.pi * t * ξ 0) : ℝ) : ℂ) :=
  rfl

/-- Sine/sinc propagator symbol `ξ ↦ t · sinc(2π t ξ₀) = sin(2π t ξ₀) / (2π ξ₀)`. -/
def sincMultiplier (t : ℝ) (ξ : Space1D) : ℂ :=
  ((t * Real.sinc (2 * Real.pi * t * ξ 0) : ℝ) : ℂ)

theorem sincMultiplier_def (t : ℝ) (ξ : Space1D) :
    sincMultiplier t ξ = ((t * Real.sinc (2 * Real.pi * t * ξ 0) : ℝ) : ℂ) :=
  rfl

/-- Time-derivative symbol `ξ ↦ -2π ξ₀ sin(2π t ξ₀)` of `cosMultiplier t`. -/
def cosDerivMultiplier (t : ℝ) (ξ : Space1D) : ℂ :=
  ((-2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * t * ξ 0) : ℝ) : ℂ)

theorem cosDerivMultiplier_def (t : ℝ) (ξ : Space1D) :
    cosDerivMultiplier t ξ = ((-2 * Real.pi * ξ 0 * Real.sin (2 * Real.pi * t * ξ 0) : ℝ) : ℂ) :=
  rfl

private lemma hasTemperateGrowth_coord0 :
    Function.HasTemperateGrowth (fun ξ : Space1D ↦ ξ 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasTemperateGrowth

private lemma hasTemperateGrowth_phase1D (t : ℝ) :
    Function.HasTemperateGrowth (fun ξ : Space1D ↦ (2 * Real.pi * t) * ξ 0) :=
  (Function.HasTemperateGrowth.const (2 * Real.pi * t)).mul hasTemperateGrowth_coord0

theorem hasTemperateGrowth_cosMultiplier (t : ℝ) :
    Function.HasTemperateGrowth (cosMultiplier t) := by
  have hcast : Function.HasTemperateGrowth
      (fun ξ : Space1D ↦ ((Real.cos ((2 * Real.pi * t) * ξ 0) : ℝ) : ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp
      (Real.hasTemperateGrowth_cos.comp (hasTemperateGrowth_phase1D t))
  have heq : cosMultiplier t =
      fun ξ : Space1D ↦ ((Real.cos ((2 * Real.pi * t) * ξ 0) : ℝ) : ℂ) := by
    ext ξ; rw [cosMultiplier_def]
  rw [heq]; exact hcast

theorem hasTemperateGrowth_sincMultiplier (t : ℝ) :
    Function.HasTemperateGrowth (sincMultiplier t) := by
  have hcast : Function.HasTemperateGrowth
      (fun ξ : Space1D ↦ ((t * Real.sinc ((2 * Real.pi * t) * ξ 0) : ℝ) : ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((Function.HasTemperateGrowth.const t).mul
        (hasTemperateGrowth_sinc.comp (hasTemperateGrowth_phase1D t)))
  have heq : sincMultiplier t =
      fun ξ : Space1D ↦ ((t * Real.sinc ((2 * Real.pi * t) * ξ 0) : ℝ) : ℂ) := by
    ext ξ; rw [sincMultiplier_def]
  rw [heq]; exact hcast

theorem hasTemperateGrowth_cosDerivMultiplier (t : ℝ) :
    Function.HasTemperateGrowth (cosDerivMultiplier t) := by
  have hcast : Function.HasTemperateGrowth
      (fun ξ : Space1D ↦
        (((-2 * Real.pi * ξ 0) * Real.sin ((2 * Real.pi * t) * ξ 0) : ℝ) : ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp
      (((Function.HasTemperateGrowth.const (-2 * Real.pi)).mul hasTemperateGrowth_coord0).mul
        (Real.hasTemperateGrowth_sin.comp (hasTemperateGrowth_phase1D t)))
  have heq : cosDerivMultiplier t =
      fun ξ : Space1D ↦
        (((-2 * Real.pi * ξ 0) * Real.sin ((2 * Real.pi * t) * ξ 0) : ℝ) : ℂ) := by
    ext ξ; rw [cosDerivMultiplier_def]
  rw [heq]; exact hcast

theorem norm_cosMultiplier_le_one (t : ℝ) (ξ : Space1D) :
    ‖cosMultiplier t ξ‖ ≤ 1 := by
  rw [cosMultiplier, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- Key Sobolev gain bound for `sincMultiplier`:
`‖t · sinc(2π t ξ₀)‖ · ⟨ξ⟩ ≤ 1 + |t|` for all `t ∈ ℝ` and `ξ ∈ ℝ^1`. -/
theorem norm_sincMultiplier_mul_bracket_le (t : ℝ) (ξ : Space1D) :
    ‖sincMultiplier t ξ‖ * japaneseBracket ξ ≤ 1 + |t| := by
  rw [sincMultiplier, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h1 : |t| * |Real.sinc (2 * Real.pi * t * ξ 0)| ≤ |t| :=
    mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
  have h2 : |ξ 0| * (|t| * |Real.sinc (2 * Real.pi * t * ξ 0)|) ≤ 1 := by
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have habs_eq :
        |(2 * Real.pi * t * ξ 0) * Real.sinc (2 * Real.pi * t * ξ 0)| =
          (2 * Real.pi) * (|ξ 0| * (|t| * |Real.sinc (2 * Real.pi * t * ξ 0)|)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
      ring
    calc
      |ξ 0| * (|t| * |Real.sinc (2 * Real.pi * t * ξ 0)|)
          ≤ (2 * Real.pi) * (|ξ 0| * (|t| * |Real.sinc (2 * Real.pi * t * ξ 0)|)) :=
            le_mul_of_one_le_left (by positivity) hpi
      _ = |(2 * Real.pi * t * ξ 0) * Real.sinc (2 * Real.pi * t * ξ 0)| := habs_eq.symm
      _ ≤ 1 := abs_mul_sinc_le_one _
  have hbr : japaneseBracket ξ ≤ 1 + |ξ 0| := by
    rw [japaneseBracket_def, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hnorm : ‖ξ‖ = |ξ 0| := by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [hnorm]
    nlinarith [abs_nonneg (ξ 0)]
  calc
    |t| * |Real.sinc (2 * Real.pi * t * ξ 0)| * japaneseBracket ξ
        ≤ (|t| * |Real.sinc (2 * Real.pi * t * ξ 0)|) * (1 + |ξ 0|) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = |t| * |Real.sinc (2 * Real.pi * t * ξ 0)| +
          |ξ 0| * (|t| * |Real.sinc (2 * Real.pi * t * ξ 0)|) := by ring
    _ ≤ |t| + 1 := add_le_add h1 h2
    _ = 1 + |t| := add_comm _ _

theorem coeFn_memLp_top_smul {C : ℝ} {g : Space1D → ℂ}
    (hg_growth : g.HasTemperateGrowth) (hg_bound : ∀ ξ, ‖g ξ‖ ≤ C)
    (hm : MemLp g ⊤ volume) (w : Lp ℂ 2 volume) :
    ((hm.toLp g • w : Lp ℂ 2 volume) : Space1D → ℂ) =ᵐ[volume]
      fun ξ ↦ g ξ * (w : Space1D → ℂ) ξ := by
  have hw_loc : LocallyIntegrable (w : Space1D → ℂ) volume :=
    (Lp.memLp w).locallyIntegrable (by norm_num)
  have hgw_loc : LocallyIntegrable (fun ξ ↦ g ξ * (w : Space1D → ℂ) ξ) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    refine ((hw_loc.integrableOn_isCompact hK).norm.const_mul C).mono'
      (hg_growth.1.continuous.aestronglyMeasurable.mul
        (Lp.memLp w).aestronglyMeasurable).restrict
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hg_bound ξ) (norm_nonneg _)
  refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (hm.toLp g • w) hgw_loc fun φ ↦ ?_
  rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq hg_growth,
    MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply hg_growth]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp [smul_eq_mul, mul_left_comm]

theorem aestronglyMeasurable_of_hasTemperateGrowth
    {g : Space1D → ℂ} (hg : g.HasTemperateGrowth) : AEStronglyMeasurable g volume :=
  hg.1.continuous.aestronglyMeasurable

/-- General order-`(-δ)` Fourier multiplier `H^s_Γ(ℝ) →L[ℂ] H^{s+δ}_Γ(ℝ)` when
`‖g(ξ) ⟨ξ⟩^δ‖ ≤ C`. -/
def coneWeightedMultiplierOp {Γ : ProperCone ℝ Space1D} (s δ : ℝ)
    (g : Space1D → ℂ) (hg_growth : g.HasTemperateGrowth)
    {C : ℝ} (hC : 0 ≤ C)
    (hg_bound : ∀ ξ : Space1D, ‖g ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ))‖ ≤ C) :
    ConeSobolevSpace Space1D Γ s →L[ℂ] ConeSobolevSpace Space1D Γ (s + δ) :=
  let g_eff : Space1D → ℂ := fun ξ ↦ g ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ))
  have hbr : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ δ : ℝ) : ℂ))).HasTemperateGrowth := by
    have heq : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ δ : ℝ) : ℂ))) =
        fun ξ : Space1D ↦ (((1 + ‖ξ‖ ^ 2) ^ (δ / 2) : ℝ) : ℂ) := by
      ext ξ; rw [japaneseBracket_rpow_eq]
    rw [heq]; fun_prop
  have hg_eff_growth : g_eff.HasTemperateGrowth := hg_growth.mul hbr
  have hm_mem : MemLp g_eff ⊤ volume :=
    memLp_top_of_bound (aestronglyMeasurable_of_hasTemperateGrowth hg_eff_growth) C
      (.of_forall hg_bound)
  have htemp_sd :
      (fun x : Space1D ↦ (((1 + ‖x‖ ^ 2) ^ ((s + δ) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hmem_proof : ∀ u : ConeSobolevSpace Space1D Γ s,
      (TemperedDistribution.fourierMultiplierCLM ℂ g (u.1 : 𝓢'(Space1D, ℂ))).MemSobolev
        (s + δ) 2 := by
    intro u
    rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
    refine ⟨hm_mem.toLp g_eff • fourierWeightLp u.1, ?_⟩
    have hinv : FourierTransform.fourier
        (FourierTransform.fourierInv
          (TemperedDistribution.smulLeftCLM ℂ g
            (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ))))) =
        TemperedDistribution.smulLeftCLM ℂ g (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ))) :=
      (fourierEquiv ℂ (𝓢'(Space1D, ℂ))).apply_symm_apply _
    rw [TemperedDistribution.fourierMultiplierCLM_apply, hinv,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg_growth htemp_sd]
    have h1 := fourierWeightLp_toTemperedDistribution u.1
    have hmul_eq :
        TemperedDistribution.smulLeftCLM ℂ
            (g * fun x : Space1D ↦ (((1 + ‖x‖ ^ 2) ^ ((s + δ) / 2) : ℝ) : ℂ))
            (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ))) =
          TemperedDistribution.smulLeftCLM ℂ g_eff
            (TemperedDistribution.smulLeftCLM ℂ
              (fun x : Space1D ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
              (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ)))) := by
      rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) hg_eff_growth]
      congr 2; ext ξ; simp only [Pi.mul_apply, g_eff]; rw [japaneseBracket_rpow_eq]; norm_cast
      have hexp : (s + δ) / 2 = δ / 2 + s / 2 := by ring
      rw [hexp, Real.rpow_add (by positivity)]; push_cast; ring
    rw [hmul_eq, ← h1]
    ext φ
    rw [MeasureTheory.Lp.toTemperedDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_memLp_top_smul hg_eff_growth hg_bound hm_mem
      (fourierWeightLp u.1)] with ξ hξ
    rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hg_eff_growth, smul_eq_mul, smul_eq_mul]
    ring
  let L : ConeSobolevSpace Space1D Γ s →ₗ[ℂ] ConeSobolevSpace Space1D Γ (s + δ) :=
    { toFun := fun u ↦
        ⟨(hmem_proof u).toBesselPotentialSpace, by
          have hinv : FourierTransform.fourier
              (FourierTransform.fourierInv
                (TemperedDistribution.smulLeftCLM ℂ g
                  (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ))))) =
              TemperedDistribution.smulLeftCLM ℂ g
                (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ))) :=
            (fourierEquiv ℂ (𝓢'(Space1D, ℂ))).apply_symm_apply _
          rw [mem_coneSobolevSpace_iff, (hmem_proof u).toBesselPotentialSpace_toDistr,
            TemperedDistribution.fourierMultiplierCLM_apply, hinv]
          exact (Distribution.TemperedDistribution.dsupport_smulLeftCLM_subset hg_growth).trans u.2⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext
        ext
        simp only [Submodule.coe_add, BesselPotentialSpace.toDistr_add,
          TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr, map_add]
      map_smul' := fun c u ↦ by
        apply Subtype.ext
        ext
        simp only [Submodule.coe_smul, BesselPotentialSpace.toDistr_smul,
          TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr, map_smul,
          RingHom.id_apply] }
  LinearMap.mkContinuous L C fun u ↦ by
    change ‖(hmem_proof u).toBesselPotentialSpace‖ ≤ C * ‖u‖
    rw [← norm_fourierWeightLp_eq (hmem_proof u).toBesselPotentialSpace]
    have hLp_eq :
        fourierWeightLp (hmem_proof u).toBesselPotentialSpace =
          hm_mem.toLp g_eff • fourierWeightLp u.1 := by
      apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
      change MeasureTheory.Lp.toTemperedDistribution
          (fourierWeightLp (hmem_proof u).toBesselPotentialSpace) =
        MeasureTheory.Lp.toTemperedDistribution (hm_mem.toLp g_eff • fourierWeightLp u.1)
      have hinv : FourierTransform.fourier
          (FourierTransform.fourierInv
            (TemperedDistribution.smulLeftCLM ℂ g
              (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ))))) =
          TemperedDistribution.smulLeftCLM ℂ g (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ))) :=
        (fourierEquiv ℂ (𝓢'(Space1D, ℂ))).apply_symm_apply _
      rw [fourierWeightLp_toTemperedDistribution, (hmem_proof u).toBesselPotentialSpace_toDistr,
        TemperedDistribution.fourierMultiplierCLM_apply, hinv,
        TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg_growth htemp_sd]
      have h1 := fourierWeightLp_toTemperedDistribution u.1
      have hmul_eq :
          TemperedDistribution.smulLeftCLM ℂ
              (g * fun x : Space1D ↦ (((1 + ‖x‖ ^ 2) ^ ((s + δ) / 2) : ℝ) : ℂ))
              (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ))) =
            TemperedDistribution.smulLeftCLM ℂ g_eff
              (TemperedDistribution.smulLeftCLM ℂ
                (fun x : Space1D ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
                (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ)))) := by
        rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) hg_eff_growth]
        congr 2; ext ξ; simp only [Pi.mul_apply, g_eff]; rw [japaneseBracket_rpow_eq]; norm_cast
        have hexp : (s + δ) / 2 = δ / 2 + s / 2 := by ring
        rw [hexp, Real.rpow_add (by positivity)]; push_cast; ring
      rw [hmul_eq, ← h1]
      ext φ
      rw [MeasureTheory.Lp.toTemperedDistribution_apply,
        TemperedDistribution.smulLeftCLM_apply_apply,
        MeasureTheory.Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_memLp_top_smul hg_eff_growth hg_bound hm_mem
        (fourierWeightLp u.1)] with ξ hξ
      rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hg_eff_growth, smul_eq_mul, smul_eq_mul]
      ring
    rw [hLp_eq]
    have hm_norm : ‖hm_mem.toLp g_eff‖ ≤ C := by
      rw [Lp.norm_toLp]
      have hbound : eLpNorm g_eff ⊤ volume ≤ ENNReal.ofReal C :=
        (eLpNorm_le_of_ae_bound hm_mem.aestronglyMeasurable
          (Filter.Eventually.of_forall hg_bound)).trans (by simp)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hC)
    calc
      ‖hm_mem.toLp g_eff • fourierWeightLp u.1‖
          ≤ ‖hm_mem.toLp g_eff‖ * ‖fourierWeightLp u.1‖ := Lp.norm_smul_le _ _
      _ ≤ C * ‖u‖ := by
            rw [norm_fourierWeightLp_eq]
            exact mul_le_mul_of_nonneg_right hm_norm (norm_nonneg _)

@[simp]
theorem coneWeightedMultiplierOp_toDistr {Γ : ProperCone ℝ Space1D} (s δ : ℝ)
    (g : Space1D → ℂ) (hg_growth : g.HasTemperateGrowth)
    {C : ℝ} (hC : 0 ≤ C)
    (hg_bound : ∀ ξ : Space1D, ‖g ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ))‖ ≤ C)
    (u : ConeSobolevSpace Space1D Γ s) :
    ((coneWeightedMultiplierOp s δ g hg_growth hC hg_bound u).1 : 𝓢'(Space1D, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ g (u.1 : 𝓢'(Space1D, ℂ)) := by
  dsimp only [coneWeightedMultiplierOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr _

theorem norm_coneWeightedMultiplierOp_le {Γ : ProperCone ℝ Space1D} (s δ : ℝ)
    (g : Space1D → ℂ) (hg_growth : g.HasTemperateGrowth)
    {C : ℝ} (hC : 0 ≤ C)
    (hg_bound : ∀ ξ : Space1D, ‖g ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ))‖ ≤ C)
    (u : ConeSobolevSpace Space1D Γ s) :
    ‖coneWeightedMultiplierOp s δ g hg_growth hC hg_bound u‖ ≤ C * ‖u‖ := by
  have hop : ‖coneWeightedMultiplierOp (Γ := Γ) s δ g hg_growth hC hg_bound‖ ≤ C := by
    dsimp only [coneWeightedMultiplierOp]
    exact LinearMap.mkContinuous_norm_le _ hC _
  calc
    ‖coneWeightedMultiplierOp s δ g hg_growth hC hg_bound u‖
        ≤ ‖coneWeightedMultiplierOp (Γ := Γ) s δ g hg_growth hC hg_bound‖ * ‖u‖ :=
          (coneWeightedMultiplierOp s δ g hg_growth hC hg_bound).le_opNorm u
    _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)

theorem fourierWeightLp_coneWeightedMultiplierOp {Γ : ProperCone ℝ Space1D} (s δ : ℝ)
    (g : Space1D → ℂ) (hg_growth : g.HasTemperateGrowth)
    {C : ℝ} (hC : 0 ≤ C)
    (hg_bound : ∀ ξ : Space1D, ‖g ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ))‖ ≤ C)
    (u : ConeSobolevSpace Space1D Γ s) :
    fourierWeightLp (coneWeightedMultiplierOp s δ g hg_growth hC hg_bound u).1 =
      (memLp_top_of_bound (μ := volume)
        (aestronglyMeasurable_of_hasTemperateGrowth (hg_growth.mul (by
        have heq : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ δ : ℝ) : ℂ))) =
            fun ξ : Space1D ↦ (((1 + ‖ξ‖ ^ 2) ^ (δ / 2) : ℝ) : ℂ) := by
          ext ξ; rw [japaneseBracket_rpow_eq]
        have hbr :
            (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ δ : ℝ) : ℂ))).HasTemperateGrowth := by
          rw [heq]; fun_prop
        exact hbr))) C (.of_forall hg_bound)).toLp
        (fun ξ ↦ g ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ))) • fourierWeightLp u.1 := by
  have htemp_sd :
      (fun x : Space1D ↦ (((1 + ‖x‖ ^ 2) ^ ((s + δ) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hinv : FourierTransform.fourier
      (FourierTransform.fourierInv
        (TemperedDistribution.smulLeftCLM ℂ g
          (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ))))) =
      TemperedDistribution.smulLeftCLM ℂ g (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ))) :=
    (fourierEquiv ℂ (𝓢'(Space1D, ℂ))).apply_symm_apply _
  apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
  have hL :
      MeasureTheory.Lp.toTemperedDistribution
          (fourierWeightLp (coneWeightedMultiplierOp s δ g hg_growth hC hg_bound u).1) =
        TemperedDistribution.smulLeftCLM ℂ
          (g * fun x : Space1D ↦ (((1 + ‖x‖ ^ 2) ^ ((s + δ) / 2) : ℝ) : ℂ))
          (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ))) := by
    dsimp only [coneWeightedMultiplierOp]
    simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [fourierWeightLp_toTemperedDistribution,
      TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
      TemperedDistribution.fourierMultiplierCLM_apply, hinv,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg_growth htemp_sd]
  have h1 := fourierWeightLp_toTemperedDistribution u.1
  have hbr : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ δ : ℝ) : ℂ))).HasTemperateGrowth := by
    have heq : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ δ : ℝ) : ℂ))) =
        fun ξ : Space1D ↦ (((1 + ‖ξ‖ ^ 2) ^ (δ / 2) : ℝ) : ℂ) := by
      ext ξ; rw [japaneseBracket_rpow_eq]
    rw [heq]; fun_prop
  have hmul_eq :
      TemperedDistribution.smulLeftCLM ℂ
          (g * fun x : Space1D ↦ (((1 + ‖x‖ ^ 2) ^ ((s + δ) / 2) : ℝ) : ℂ))
          (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ))) =
        TemperedDistribution.smulLeftCLM ℂ
          (fun ξ : Space1D ↦ g ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ)))
          (TemperedDistribution.smulLeftCLM ℂ
            (fun x : Space1D ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
            (FourierTransform.fourier (u.1 : 𝓢'(Space1D, ℂ)))) := by
    have hfn :
        (g * fun x : Space1D ↦ (((1 + ‖x‖ ^ 2) ^ ((s + δ) / 2) : ℝ) : ℂ)) =
          (fun x : Space1D ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
            (g * fun ξ : Space1D ↦ (((japaneseBracket ξ ^ δ : ℝ) : ℂ))) := by
      ext ξ; simp only [Pi.mul_apply]; rw [japaneseBracket_rpow_eq]; norm_cast
      have hexp : (s + δ) / 2 = δ / 2 + s / 2 := by ring
      rw [hexp, Real.rpow_add (by positivity)]; push_cast; ring
    have hlam :
        (fun ξ : Space1D ↦ g ξ * (((japaneseBracket ξ ^ δ : ℝ) : ℂ))) =
          g * fun ξ : Space1D ↦ (((japaneseBracket ξ ^ δ : ℝ) : ℂ)) := rfl
    rw [hfn, hlam,
      ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) (hg_growth.mul hbr)]
  change MeasureTheory.Lp.toTemperedDistribution
      (fourierWeightLp (coneWeightedMultiplierOp s δ g hg_growth hC hg_bound u).1) = _
  rw [hL, hmul_eq, ← h1]
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
  change _ = MeasureTheory.Lp.toTemperedDistribution _ φ
  rw [MeasureTheory.Lp.toTemperedDistribution_apply]
  have hm_mem := memLp_top_of_bound (μ := volume)
    (aestronglyMeasurable_of_hasTemperateGrowth (hg_growth.mul hbr)) C (.of_forall hg_bound)
  refine integral_congr_ae ?_
  filter_upwards [coeFn_memLp_top_smul (hg_growth.mul hbr) hg_bound hm_mem
    (fourierWeightLp u.1)] with ξ hξ
  change ((SchwartzMap.smulLeftCLM ℂ (g * fun ξ ↦ (((japaneseBracket ξ ^ δ : ℝ) : ℂ)))) φ) ξ • _ =
    φ ξ • ((hm_mem.toLp (g * fun ξ ↦ (((japaneseBracket ξ ^ δ : ℝ) : ℂ))) •
      fourierWeightLp u.1 : Lp ℂ 2 volume) : Space1D → ℂ) ξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (hg_growth.mul hbr), smul_eq_mul, smul_eq_mul]
  ring

theorem cosMultiplier_bracket_bound (t : ℝ) (ξ : Space1D) :
    ‖cosMultiplier t ξ * (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ))‖ ≤ 1 := by
  simpa using norm_cosMultiplier_le_one t ξ

/-- Cosine linear wave propagator `u₀ ↦ 𝓕⁻¹(cos(2π t ξ) 𝓕 u₀)` on `H^s_Γ(ℝ)`. -/
def cosWaveOp {Γ : ProperCone ℝ Space1D} (s : ℝ) (t : ℝ) :
    ConeSobolevSpace Space1D Γ s →L[ℂ] ConeSobolevSpace Space1D Γ s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨sobolevEmbed (by linarith : s ≤ s + 0)
          (coneWeightedMultiplierOp (Γ := Γ) s 0 (cosMultiplier t)
            (hasTemperateGrowth_cosMultiplier t) zero_le_one
            (cosMultiplier_bracket_bound t) u).1, by
          rw [mem_coneSobolevSpace_iff, sobolevEmbed_toDistr]
          exact (coneWeightedMultiplierOp (Γ := Γ) s 0 (cosMultiplier t)
            (hasTemperateGrowth_cosMultiplier t) zero_le_one
            (cosMultiplier_bracket_bound t) u).2⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext; ext
        simp only [Submodule.coe_add, BesselPotentialSpace.toDistr_add,
          sobolevEmbed_toDistr, map_add]
      map_smul' := fun c u ↦ by
        apply Subtype.ext; ext
        simp only [Submodule.coe_smul, BesselPotentialSpace.toDistr_smul,
          sobolevEmbed_toDistr, map_smul, RingHom.id_apply] }
    1
    (fun u ↦ by
      rw [one_mul]
      change ‖sobolevEmbed (by linarith : s ≤ s + 0)
        (coneWeightedMultiplierOp (Γ := Γ) s 0 (cosMultiplier t)
          (hasTemperateGrowth_cosMultiplier t) zero_le_one
          (cosMultiplier_bracket_bound t) u).1‖ ≤ ‖u‖
      calc
        ‖sobolevEmbed (by linarith : s ≤ s + 0)
            (coneWeightedMultiplierOp (Γ := Γ) s 0 (cosMultiplier t)
              (hasTemperateGrowth_cosMultiplier t) zero_le_one
              (cosMultiplier_bracket_bound t) u).1‖
            ≤ ‖coneWeightedMultiplierOp (Γ := Γ) s 0 (cosMultiplier t)
                (hasTemperateGrowth_cosMultiplier t) zero_le_one
                (cosMultiplier_bracket_bound t) u‖ := norm_sobolevEmbed_le _ _
        _ ≤ 1 * ‖u‖ := norm_coneWeightedMultiplierOp_le _ _ _ _ _ _ u
        _ = ‖u‖ := one_mul _)

theorem cosWaveOp_toDistr {Γ : ProperCone ℝ Space1D} (s : ℝ) (t : ℝ)
    (u : ConeSobolevSpace Space1D Γ s) :
    ((cosWaveOp s t u).1 : 𝓢'(Space1D, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (cosMultiplier t) (u.1 : 𝓢'(Space1D, ℂ)) := by
  change (sobolevEmbed (by linarith : s ≤ s + 0)
    (coneWeightedMultiplierOp (Γ := Γ) s 0 (cosMultiplier t)
      (hasTemperateGrowth_cosMultiplier t) zero_le_one (cosMultiplier_bracket_bound t) u).1 :
    𝓢'(Space1D, ℂ)) = _
  rw [sobolevEmbed_toDistr]
  exact TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr _

theorem norm_cosWaveOp_le {Γ : ProperCone ℝ Space1D} (s : ℝ) (t : ℝ)
    (u : ConeSobolevSpace Space1D Γ s) :
    ‖cosWaveOp s t u‖ ≤ ‖u‖ := by
  have hop : ‖cosWaveOp (Γ := Γ) s t‖ ≤ 1 := by
    dsimp only [cosWaveOp]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc
    ‖cosWaveOp s t u‖ ≤ ‖cosWaveOp s t‖ * ‖u‖ := (cosWaveOp s t).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
    _ = ‖u‖ := one_mul _

theorem sincMultiplier_bracket_bound (t : ℝ) (ξ : Space1D) :
    ‖sincMultiplier t ξ * (((japaneseBracket ξ ^ (1 : ℝ) : ℝ) : ℂ))‖ ≤ 1 + |t| := by
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _), Real.rpow_one]
  exact norm_sincMultiplier_mul_bracket_le t ξ

/-- Sinc linear wave propagator `g ↦ 𝓕⁻¹(t · sinc(2π t ξ) 𝓕 g) : H^{s-1}_Γ(ℝ) → H^s_Γ(ℝ)`
with operator norm `≤ 1 + |t|`. -/
def sincWaveOp {Γ : ProperCone ℝ Space1D} (s : ℝ) (t : ℝ) :
    ConeSobolevSpace Space1D Γ (s - 1) →L[ℂ] ConeSobolevSpace Space1D Γ s :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨sobolevEmbed (by linarith : s ≤ (s - 1) + 1)
          (coneWeightedMultiplierOp (Γ := Γ) (s - 1) 1 (sincMultiplier t)
            (hasTemperateGrowth_sincMultiplier t) (by positivity)
            (sincMultiplier_bracket_bound t) v).1, by
          rw [mem_coneSobolevSpace_iff, sobolevEmbed_toDistr]
          exact (coneWeightedMultiplierOp (Γ := Γ) (s - 1) 1 (sincMultiplier t)
            (hasTemperateGrowth_sincMultiplier t) (by positivity)
            (sincMultiplier_bracket_bound t) v).2⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext; ext
        simp only [Submodule.coe_add, BesselPotentialSpace.toDistr_add,
          sobolevEmbed_toDistr, map_add]
      map_smul' := fun c u ↦ by
        apply Subtype.ext; ext
        simp only [Submodule.coe_smul, BesselPotentialSpace.toDistr_smul,
          sobolevEmbed_toDistr, map_smul, RingHom.id_apply] }
    (1 + |t|)
    (fun v ↦ by
      change ‖sobolevEmbed (by linarith : s ≤ (s - 1) + 1)
        (coneWeightedMultiplierOp (Γ := Γ) (s - 1) 1 (sincMultiplier t)
          (hasTemperateGrowth_sincMultiplier t) (by positivity)
          (sincMultiplier_bracket_bound t) v).1‖ ≤ (1 + |t|) * ‖v‖
      calc
        ‖sobolevEmbed (by linarith : s ≤ (s - 1) + 1)
            (coneWeightedMultiplierOp (Γ := Γ) (s - 1) 1 (sincMultiplier t)
              (hasTemperateGrowth_sincMultiplier t) (by positivity)
              (sincMultiplier_bracket_bound t) v).1‖
            ≤ ‖coneWeightedMultiplierOp (Γ := Γ) (s - 1) 1 (sincMultiplier t)
                (hasTemperateGrowth_sincMultiplier t) (by positivity)
                (sincMultiplier_bracket_bound t) v‖ := norm_sobolevEmbed_le _ _
        _ ≤ (1 + |t|) * ‖v‖ := norm_coneWeightedMultiplierOp_le _ _ _ _ _ _ v)

theorem sincWaveOp_toDistr {Γ : ProperCone ℝ Space1D} (s : ℝ) (t : ℝ)
    (v : ConeSobolevSpace Space1D Γ (s - 1)) :
    ((sincWaveOp s t v).1 : 𝓢'(Space1D, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (sincMultiplier t) (v.1 : 𝓢'(Space1D, ℂ)) := by
  change (sobolevEmbed (by linarith : s ≤ (s - 1) + 1)
    (coneWeightedMultiplierOp (Γ := Γ) (s - 1) 1 (sincMultiplier t)
      (hasTemperateGrowth_sincMultiplier t) (by positivity)
      (sincMultiplier_bracket_bound t) v).1 : 𝓢'(Space1D, ℂ)) = _
  rw [sobolevEmbed_toDistr]
  exact TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr _

theorem norm_sincWaveOp_le {Γ : ProperCone ℝ Space1D} (s : ℝ) (t : ℝ)
    (v : ConeSobolevSpace Space1D Γ (s - 1)) :
    ‖sincWaveOp s t v‖ ≤ (1 + |t|) * ‖v‖ := by
  have hop : ‖sincWaveOp (Γ := Γ) s t‖ ≤ 1 + |t| := by
    dsimp only [sincWaveOp]
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  calc
    ‖sincWaveOp s t v‖ ≤ ‖sincWaveOp s t‖ * ‖v‖ := (sincWaveOp s t).le_opNorm v
    _ ≤ (1 + |t|) * ‖v‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)

theorem cosDerivMultiplier_bracket_bound (t : ℝ) (ξ : Space1D) :
    ‖cosDerivMultiplier t ξ * (((japaneseBracket ξ ^ (-1 : ℝ) : ℝ) : ℂ))‖ ≤ 2 * Real.pi := by
  dsimp [cosDerivMultiplier]
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _),
    Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ (japaneseBracket_pos _)]
  have hnorm : |ξ 0| ≤ japaneseBracket ξ := by
    have : |ξ 0| = ‖ξ‖ := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [this]; exact norm_le_japaneseBracket ξ
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
  calc
    2 * Real.pi * |ξ 0| * |Real.sin (2 * Real.pi * t * ξ 0)|
        ≤ 2 * Real.pi * japaneseBracket ξ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnorm (by positivity))
            (Real.abs_sin_le_one _) (abs_nonneg _)
            (mul_nonneg (by positivity) (japaneseBracket_pos ξ).le)
    _ = 2 * Real.pi * japaneseBracket ξ := by ring

/-- Time-derivative operator `u₀ ↦ 𝓕⁻¹(-2π ξ₀ sin(2π t ξ₀) 𝓕 u₀) : H^s_Γ(ℝ) → H^{s-1}_Γ(ℝ)`. -/
def cosDerivWaveOp {Γ : ProperCone ℝ Space1D} (s : ℝ) (t : ℝ) :
    ConeSobolevSpace Space1D Γ s →L[ℂ] ConeSobolevSpace Space1D Γ (s - 1) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨sobolevEmbed (by linarith : s - 1 ≤ s + (-1))
          (coneWeightedMultiplierOp (Γ := Γ) s (-1) (cosDerivMultiplier t)
            (hasTemperateGrowth_cosDerivMultiplier t) (by positivity)
            (cosDerivMultiplier_bracket_bound t) u).1, by
          rw [mem_coneSobolevSpace_iff, sobolevEmbed_toDistr]
          exact (coneWeightedMultiplierOp (Γ := Γ) s (-1) (cosDerivMultiplier t)
            (hasTemperateGrowth_cosDerivMultiplier t) (by positivity)
            (cosDerivMultiplier_bracket_bound t) u).2⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext; ext
        simp only [Submodule.coe_add, BesselPotentialSpace.toDistr_add,
          sobolevEmbed_toDistr, map_add]
      map_smul' := fun c u ↦ by
        apply Subtype.ext; ext
        simp only [Submodule.coe_smul, BesselPotentialSpace.toDistr_smul,
          sobolevEmbed_toDistr, map_smul, RingHom.id_apply] }
    (2 * Real.pi)
    (fun u ↦ by
      change ‖sobolevEmbed (by linarith : s - 1 ≤ s + (-1))
        (coneWeightedMultiplierOp (Γ := Γ) s (-1) (cosDerivMultiplier t)
          (hasTemperateGrowth_cosDerivMultiplier t) (by positivity)
          (cosDerivMultiplier_bracket_bound t) u).1‖ ≤ 2 * Real.pi * ‖u‖
      calc
        ‖sobolevEmbed (by linarith : s - 1 ≤ s + (-1))
            (coneWeightedMultiplierOp (Γ := Γ) s (-1) (cosDerivMultiplier t)
              (hasTemperateGrowth_cosDerivMultiplier t) (by positivity)
              (cosDerivMultiplier_bracket_bound t) u).1‖
            ≤ ‖coneWeightedMultiplierOp (Γ := Γ) s (-1) (cosDerivMultiplier t)
                (hasTemperateGrowth_cosDerivMultiplier t) (by positivity)
                (cosDerivMultiplier_bracket_bound t) u‖ := norm_sobolevEmbed_le _ _
        _ ≤ (2 * Real.pi) * ‖u‖ := norm_coneWeightedMultiplierOp_le _ _ _ _ _ _ u)

theorem cosDerivWaveOp_toDistr {Γ : ProperCone ℝ Space1D} (s : ℝ) (t : ℝ)
    (u : ConeSobolevSpace Space1D Γ s) :
    ((cosDerivWaveOp s t u).1 : 𝓢'(Space1D, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ (cosDerivMultiplier t)
        (u.1 : 𝓢'(Space1D, ℂ)) := by
  change (sobolevEmbed (by linarith : s - 1 ≤ s + (-1))
    (coneWeightedMultiplierOp (Γ := Γ) s (-1) (cosDerivMultiplier t)
      (hasTemperateGrowth_cosDerivMultiplier t) (by positivity)
      (cosDerivMultiplier_bracket_bound t) u).1 : 𝓢'(Space1D, ℂ)) = _
  rw [sobolevEmbed_toDistr]
  exact TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr _

@[simp]
theorem cosDerivWaveOp_zero {Γ : ProperCone ℝ Space1D} (s : ℝ)
    (u : ConeSobolevSpace Space1D Γ s) :
    cosDerivWaveOp s 0 u = 0 := by
  apply Subtype.ext; ext
  rw [cosDerivWaveOp_toDistr]
  have h0 : cosDerivMultiplier 0 = fun _ : Space1D ↦ (0 : ℂ) := by
    ext ξ; simp [cosDerivMultiplier]
  rw [h0, TemperedDistribution.fourierMultiplierCLM_const, zero_smul]
  rfl

/-- Spatial Laplacian Fourier symbol `ξ ↦ -(2π ξ₀)²` of `∂_x²` on `ℝ^1`. -/
def laplacianMultiplier1D (ξ : Space1D) : ℂ :=
  ((-((2 * Real.pi * ξ 0) ^ 2) : ℝ) : ℂ)

theorem laplacianMultiplier1D_def (ξ : Space1D) :
    laplacianMultiplier1D ξ = ((-((2 * Real.pi * ξ 0) ^ 2) : ℝ) : ℂ) :=
  rfl

theorem hasTemperateGrowth_laplacianMultiplier1D :
    Function.HasTemperateGrowth laplacianMultiplier1D := by
  have hlin : Function.HasTemperateGrowth (fun ξ : Space1D ↦ (2 * Real.pi) * ξ 0) :=
    (Function.HasTemperateGrowth.const (2 * Real.pi)).mul hasTemperateGrowth_coord0
  have hcast : Function.HasTemperateGrowth
      (fun ξ : Space1D ↦ ((-(((2 * Real.pi) * ξ 0) ^ 2) : ℝ) : ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp ((hlin.pow 2).neg)
  have heq : laplacianMultiplier1D =
      fun ξ : Space1D ↦ ((-(((2 * Real.pi) * ξ 0) ^ 2) : ℝ) : ℂ) := by
    ext ξ; rw [laplacianMultiplier1D_def]
  rw [heq]; exact hcast

theorem laplacianMultiplier1D_bracket_bound (ξ : Space1D) :
    ‖laplacianMultiplier1D ξ * (((japaneseBracket ξ ^ (-2 : ℝ) : ℝ) : ℂ))‖ ≤
      (2 * Real.pi) ^ 2 := by
  dsimp [laplacianMultiplier1D]
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _),
    Real.rpow_neg (japaneseBracket_pos _).le, Real.rpow_two,
    ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos (japaneseBracket_pos ξ))]
  have hnorm : |ξ 0| ≤ japaneseBracket ξ := by
    have : |ξ 0| = ‖ξ‖ := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    rw [this]; exact norm_le_japaneseBracket ξ
  rw [abs_neg, abs_pow, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
  have hsq : |ξ 0| ^ 2 ≤ japaneseBracket ξ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hnorm 2
  calc
    (2 * Real.pi * |ξ 0|) ^ 2 = (2 * Real.pi) ^ 2 * |ξ 0| ^ 2 := by ring
    _ ≤ (2 * Real.pi) ^ 2 * japaneseBracket ξ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Spatial second-derivative operator `∂_x² : H^s_Γ(ℝ) →L[ℂ] H^{s-2}_Γ(ℝ)`. -/
def spatialLaplacianConeOp {Γ : ProperCone ℝ Space1D} (s : ℝ) :
    ConeSobolevSpace Space1D Γ s →L[ℂ] ConeSobolevSpace Space1D Γ (s - 2) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨sobolevEmbed (by linarith : s - 2 ≤ s + (-2))
          (coneWeightedMultiplierOp (Γ := Γ) s (-2) laplacianMultiplier1D
            hasTemperateGrowth_laplacianMultiplier1D (by positivity)
            laplacianMultiplier1D_bracket_bound u).1, by
          rw [mem_coneSobolevSpace_iff, sobolevEmbed_toDistr]
          exact (coneWeightedMultiplierOp (Γ := Γ) s (-2) laplacianMultiplier1D
            hasTemperateGrowth_laplacianMultiplier1D (by positivity)
            laplacianMultiplier1D_bracket_bound u).2⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext; ext
        simp only [Submodule.coe_add, BesselPotentialSpace.toDistr_add,
          sobolevEmbed_toDistr, map_add]
      map_smul' := fun c u ↦ by
        apply Subtype.ext; ext
        simp only [Submodule.coe_smul, BesselPotentialSpace.toDistr_smul,
          sobolevEmbed_toDistr, map_smul, RingHom.id_apply] }
    ((2 * Real.pi) ^ 2)
    (fun u ↦ by
      change ‖sobolevEmbed (by linarith : s - 2 ≤ s + (-2))
        (coneWeightedMultiplierOp (Γ := Γ) s (-2) laplacianMultiplier1D
          hasTemperateGrowth_laplacianMultiplier1D (by positivity)
          laplacianMultiplier1D_bracket_bound u).1‖ ≤ (2 * Real.pi) ^ 2 * ‖u‖
      calc
        ‖sobolevEmbed (by linarith : s - 2 ≤ s + (-2))
            (coneWeightedMultiplierOp (Γ := Γ) s (-2) laplacianMultiplier1D
              hasTemperateGrowth_laplacianMultiplier1D (by positivity)
              laplacianMultiplier1D_bracket_bound u).1‖
            ≤ ‖coneWeightedMultiplierOp (Γ := Γ) s (-2) laplacianMultiplier1D
                hasTemperateGrowth_laplacianMultiplier1D (by positivity)
                laplacianMultiplier1D_bracket_bound u‖ := norm_sobolevEmbed_le _ _
        _ ≤ (2 * Real.pi) ^ 2 * ‖u‖ := norm_coneWeightedMultiplierOp_le _ _ _ _ _ _ u)

theorem spatialLaplacianConeOp_toDistr {Γ : ProperCone ℝ Space1D} (s : ℝ)
    (u : ConeSobolevSpace Space1D Γ s) :
    ((spatialLaplacianConeOp s u).1 : 𝓢'(Space1D, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ laplacianMultiplier1D
        (u.1 : 𝓢'(Space1D, ℂ)) := by
  change (sobolevEmbed (by linarith : s - 2 ≤ s + (-2))
    (coneWeightedMultiplierOp (Γ := Γ) s (-2) laplacianMultiplier1D
      hasTemperateGrowth_laplacianMultiplier1D (by positivity)
      laplacianMultiplier1D_bracket_bound u).1 : 𝓢'(Space1D, ℂ)) = _
  rw [sobolevEmbed_toDistr]
  exact TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr _

@[simp]
theorem cosWaveOp_zero {Γ : ProperCone ℝ Space1D} (s : ℝ)
    (u : ConeSobolevSpace Space1D Γ s) :
    cosWaveOp s 0 u = u := by
  apply Subtype.ext
  ext
  rw [cosWaveOp_toDistr]
  have h0 : cosMultiplier 0 = fun _ : Space1D ↦ (1 : ℂ) := by
    ext ξ; simp [cosMultiplier]
  rw [h0, TemperedDistribution.fourierMultiplierCLM_const, one_smul]
  rfl

@[simp]
theorem sincWaveOp_zero {Γ : ProperCone ℝ Space1D} (s : ℝ)
    (v : ConeSobolevSpace Space1D Γ (s - 1)) :
    sincWaveOp s 0 v = 0 := by
  apply Subtype.ext
  ext
  rw [sincWaveOp_toDistr]
  have h0 : sincMultiplier 0 = fun _ : Space1D ↦ (0 : ℂ) := by
    ext ξ; simp [sincMultiplier]
  rw [h0, TemperedDistribution.fourierMultiplierCLM_const, zero_smul]
  rfl

/-- Strong convergence in `L^2(ℝ^1)` for uniformly bounded pointwise-convergent multipliers. -/
theorem tendsto_lp_smul_of_tendsto_pointwise {C : ℝ}
    (g : ℕ → Space1D → ℂ) (g₀ : Space1D → ℂ)
    (hg_growth : ∀ n, (g n).HasTemperateGrowth)
    (hg₀_growth : g₀.HasTemperateGrowth)
    (hg_bound : ∀ n ξ, ‖g n ξ‖ ≤ C) (hg₀_bound : ∀ ξ, ‖g₀ ξ‖ ≤ C)
    (hg_tendsto : ∀ ξ, Tendsto (fun n ↦ g n ξ) atTop (𝓝 (g₀ ξ)))
    (w : Lp ℂ 2 (volume : Measure Space1D)) :
    Tendsto (fun n ↦
      (memLp_top_of_bound (μ := volume) (hg_growth n).1.continuous.aestronglyMeasurable
        C (.of_forall (hg_bound n))).toLp (g n) • w)
      atTop (𝓝 ((memLp_top_of_bound (μ := volume) hg₀_growth.1.continuous.aestronglyMeasurable
        C (.of_forall hg₀_bound)).toLp g₀ • w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom_int :
      Integrable (fun ξ : Space1D ↦ (2 * C) ^ 2 * ‖(w : Space1D → ℂ) ξ‖ ^ 2) volume := by
    have h1 :=
      ((Lp.memLp w).integrable_norm_rpow (by norm_num) (by norm_num)).const_mul ((2 * C) ^ 2)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h1
  have hsq : Tendsto (fun n ↦
      ∫ ξ : Space1D, ‖g n ξ - g₀ ξ‖ ^ 2 * ‖(w : Space1D → ℂ) ξ‖ ^ 2) atTop (𝓝 0) := by
    have hlim : (∫ ξ : Space1D, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← hlim]
    refine tendsto_integral_of_dominated_convergence
      (fun ξ ↦ (2 * C) ^ 2 * ‖(w : Space1D → ℂ) ξ‖ ^ 2)
      (fun n ↦ (((aestronglyMeasurable_of_hasTemperateGrowth (hg_growth n)).sub
        (aestronglyMeasurable_of_hasTemperateGrowth hg₀_growth)).norm.pow 2).mul
        ((Lp.memLp w).norm.aestronglyMeasurable.pow 2))
      hdom_int
      (fun n ↦ Filter.Eventually.of_forall fun ξ ↦ ?_)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hg_bound n ξ, hg₀_bound ξ])) 2) (sq_nonneg _)
    · have hsub0 : Tendsto (fun n ↦ ‖g n ξ - g₀ ξ‖) atTop (𝓝 0) := by
        simpa using ((hg_tendsto ξ).sub (tendsto_const_nhds (x := g₀ ξ))).norm
      have h0 : Tendsto (fun n ↦ ‖g n ξ - g₀ ξ‖ ^ 2 * ‖(w : Space1D → ℂ) ξ‖ ^ 2)
          atTop (𝓝 (0 ^ 2 * ‖(w : Space1D → ℂ) ξ‖ ^ 2)) :=
        (hsub0.pow 2).mul tendsto_const_nhds
      simpa using h0
  have hnorm_le : ∀ n,
      ‖(memLp_top_of_bound (μ := volume) (aestronglyMeasurable_of_hasTemperateGrowth (hg_growth n))
          C (.of_forall (hg_bound n))).toLp (g n) • w -
        (memLp_top_of_bound (μ := volume) (aestronglyMeasurable_of_hasTemperateGrowth hg₀_growth)
          C (.of_forall hg₀_bound)).toLp g₀ • w‖ ≤
      Real.sqrt (∫ ξ : Space1D, ‖g n ξ - g₀ ξ‖ ^ 2 * ‖(w : Space1D → ℂ) ξ‖ ^ 2) := by
    intro n
    rw [← real_sqrt_integral_norm_sq_eq_norm]
    refine Real.sqrt_le_sqrt
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hdom_int.mono'
          ((((aestronglyMeasurable_of_hasTemperateGrowth (hg_growth n)).sub
            (aestronglyMeasurable_of_hasTemperateGrowth hg₀_growth)).norm.pow 2).mul
            ((Lp.memLp w).norm.aestronglyMeasurable.pow 2))
          (Filter.Eventually.of_forall fun ξ ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _)
                ((norm_sub_le _ _).trans (by linarith [hg_bound n ξ, hg₀_bound ξ])) 2)
              (sq_nonneg _))) ?_)
    have hm1 := memLp_top_of_bound (μ := volume)
      (aestronglyMeasurable_of_hasTemperateGrowth (hg_growth n)) C (.of_forall (hg_bound n))
    have hm0 := memLp_top_of_bound (μ := volume)
      (aestronglyMeasurable_of_hasTemperateGrowth hg₀_growth) C (.of_forall hg₀_bound)
    filter_upwards [Lp.coeFn_sub (hm1.toLp (g n) • w) (hm0.toLp g₀ • w),
      coeFn_memLp_top_smul (hg_growth n) (hg_bound n) hm1 w,
      coeFn_memLp_top_smul hg₀_growth hg₀_bound hm0 w] with ξ hsubξ hs1ξ hs0ξ
    rw [hsubξ, Pi.sub_apply, hs1ξ, hs0ξ, ← sub_mul, norm_mul, mul_pow]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hsq.sqrt)
    (fun _ ↦ norm_nonneg _) hnorm_le

/-- Strong continuity of `t ↦ cosWaveOp s t u` in `H^s_Γ(ℝ)`. -/
theorem continuous_cosWaveOp {Γ : ProperCone ℝ Space1D} (s : ℝ)
    (u : ConeSobolevSpace Space1D Γ s) :
    Continuous (fun t : ℝ ↦ cosWaveOp s t u) := by
  rw [continuous_iff_seqContinuous]
  intro tn t₀ htn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbr0 : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ))).HasTemperateGrowth := by
    have heq : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ))) =
        fun _ : Space1D ↦ (1 : ℂ) := by
      ext ξ; simp
    rw [heq]; fun_prop
  have hten := tendsto_lp_smul_of_tendsto_pointwise
    (fun n ↦ cosMultiplier (tn n) * fun ξ : Space1D ↦ (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ)))
    (cosMultiplier t₀ * fun ξ : Space1D ↦ (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ)))
    (fun n ↦ (hasTemperateGrowth_cosMultiplier (tn n)).mul hbr0)
    ((hasTemperateGrowth_cosMultiplier t₀).mul hbr0)
    (fun n ξ ↦ cosMultiplier_bracket_bound (tn n) ξ)
    (fun ξ ↦ cosMultiplier_bracket_bound t₀ ξ)
    (fun ξ ↦ by
      simp only [Pi.mul_apply, cosMultiplier]
      have hc : Continuous (fun t : ℝ ↦
          ((Real.cos (2 * Real.pi * t * ξ 0) : ℝ) : ℂ) *
            (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ))) := by fun_prop
      exact (hc.tendsto t₀).comp htn)
    (fourierWeightLp u.1)
  rw [tendsto_iff_norm_sub_tendsto_zero] at hten
  refine hten.congr fun n ↦ ?_
  have hrhs_eq :
      ‖cosWaveOp s (tn n) u - cosWaveOp s t₀ u‖ =
        ‖fourierWeightLp (cosWaveOp s (tn n) u - cosWaveOp s t₀ u).1‖ :=
    (norm_fourierWeightLp_eq (cosWaveOp s (tn n) u - cosWaveOp s t₀ u).1).symm
  change ‖_‖ = ‖cosWaveOp s (tn n) u - cosWaveOp s t₀ u‖
  rw [hrhs_eq]
  refine congrArg norm ?_
  apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
  have h1 := fourierWeightLp_coneWeightedMultiplierOp s 0 (cosMultiplier (tn n))
    (hasTemperateGrowth_cosMultiplier (tn n)) zero_le_one
    (cosMultiplier_bracket_bound (tn n)) u
  have h2 := fourierWeightLp_coneWeightedMultiplierOp s 0 (cosMultiplier t₀)
    (hasTemperateGrowth_cosMultiplier t₀) zero_le_one
    (cosMultiplier_bracket_bound t₀) u
  have h1' := congr_arg MeasureTheory.Lp.toTemperedDistribution h1
  have h2' := congr_arg MeasureTheory.Lp.toTemperedDistribution h2
  rw [fourierWeightLp_toTemperedDistribution] at h1' h2'
  have hL_sub :
      MeasureTheory.Lp.toTemperedDistribution
          (fourierWeightLp (cosWaveOp s (tn n) u - cosWaveOp s t₀ u).1) =
        MeasureTheory.Lp.toTemperedDistribution (fourierWeightLp (cosWaveOp s (tn n) u).1) -
          MeasureTheory.Lp.toTemperedDistribution (fourierWeightLp (cosWaveOp s t₀ u).1) := by
    rw [fourierWeightLp_toTemperedDistribution, fourierWeightLp_toTemperedDistribution,
      fourierWeightLp_toTemperedDistribution, Submodule.coe_sub,
      BesselPotentialSpace.toDistr_sub]
    have hf_sub :
        FourierTransform.fourier
            (((cosWaveOp s (tn n) u).1 : 𝓢'(Space1D, ℂ)) -
              ((cosWaveOp s t₀ u).1 : 𝓢'(Space1D, ℂ))) =
          FourierTransform.fourier ((cosWaveOp s (tn n) u).1 : 𝓢'(Space1D, ℂ)) -
            FourierTransform.fourier ((cosWaveOp s t₀ u).1 : 𝓢'(Space1D, ℂ)) :=
      (fourierEquiv ℂ (𝓢'(Space1D, ℂ))).map_sub _ _
    rw [hf_sub, map_sub]
  have hR_sub :
      MeasureTheory.Lp.toTemperedDistribution
          ((memLp_top_of_bound (μ := volume)
              (aestronglyMeasurable_of_hasTemperateGrowth
                ((hasTemperateGrowth_cosMultiplier (tn n)).mul hbr0))
              1 (.of_forall (cosMultiplier_bracket_bound (tn n)))).toLp
              (cosMultiplier (tn n) * fun ξ ↦ (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ))) •
            fourierWeightLp u.1 -
          (memLp_top_of_bound (μ := volume)
              (aestronglyMeasurable_of_hasTemperateGrowth
                ((hasTemperateGrowth_cosMultiplier t₀).mul hbr0))
              1 (.of_forall (cosMultiplier_bracket_bound t₀))).toLp
              (cosMultiplier t₀ * fun ξ ↦ (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ))) •
            fourierWeightLp u.1) =
        MeasureTheory.Lp.toTemperedDistribution
            ((memLp_top_of_bound (μ := volume)
                (aestronglyMeasurable_of_hasTemperateGrowth
                  ((hasTemperateGrowth_cosMultiplier (tn n)).mul hbr0))
                1 (.of_forall (cosMultiplier_bracket_bound (tn n)))).toLp
                (fun ξ ↦ cosMultiplier (tn n) ξ * (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ))) •
              fourierWeightLp u.1) -
          MeasureTheory.Lp.toTemperedDistribution
            ((memLp_top_of_bound (μ := volume)
                (aestronglyMeasurable_of_hasTemperateGrowth
                  ((hasTemperateGrowth_cosMultiplier t₀).mul hbr0))
                1 (.of_forall (cosMultiplier_bracket_bound t₀))).toLp
                (fun ξ ↦ cosMultiplier t₀ ξ * (((japaneseBracket ξ ^ (0 : ℝ) : ℝ) : ℂ))) •
              fourierWeightLp u.1) := by
    rw [MeasureTheory.Lp.toTemperedDistribution_sub]; rfl
  have hexp0 : (s + 0) / 2 = s / 2 := by ring
  simp only [hexp0] at h1' h2'
  have hc1 :
      ((cosWaveOp s (tn n) u).1 : 𝓢'(Space1D, ℂ)) =
        ((coneWeightedMultiplierOp (Γ := Γ) s 0 (cosMultiplier (tn n))
          (hasTemperateGrowth_cosMultiplier (tn n)) zero_le_one
          (cosMultiplier_bracket_bound (tn n)) u).1 : 𝓢'(Space1D, ℂ)) :=
    sobolevEmbed_toDistr _ _
  have hc2 :
      ((cosWaveOp s t₀ u).1 : 𝓢'(Space1D, ℂ)) =
        ((coneWeightedMultiplierOp (Γ := Γ) s 0 (cosMultiplier t₀)
          (hasTemperateGrowth_cosMultiplier t₀) zero_le_one
          (cosMultiplier_bracket_bound t₀) u).1 : 𝓢'(Space1D, ℂ)) :=
    sobolevEmbed_toDistr _ _
  change MeasureTheory.Lp.toTemperedDistribution _ = MeasureTheory.Lp.toTemperedDistribution _
  rw [hR_sub, hL_sub, fourierWeightLp_toTemperedDistribution,
    fourierWeightLp_toTemperedDistribution, hc1, hc2, h1', h2']

/-- Strong continuity of `t ↦ sincWaveOp s t v` in `H^s_Γ(ℝ)`. -/
theorem continuous_sincWaveOp {Γ : ProperCone ℝ Space1D} (s : ℝ)
    (v : ConeSobolevSpace Space1D Γ (s - 1)) :
    Continuous (fun t : ℝ ↦ sincWaveOp s t v) := by
  rw [continuous_iff_seqContinuous]
  intro tn t₀ htn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨R, hR_pos, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ n, |tn n| ≤ R ∧ |t₀| ≤ R := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto _ htn)
    refine ⟨max 1 (max B |t₀|), by positivity, fun n ↦
      ⟨?_, le_trans (le_max_right _ _) (le_max_right _ _)⟩⟩
    have hbn : |tn n| ≤ B := by
      simpa [Real.norm_eq_abs] using hB (tn n) (mem_range_self n)
    exact hbn.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hbr1 : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ (1 : ℝ) : ℝ) : ℂ))).HasTemperateGrowth := by
    have heq : (fun ξ : Space1D ↦ (((japaneseBracket ξ ^ (1 : ℝ) : ℝ) : ℂ))) =
        fun ξ : Space1D ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
      ext ξ; rw [japaneseBracket_rpow_eq]
    rw [heq]; fun_prop
  have hten := tendsto_lp_smul_of_tendsto_pointwise (C := 1 + R)
    (fun n ↦ sincMultiplier (tn n) * fun ξ : Space1D ↦ (((japaneseBracket ξ ^ (1 : ℝ) : ℝ) : ℂ)))
    (sincMultiplier t₀ * fun ξ : Space1D ↦ (((japaneseBracket ξ ^ (1 : ℝ) : ℝ) : ℂ)))
    (fun n ↦ (hasTemperateGrowth_sincMultiplier (tn n)).mul hbr1)
    ((hasTemperateGrowth_sincMultiplier t₀).mul hbr1)
    (fun n ξ ↦ (sincMultiplier_bracket_bound (tn n) ξ).trans (by linarith [(hR n).1]))
    (fun ξ ↦ (sincMultiplier_bracket_bound t₀ ξ).trans (by linarith [(hR 0).2]))
    (fun ξ ↦ by
      simp only [Pi.mul_apply, sincMultiplier]
      have hsinc_c : Continuous Real.sinc := Real.continuous_sinc
      have hc : Continuous (fun t : ℝ ↦
          ((t * Real.sinc (2 * Real.pi * t * ξ 0) : ℝ) : ℂ) *
            (((japaneseBracket ξ ^ (1 : ℝ) : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.comp (continuous_id.mul
          (hsinc_c.comp (by fun_prop)))).mul continuous_const
      exact (hc.tendsto t₀).comp htn)
    (fourierWeightLp v.1)
  rw [tendsto_iff_norm_sub_tendsto_zero] at hten
  refine hten.congr fun n ↦ ?_
  have hrhs_eq :
      ‖sincWaveOp s (tn n) v - sincWaveOp s t₀ v‖ =
        ‖fourierWeightLp (sincWaveOp s (tn n) v - sincWaveOp s t₀ v).1‖ :=
    (norm_fourierWeightLp_eq (sincWaveOp s (tn n) v - sincWaveOp s t₀ v).1).symm
  change ‖_‖ = ‖sincWaveOp s (tn n) v - sincWaveOp s t₀ v‖
  rw [hrhs_eq]
  refine congrArg norm ?_
  apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
  have h1 := fourierWeightLp_coneWeightedMultiplierOp (s - 1) 1 (sincMultiplier (tn n))
    (hasTemperateGrowth_sincMultiplier (tn n)) (by positivity)
    (sincMultiplier_bracket_bound (tn n)) v
  have h2 := fourierWeightLp_coneWeightedMultiplierOp (s - 1) 1 (sincMultiplier t₀)
    (hasTemperateGrowth_sincMultiplier t₀) (by positivity)
    (sincMultiplier_bracket_bound t₀) v
  have h1' := congr_arg MeasureTheory.Lp.toTemperedDistribution h1
  have h2' := congr_arg MeasureTheory.Lp.toTemperedDistribution h2
  rw [fourierWeightLp_toTemperedDistribution] at h1' h2'
  have hL_sub :
      MeasureTheory.Lp.toTemperedDistribution
          (fourierWeightLp (sincWaveOp s (tn n) v - sincWaveOp s t₀ v).1) =
        MeasureTheory.Lp.toTemperedDistribution (fourierWeightLp (sincWaveOp s (tn n) v).1) -
          MeasureTheory.Lp.toTemperedDistribution (fourierWeightLp (sincWaveOp s t₀ v).1) := by
    rw [fourierWeightLp_toTemperedDistribution, fourierWeightLp_toTemperedDistribution,
      fourierWeightLp_toTemperedDistribution, Submodule.coe_sub,
      BesselPotentialSpace.toDistr_sub]
    have hf_sub :
        FourierTransform.fourier
            (((sincWaveOp s (tn n) v).1 : 𝓢'(Space1D, ℂ)) -
              ((sincWaveOp s t₀ v).1 : 𝓢'(Space1D, ℂ))) =
          FourierTransform.fourier ((sincWaveOp s (tn n) v).1 : 𝓢'(Space1D, ℂ)) -
            FourierTransform.fourier ((sincWaveOp s t₀ v).1 : 𝓢'(Space1D, ℂ)) :=
      (fourierEquiv ℂ (𝓢'(Space1D, ℂ))).map_sub _ _
    rw [hf_sub, map_sub]
  have hR_sub :
      MeasureTheory.Lp.toTemperedDistribution
          ((memLp_top_of_bound (μ := volume)
              (aestronglyMeasurable_of_hasTemperateGrowth
                ((hasTemperateGrowth_sincMultiplier (tn n)).mul hbr1))
              (1 + R)
              (.of_forall fun ξ ↦
                (sincMultiplier_bracket_bound (tn n) ξ).trans (by linarith [(hR n).1]))).toLp
              (sincMultiplier (tn n) * fun ξ ↦ (((japaneseBracket ξ ^ (1 : ℝ) : ℝ) : ℂ))) •
            fourierWeightLp v.1 -
          (memLp_top_of_bound (μ := volume)
              (aestronglyMeasurable_of_hasTemperateGrowth
                ((hasTemperateGrowth_sincMultiplier t₀).mul hbr1))
              (1 + R)
              (.of_forall fun ξ ↦
                (sincMultiplier_bracket_bound t₀ ξ).trans (by linarith [(hR 0).2]))).toLp
              (sincMultiplier t₀ * fun ξ ↦ (((japaneseBracket ξ ^ (1 : ℝ) : ℝ) : ℂ))) •
            fourierWeightLp v.1) =
        MeasureTheory.Lp.toTemperedDistribution
            ((memLp_top_of_bound (μ := volume)
                (aestronglyMeasurable_of_hasTemperateGrowth
                  ((hasTemperateGrowth_sincMultiplier (tn n)).mul hbr1))
                (1 + R)
                (.of_forall fun ξ ↦
                  (sincMultiplier_bracket_bound (tn n) ξ).trans (by linarith [(hR n).1]))).toLp
                (fun ξ ↦ sincMultiplier (tn n) ξ * (((japaneseBracket ξ ^ (1 : ℝ) : ℝ) : ℂ))) •
              fourierWeightLp v.1) -
          MeasureTheory.Lp.toTemperedDistribution
            ((memLp_top_of_bound (μ := volume)
                (aestronglyMeasurable_of_hasTemperateGrowth
                  ((hasTemperateGrowth_sincMultiplier t₀).mul hbr1))
                (1 + R)
                (.of_forall fun ξ ↦
                  (sincMultiplier_bracket_bound t₀ ξ).trans (by linarith [(hR 0).2]))).toLp
                (fun ξ ↦ sincMultiplier t₀ ξ * (((japaneseBracket ξ ^ (1 : ℝ) : ℝ) : ℂ))) •
              fourierWeightLp v.1) := by
    rw [MeasureTheory.Lp.toTemperedDistribution_sub]; rfl
  have hexp1 : (s - 1 + 1) / 2 = s / 2 := by ring
  simp only [hexp1] at h1' h2'
  have hs1 :
      ((sincWaveOp s (tn n) v).1 : 𝓢'(Space1D, ℂ)) =
        ((coneWeightedMultiplierOp (Γ := Γ) (s - 1) 1 (sincMultiplier (tn n))
          (hasTemperateGrowth_sincMultiplier (tn n)) (by positivity)
          (sincMultiplier_bracket_bound (tn n)) v).1 : 𝓢'(Space1D, ℂ)) :=
    sobolevEmbed_toDistr _ _
  have hs2 :
      ((sincWaveOp s t₀ v).1 : 𝓢'(Space1D, ℂ)) =
        ((coneWeightedMultiplierOp (Γ := Γ) (s - 1) 1 (sincMultiplier t₀)
          (hasTemperateGrowth_sincMultiplier t₀) (by positivity)
          (sincMultiplier_bracket_bound t₀) v).1 : 𝓢'(Space1D, ℂ)) :=
    sobolevEmbed_toDistr _ _
  change MeasureTheory.Lp.toTemperedDistribution _ = MeasureTheory.Lp.toTemperedDistribution _
  rw [hR_sub, hL_sub, fourierWeightLp_toTemperedDistribution,
    fourierWeightLp_toTemperedDistribution, hs1, hs2, h1', h2']

/-- Joint continuity of `(t, w) ↦ sincWaveOp s t w` on `ℝ × H^{s-1}_Γ(ℝ)`. -/
theorem continuous_sincWaveOp_uncurry {Γ : ProperCone ℝ Space1D} (s : ℝ) :
    Continuous (fun p : ℝ × ConeSobolevSpace Space1D Γ (s - 1) ↦ sincWaveOp s p.1 p.2) := by
  rw [continuous_iff_seqContinuous]
  intro pn p₀ hpn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let lhs : ℕ → ℝ := fun n ↦ ‖sincWaveOp s (pn n).1 (pn n).2 - sincWaveOp s p₀.1 p₀.2‖
  let rhs : ℕ → ℝ := fun n ↦
    (1 + |(pn n).1|) * ‖(pn n).2 - p₀.2‖ +
      ‖sincWaveOp s (pn n).1 p₀.2 - sincWaveOp s p₀.1 p₀.2‖
  change Tendsto lhs atTop (𝓝 0)
  have hdecomp : ∀ n, lhs n ≤ rhs n := by
    intro n
    dsimp only [lhs, rhs]
    let a := sincWaveOp s (pn n).1 (pn n).2
    let b := sincWaveOp s (pn n).1 p₀.2
    let c := sincWaveOp s p₀.1 p₀.2
    have htri : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := norm_sub_le_norm_sub_add_norm_sub a b c
    have hab : ‖a - b‖ ≤ (1 + |(pn n).1|) * ‖(pn n).2 - p₀.2‖ := by
      have heq : a - b = sincWaveOp s (pn n).1 ((pn n).2 - p₀.2) :=
        (map_sub (sincWaveOp s (pn n).1) (pn n).2 p₀.2).symm
      rw [heq]
      exact norm_sincWaveOp_le s (pn n).1 _
    linarith
  have h1 : Tendsto (fun n ↦ (1 + |(pn n).1|) * ‖(pn n).2 - p₀.2‖) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n ↦ 1 + |(pn n).1|) atTop (𝓝 (1 + |p₀.1|)) :=
      tendsto_const_nhds.add
        (continuous_abs.continuousAt.tendsto.comp ((continuous_fst.tendsto p₀).comp hpn))
    have ht2 : Tendsto (fun n ↦ ‖(pn n).2 - p₀.2‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_snd.tendsto p₀).comp hpn)
    simpa using ht1.mul ht2
  have h2 : Tendsto (fun n ↦ ‖sincWaveOp s (pn n).1 p₀.2 - sincWaveOp s p₀.1 p₀.2‖)
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (((continuous_sincWaveOp s p₀.2).tendsto p₀.1).comp ((continuous_fst.tendsto p₀).comp hpn))
  have hrhs : Tendsto rhs atTop (𝓝 0) := by
    simpa [rhs] using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ norm_nonneg _) hdecomp

end WavePropagators1D

end Papers.arxiv_2302_13772
