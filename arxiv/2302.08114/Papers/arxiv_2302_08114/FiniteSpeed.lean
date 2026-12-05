/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, Xiaoyan Li, "Energy decay for
   wave equations with a potential and a localized damping", arXiv:2302.08114,
   https://arxiv.org/abs/2302.08114, DOI: https://doi.org/10.1007/s00030-023-00906-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08114.DAlembert
public import Papers.arxiv_2302_08114.Examples

import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Exterior Tail Indicators and Finite Speed of Propagation

Defines exterior tail projection operators `indicatorL2CLM` on `L²(ℝ)` and proves finite speed of
propagation (`supp u(t, ·) ∪ supp u_t(t, ·) ⊆ B_{R + t}`) for free waves, linear damped waves,
and Duhamel solutions with superlinear-compatible tail bounds.

## Main declarations

* `measurableSet_abs_gt`, `indicatorL2CLM`, `norm_indicatorL2CLM_le`, `norm_indicatorL2CLM_sq_eq`,
  `indicatorL2CLM_eq_zero_iff`, `norm_indicatorL2CLM_mono`, `norm_indicatorL2CLM_mulL2CLM_le`,
  `norm_indicatorL2CLM_translateLp_le`.
* `isCompactlySupportedData_dAlembertWave`, `isCompactlySupportedData_freeWaveSemigroup`,
  `continuousOn_norm_indicatorL2CLM_abs_gt`, `duhamel_waveSemigroup_eq_duhamel_free`,
  `isCompactlySupportedData_duhamel_of_tail_bound`, `isCompactlySupportedData_waveSemigroup`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 605–606):

* Section 3 (`supp u(s, ·) ⊆ B_{R + s}`): `isCompactlySupportedData_freeWaveSemigroup`,
  `isCompactlySupportedData_duhamel_of_tail_bound`, `isCompactlySupportedData_waveSemigroup`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2302_08114

local instance instFactOneLeTwoFiniteSpeed : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 4. Tail-Indicator Operators and Finite Speed of Propagation -/

/-- Measurability of the exterior tail `{x : ℝ | r < |x|}`. -/
theorem measurableSet_abs_gt (r : ℝ) : MeasurableSet {x : ℝ | r < |x|} :=
  measurableSet_lt measurable_const continuous_abs.measurable

/-- Orthogonal projection `f ↦ 1_S f` on `L²(ℝ)` for a measurable set `S ⊆ ℝ`. -/
def indicatorL2CLM (S : Set ℝ) (hS : MeasurableSet S) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f)
      map_add' := fun f g ↦ by
        classical
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f))
            (((Lp.memLp g).indicator hS.nullMeasurableSet).toLp (S.indicator g)),
          ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp g).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add f g] with x hfg hsum hf hg hadd
        rw [hfg, hsum, Pi.add_apply, hf, hg]
        by_cases hx : x ∈ S
        · simp only [Set.indicator_of_mem hx, hadd, Pi.add_apply]
        · simp only [Set.indicator_of_notMem hx, add_zero]
      map_smul' := fun c f ↦ by
        classical
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f)),
          ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c f] with x hcf hsm hf hsm0
        rw [RingHom.id_apply, hcf, hsm, Pi.smul_apply, smul_eq_mul, hf, Set.indicator_apply,
          Set.indicator_apply]
        by_cases hx : x ∈ S <;> simp [hx, hsm0] }
    1
    fun f ↦ by
      classical
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      refine (eLpNorm_congr_ae
        ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp).trans_le ?_
      exact eLpNorm_mono_eNorm
        ((Lp.memLp f).indicator hS.nullMeasurableSet).aestronglyMeasurable
        fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]

theorem indicatorL2CLM_def (S : Set ℝ) (hS : MeasurableSet S) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    indicatorL2CLM S hS f =
      ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f) := by rfl

/-- Almost-everywhere representative of `indicatorL2CLM S hS f`. -/
theorem coeFn_indicatorL2CLM_ae (S : Set ℝ) (hS : MeasurableSet S)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (indicatorL2CLM S hS f : ℝ → ℝ) =ᵐ[volume] S.indicator f := by
  rw [indicatorL2CLM_def]
  exact ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp

/-- Operator contraction bound `‖indicatorL2CLM S hS f‖ ≤ ‖f‖`. -/
theorem norm_indicatorL2CLM_le (S : Set ℝ) (hS : MeasurableSet S)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖indicatorL2CLM S hS f‖ ≤ ‖f‖ :=
  (indicatorL2CLM S hS).le_opNorm f |>.trans
    (mul_le_of_le_one_left (norm_nonneg f) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- Exact `L²` norm-squared formula `‖indicatorL2CLM S hS f‖² = ∫_S (f x)² dx`. -/
theorem norm_indicatorL2CLM_sq_eq (S : Set ℝ) (hS : MeasurableSet S)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖indicatorL2CLM S hS f‖ ^ 2 = ∫ x in S, (f x) ^ 2 ∂volume := by
  classical
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorL2CLM_ae S hS f] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, Set.indicator_apply]
  by_cases hmem : x ∈ S <;> simp [hmem, sq]

/-- Vanishing of `indicatorL2CLM S hS f` characterizes almost-everywhere vanishing on `S`. -/
theorem indicatorL2CLM_eq_zero_iff (S : Set ℝ) (hS : MeasurableSet S)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    indicatorL2CLM S hS f = 0 ↔ ∀ᵐ x : ℝ, x ∈ S → f x = 0 := by
  classical
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ Lp.ext ?_⟩
  · filter_upwards [coeFn_indicatorL2CLM_ae S hS f, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)]
      with x hx hz hmem
    rw [h0, hz, Pi.zero_apply] at hx; simpa [hmem] using hx.symm
  · filter_upwards [coeFn_indicatorL2CLM_ae S hS f, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ), h0]
      with x hx hz hf0
    rw [hx, hz, Pi.zero_apply]
    by_cases hmem : x ∈ S <;> simp [hmem, hf0]

/-- Monotonicity of `‖indicatorL2CLM S hS f‖` under `S₁ ⊆ S₂`. -/
theorem norm_indicatorL2CLM_mono {S₁ S₂ : Set ℝ} (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂)
    (hsub : S₁ ⊆ S₂) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖indicatorL2CLM S₁ h₁ f‖ ≤ ‖indicatorL2CLM S₂ h₂ f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_indicatorL2CLM_sq_eq,
    norm_indicatorL2CLM_sq_eq]
  exact setIntegral_mono_set (Lp.memLp f).integrable_sq.integrableOn
    (Eventually.of_forall fun x ↦ sq_nonneg (f x)) hsub.eventuallySubset

private lemma indicatorL2CLM_abs_gt_congr {r₁ r₂ : ℝ} (h : r₁ = r₂)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    indicatorL2CLM {x : ℝ | r₁ < |x|} (measurableSet_abs_gt r₁) f =
      indicatorL2CLM {x : ℝ | r₂ < |x|} (measurableSet_abs_gt r₂) f := by
  subst h; rfl

/-- Bounded continuous multiplication preserves exterior tail norms up to `‖b‖_∞`. -/
theorem norm_indicatorL2CLM_mulL2CLM_le {b : ℝ → ℝ} (hb : IsBC b) {C : ℝ} (hC_nn : 0 ≤ C)
    (hC : ∀ x : ℝ, |b x| ≤ C) (S : Set ℝ) (hS : MeasurableSet S)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖indicatorL2CLM S hS (hb.mulL2CLM f)‖ ≤ C * ‖indicatorL2CLM S hS f‖ :=
  (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _))).mp <| by
    rw [norm_indicatorL2CLM_sq_eq, mul_pow, norm_indicatorL2CLM_sq_eq, ← integral_const_mul]
    refine setIntegral_mono_ae_restrict ((Lp.memLp (hb.mulL2CLM f)).integrable_sq.integrableOn)
      (((Lp.memLp f).integrable_sq.const_mul (C ^ 2)).integrableOn) ?_
    filter_upwards [ae_restrict_of_ae (hb.coeFn_mulL2CLM_ae f)] with x hx
    rw [hx, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC_nn).mpr (hC x)) (sq_nonneg _)

/-- Exterior tail norm under translation by `y` with `|y| ≤ δ`:
`‖1_{|x| > r + δ} (τ_y f)‖ ≤ ‖1_{|x| > r} f‖`. -/
theorem norm_indicatorL2CLM_translateLp_le (r : ℝ) {δ y : ℝ} (hy : |y| ≤ δ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖indicatorL2CLM {x : ℝ | r + δ < |x|} (measurableSet_abs_gt (r + δ))
        ((volume : Measure ℝ).translateLp 2 y f)‖ ≤
      ‖indicatorL2CLM {x : ℝ | r < |x|} (measurableSet_abs_gt r) f‖ := by
  classical
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_indicatorL2CLM_sq_eq,
    norm_indicatorL2CLM_sq_eq, ← integral_indicator (measurableSet_abs_gt (r + δ)),
    ← integral_indicator (measurableSet_abs_gt r)]
  have hcon : ∀ᵐ x : ℝ, {x : ℝ | r + δ < |x|}.indicator
      (fun z ↦ ((volume : Measure ℝ).translateLp 2 y f z) ^ 2) x =
      {x : ℝ | r + δ < |x|}.indicator (fun z ↦ (f (z + y)) ^ 2) x := by
    filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) y f] with x hx
    by_cases hmem_x : x ∈ {z : ℝ | r + δ < |z|} <;> simp [hmem_x, hx]
  have h1 := integral_congr_ae hcon
  have hL : Integrable ({x : ℝ | r + δ < |x|}.indicator (fun z ↦ (f (z + y)) ^ 2)) volume :=
    ((Lp.memLp ((volume : Measure ℝ).translateLp 2 y f)).integrable_sq.indicator
      (measurableSet_abs_gt (r + δ))).congr hcon
  have h2 : ∫ x, {x : ℝ | r + δ < |x|}.indicator (fun z ↦ (f (z + y)) ^ 2) x ∂volume ≤
      ∫ x, {z : ℝ | r < |z|}.indicator (fun w ↦ (f w) ^ 2) (x + y) ∂volume := by
    refine integral_mono hL
      (((Lp.memLp f).integrable_sq.indicator (measurableSet_abs_gt r)).comp_add_right y)
      fun x ↦ ?_
    by_cases hx : r + δ < |x|
    · have hyx : r < |x + y| := by
        have := abs_sub_abs_le_abs_sub x (-y)
        rw [sub_neg_eq_add, abs_neg] at this; linarith
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hyx]
    · rw [Set.indicator_of_notMem hx]
      exact Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _
  rw [h1]
  exact h2.trans_eq (integral_add_right_eq_self
    (fun w ↦ {z : ℝ | r < |z|}.indicator (fun u ↦ (f u) ^ 2) w) y)

/-- Exterior tail bound for `waveVel (dAlembertWave τ (wavePair 0 g))`. -/
theorem norm_indicatorL2CLM_dAlembertWave_zero_vel_le (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖indicatorL2CLM {x : ℝ | r + τ < |x|} (measurableSet_abs_gt (r + τ))
        (waveVel (dAlembertWave τ (wavePair 0 g)))‖ ≤
      ‖indicatorL2CLM {x : ℝ | r < |x|} (measurableSet_abs_gt r) g‖ := by
  simp only [waveVel_dAlembertWave, dAlembertVel_apply, wavePos_wavePair, waveVel_wavePair,
    map_zero, sub_self, smul_zero, zero_add, map_smul, map_add,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  have h1 := norm_indicatorL2CLM_translateLp_le r (by rw [abs_of_nonneg hτ]) g
  have h2 := norm_indicatorL2CLM_translateLp_le r (by rw [abs_neg, abs_of_nonneg hτ]) g
  linarith [norm_add_le
    (indicatorL2CLM {x : ℝ | r + τ < |x|} (measurableSet_abs_gt (r + τ))
      ((volume : Measure ℝ).translateLp 2 τ g))
    (indicatorL2CLM {x : ℝ | r + τ < |x|} (measurableSet_abs_gt (r + τ))
      ((volume : Measure ℝ).translateLp 2 (-τ) g))]

/-- Exterior tail bound for `TauCeti.h1ValueL (wavePos (dAlembertWave τ (wavePair 0 g)))`. -/
theorem norm_indicatorL2CLM_dAlembertWave_zero_pos_le (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖indicatorL2CLM {x : ℝ | r + τ < |x|} (measurableSet_abs_gt (r + τ))
        (TauCeti.h1ValueL (wavePos (dAlembertWave τ (wavePair 0 g))))‖ ≤
      τ * ‖indicatorL2CLM {x : ℝ | r < |x|} (measurableSet_abs_gt r) g‖ := by
  rw [wavePos_dAlembertWave, dAlembertPos_apply, wavePos_wavePair, waveVel_wavePair,
    map_zero, map_zero, add_zero, smul_zero, zero_add, h1ValueL_dAlembertIntegralH1,
    dAlembertIntegralL2_apply, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  let L := indicatorL2CLM {x : ℝ | r + τ < |x|} (measurableSet_abs_gt (r + τ))
  have hint : IntervalIntegrable (fun y : ℝ ↦ (volume : Measure ℝ).translateLp 2 y g)
      volume (-τ) τ :=
    (Measure.continuous_translateLp ENNReal.ofNat_ne_top g).intervalIntegrable _ _
  have hcomm : L (∫ y in (-τ)..τ, (volume : Measure ℝ).translateLp 2 y g) =
      ∫ y in (-τ)..τ, L ((volume : Measure ℝ).translateLp 2 y g) :=
    (L.intervalIntegral_comp_comm hint).symm
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -τ) (b := τ)
    (f := fun y : ℝ ↦ L ((volume : Measure ℝ).translateLp 2 y g))
    (C := ‖indicatorL2CLM {x : ℝ | r < |x|} (measurableSet_abs_gt r) g‖) fun y hy ↦ by
      rw [uIoc_of_le (by linarith)] at hy
      exact norm_indicatorL2CLM_translateLp_le r (abs_le.mpr ⟨hy.1.le, hy.2⟩) g
  rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)] at hle
  calc 2⁻¹ * ‖L (∫ y in (-τ)..τ, (volume : Measure ℝ).translateLp 2 y g)‖
      = 2⁻¹ * ‖∫ y in (-τ)..τ, L ((volume : Measure ℝ).translateLp 2 y g)‖ := by rw [hcomm]
    _ ≤ 2⁻¹ * (‖indicatorL2CLM {x : ℝ | r < |x|} (measurableSet_abs_gt r) g‖ * (2 * τ)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = τ * ‖indicatorL2CLM {x : ℝ | r < |x|} (measurableSet_abs_gt r) g‖ := by ring

/-- Finite speed of propagation for `dAlembertWave`: if `U₀` is supported in `[-R, R]`, then
`dAlembertWave t U₀` is supported in `[-(R + t), R + t]` for every `t ≥ 0`. -/
theorem isCompactlySupportedData_dAlembertWave {R : ℝ} {U₀ : WavePhase}
    (hU₀ : IsCompactlySupportedData R (wavePos U₀) (waveVel U₀)) {t : ℝ} (ht : 0 ≤ t) :
    IsCompactlySupportedData (R + t)
      (wavePos (dAlembertWave t U₀)) (waveVel (dAlembertWave t U₀)) := by
  have htr : ∀ (f : Lp ℝ 2 (volume : Measure ℝ)),
      indicatorL2CLM {x : ℝ | R < |x|} (measurableSet_abs_gt R) f = 0 → ∀ y : ℝ, |y| ≤ t →
      indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t))
        ((volume : Measure ℝ).translateLp 2 y f) = 0 := fun f hf y hy ↦ norm_le_zero_iff.mp <| by
    simpa [hf] using norm_indicatorL2CLM_translateLp_le R hy f
  have htr_pos := htr _ ((indicatorL2CLM_eq_zero_iff _ _ _).mpr hU₀.h1ValueL_ae)
  have htr_grad := htr _ ((indicatorL2CLM_eq_zero_iff _ _ _).mpr
    (ae_eq_zero_of_abs_gt_of_h1ValueL (wavePos U₀) hU₀.h1ValueL_ae))
  have htr_vel := htr _ ((indicatorL2CLM_eq_zero_iff _ _ _).mpr hU₀.u1_ae)
  rw [isCompactlySupportedData_iff]
  refine ⟨(indicatorL2CLM_eq_zero_iff {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) _).mp ?_,
    (indicatorL2CLM_eq_zero_iff {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) _).mp ?_⟩
  · simp only [wavePos_dAlembertWave, dAlembertPos_apply, map_add, map_smul,
      h1ValueL_h1Translate, h1ValueL_dAlembertIntegralH1, htr_pos t (by rw [abs_of_nonneg ht]),
      htr_pos (-t) (by rw [abs_neg, abs_of_nonneg ht]), add_zero, smul_zero, zero_add]
    have h0 := norm_indicatorL2CLM_dAlembertWave_zero_pos_le R ht (waveVel U₀)
    rw [wavePos_dAlembertWave, dAlembertPos_apply, wavePos_wavePair, waveVel_wavePair,
      map_zero, map_zero, add_zero, smul_zero, zero_add, h1ValueL_dAlembertIntegralH1,
      (indicatorL2CLM_eq_zero_iff {x : ℝ | R < |x|} (measurableSet_abs_gt R) _).mpr hU₀.u1_ae,
      norm_zero, mul_zero, norm_le_zero_iff] at h0
    exact h0
  · rw [waveVel_dAlembertWave, dAlembertVel_apply, map_add, map_smul, map_sub, map_smul, map_add,
      htr_grad t (by rw [abs_of_nonneg ht]), htr_grad (-t) (by rw [abs_neg, abs_of_nonneg ht]),
      htr_vel t (by rw [abs_of_nonneg ht]), htr_vel (-t) (by rw [abs_neg, abs_of_nonneg ht])]
    simp

/-- Finite speed of propagation for the free wave semigroup `freeWaveSemigroup`. -/
theorem isCompactlySupportedData_freeWaveSemigroup {R : ℝ} {U₀ : WavePhase}
    (hU₀ : IsCompactlySupportedData R (wavePos U₀) (waveVel U₀)) {t : ℝ} (ht : 0 ≤ t) :
    IsCompactlySupportedData (R + t)
      (wavePos (freeWaveSemigroup.realOperator t U₀))
      (waveVel (freeWaveSemigroup.realOperator t U₀)) :=
  (freeWaveSemigroup_realOperator_eq_dAlembert U₀ ht).symm ▸
    isCompactlySupportedData_dAlembertWave hU₀ ht

/-- Continuity of the shrinking-tail norm `t ↦ ‖1_{|x| > R + t} (g t)‖` on `[0, T]` when `g` is
continuous on `[0, T]`. -/
theorem continuousOn_norm_indicatorL2CLM_abs_gt {R T : ℝ} {g : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦
      ‖indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) (g t)‖)
      (Set.Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp hg t₀ ht₀ (ε / 2) (by positivity)
  have hfixed : Tendsto (fun t : ℝ ↦
      ‖indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) (g t₀) -
        indicatorL2CLM {x : ℝ | R + t₀ < |x|} (measurableSet_abs_gt (R + t₀)) (g t₀)‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    have heq : (fun t : ℝ ↦
        ‖indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) (g t₀) -
          indicatorL2CLM {x : ℝ | R + t₀ < |x|} (measurableSet_abs_gt (R + t₀)) (g t₀)‖ ^ 2) =
        fun t : ℝ ↦ ∫ x, ({z : ℝ | R + t < |z|}.indicator (g t₀) x -
          {z : ℝ | R + t₀ < |z|}.indicator (g t₀) x) ^ 2 ∂volume := by
      ext t
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
          (indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) (g t₀))
          (indicatorL2CLM {x : ℝ | R + t₀ < |x|} (measurableSet_abs_gt (R + t₀)) (g t₀)),
        coeFn_indicatorL2CLM_ae {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) (g t₀),
        coeFn_indicatorL2CLM_ae {x : ℝ | R + t₀ < |x|} (measurableSet_abs_gt (R + t₀)) (g t₀)]
        with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, RCLike.inner_apply, conj_trivial, sq]
    have h0_eq : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂volume := (integral_zero ℝ ℝ).symm
    rw [heq, h0_eq]
    have h_am : ∀ t : ℝ, AEStronglyMeasurable (fun x : ℝ ↦
        ({z : ℝ | R + t < |z|}.indicator (g t₀) x -
          {z : ℝ | R + t₀ < |z|}.indicator (g t₀) x) ^ 2) volume := fun t ↦
      (((Lp.aestronglyMeasurable (g t₀)).indicator (measurableSet_abs_gt (R + t))).sub
        ((Lp.aestronglyMeasurable (g t₀)).indicator (measurableSet_abs_gt (R + t₀)))).pow 2
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ 4 * (g t₀ x) ^ 2)
      (Eventually.of_forall h_am)
      (Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ by
        have h1 : |{z : ℝ | R + t < |z|}.indicator (g t₀) x| ≤ |g t₀ x| := by
          by_cases hx : R + t < |x| <;> simp [hx]
        have h2 : |{z : ℝ | R + t₀ < |z|}.indicator (g t₀) x| ≤ |g t₀ x| := by
          by_cases hx : R + t₀ < |x| <;> simp [hx]
        have hsub : |{z : ℝ | R + t < |z|}.indicator (g t₀) x -
            {z : ℝ | R + t₀ < |z|}.indicator (g t₀) x| ≤ 2 * |g t₀ x| :=
          (abs_sub _ _).trans (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsq' := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hsub
        simpa only [sq_abs] using hsq'.trans_eq (by rw [mul_pow, sq_abs]; ring))
      ((Lp.memLp (g t₀)).integrable_sq.const_mul 4) ?_
    have hfin : Set.Finite ({R + t₀, -(R + t₀)} : Set ℝ) := Set.toFinite _
    have hnull : volume {x : ℝ | |x| = R + t₀} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (hfin.measure_zero volume)
      exact abs_eq ((abs_nonneg x).trans_eq hx) |>.mp hx
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    rw [Set.mem_ofPred_eq]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : ∀ᶠ t in 𝓝 t₀, R + t > |x| :=
        ((continuous_const.add continuous_id).tendsto t₀).eventually
          (eventually_gt_nhds (by dsimp; linarith))
      exact hx (tendsto_const_nhds.congr' (Filter.Eventually.mono hev fun t ht ↦ by
        dsimp only
        rw [Set.indicator_of_notMem (show x ∉ {z : ℝ | R + t < |z|} from not_lt.mpr ht.le),
          Set.indicator_of_notMem (show x ∉ {z : ℝ | R + t₀ < |z|} from not_lt.mpr hlt.le),
          sub_self, sq, zero_mul]))
    · have hev : ∀ᶠ t in 𝓝 t₀, R + t < |x| :=
        ((continuous_const.add continuous_id).tendsto t₀).eventually
          (eventually_lt_nhds (by dsimp; linarith))
      exact hx (tendsto_const_nhds.congr' (Filter.Eventually.mono hev fun t ht ↦ by
        dsimp only
        rw [Set.indicator_of_mem (show x ∈ {z : ℝ | R + t < |z|} from ht),
          Set.indicator_of_mem (show x ∈ {z : ℝ | R + t₀ < |z|} from hgt),
          sub_self, sq, zero_mul]))
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hfixed
  rw [Real.sqrt_zero] at hsqrt
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hsqrt
    (ε / 2) (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht hdist ↦ ?_⟩
  have hd1 := hδ₁ t ht (hdist.trans_le (min_le_left _ _))
  have hd2 := hδ₂ (hdist.trans_le (min_le_right _ _))
  rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at hd2
  have h1 : |‖indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) (g t)‖ -
      ‖indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) (g t₀)‖| ≤
      ‖g t - g t₀‖ :=
    (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact norm_indicatorL2CLM_le _ _ _)
  have h2 := abs_norm_sub_norm_le
    (indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) (g t₀))
    (indicatorL2CLM {x : ℝ | R + t₀ < |x|} (measurableSet_abs_gt (R + t₀)) (g t₀))
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hd1
  have h3 := abs_sub_le
    ‖indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) (g t)‖
    ‖indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) (g t₀)‖
    ‖indicatorL2CLM {x : ℝ | R + t₀ < |x|} (measurableSet_abs_gt (R + t₀)) (g t₀)‖
  exact (h3.trans_lt (add_lt_add (h1.trans_lt hd1) (h2.trans_lt hd2))).trans_eq (add_halves ε)

/-- Convert a finite-horizon Duhamel solution for `waveSemigroup a V ha hV` with forcing `(0, N s)`
into a Duhamel solution for `freeWaveSemigroup` with forcing
`waveDampingPerturbation a V ha hV (U s) + wavePair 0 (N s)`. -/
theorem duhamel_waveSemigroup_eq_duhamel_free (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    {T : ℝ} (hT : 0 ≤ T) {N : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hN : ContinuousOn N (Set.Icc 0 T)) {U₀ : WavePhase} {U : ℝ → WavePhase}
    (hU : ∀ t ∈ Set.Icc 0 T,
      U t = (waveSemigroup a V ha hV).duhamel (fun s ↦ wavePair 0 (N s)) U₀ t) :
    ∀ t ∈ Set.Icc 0 T,
      U t = freeWaveSemigroup.duhamel
        (fun s ↦ waveDampingPerturbation a V ha hV (U s) + wavePair 0 (N s)) U₀ t := by
  let p : ℝ → ℝ := fun s ↦ max 0 (min s T)
  have hp_cont : Continuous p := continuous_const.max (continuous_id.min continuous_const)
  let N_ext : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun s ↦ N (p s)
  have hN_ext_cont : ContinuousOn N_ext (Set.Ici 0) :=
    hN.comp hp_cont.continuousOn fun s _ ↦ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  let f_ext : ℝ → WavePhase := fun s ↦ wavePair 0 (N_ext s)
  have hf_ext_cont : ContinuousOn f_ext (Set.Ici 0) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
      (Lp ℝ 2 (volume : Measure ℝ))).symm.continuous.comp_continuousOn
      (continuousOn_const.prodMk hN_ext_cont : ContinuousOn
        (fun s ↦ ((0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2), N_ext s)) (Set.Ici 0))).congr
      fun _ _ ↦ by dsimp only [f_ext]; rw [wavePair_def]; rfl
  let U_ext : ℝ → WavePhase := (waveSemigroup a V ha hV).duhamel f_ext U₀
  have hU_eq : ∀ t ∈ Set.Icc 0 T, U t = U_ext t := fun t ht ↦ by
    dsimp only [U_ext]
    rw [hU t ht, (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral _ U₀ ht.1,
      (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral f_ext U₀ ht.1]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [f_ext, N_ext, show p s = s by simp [p, min_eq_left (hs.2.trans ht.2),
      max_eq_right hs.1]]
  have hmild_S : TauCeti.Semigroups.IsInhomogeneousMildSolution
      (waveGenerator a V ha hV) f_ext U₀ U_ext := by
    rw [← waveSemigroup_generator a V ha hV]
    exact (waveSemigroup a V ha hV).isInhomogeneousMildSolution_duhamel hf_ext_cont U₀
  have hgen := waveGenerator_eq_vadd_freeWaveGenerator a V ha hV
  have hpert_cont : ContinuousOn
      (fun s ↦ waveDampingPerturbation a V ha hV (U_ext s) + f_ext s) (Set.Ici 0) :=
    ((waveDampingPerturbation a V ha hV).continuous.comp_continuousOn hmild_S.continuousOn).add
      hf_ext_cont
  have hmild_free : TauCeti.Semigroups.IsInhomogeneousMildSolution freeWaveGenerator
      (fun s ↦ waveDampingPerturbation a V ha hV (U_ext s) + f_ext s) U₀ U_ext := by
    rw [TauCeti.Semigroups.isInhomogeneousMildSolution_iff]
    refine ⟨hmild_S.completeSpace, hpert_cont, hmild_S.continuousOn, hmild_S.apply_zero,
      fun r hr ↦ ?_⟩
    have hdomS := hmild_S.integral_mem_domain hr
    have hdomF : (∫ s in Set.Ioc 0 r, U_ext s) ∈ freeWaveGenerator.domain := by
      rw [hgen, LinearPMap.vadd_domain] at hdomS; exact hdomS
    refine ⟨hdomF, ?_⟩
    have hmapS := hmild_S.map_integral_eq hr
    rw [LinearPMap.congr_fun hgen hdomS (by rw [LinearPMap.vadd_domain]; exact hdomF),
      LinearPMap.vadd_apply] at hmapS
    have hInt : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E},
        ContinuousOn g (Set.Ici 0) → IntegrableOn g (Set.Ioc 0 r) volume := fun hg ↦
      (hg.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    change (waveDampingPerturbation a V ha hV) (∫ s in Set.Ioc 0 r, U_ext s) +
        freeWaveGenerator ⟨∫ s in Set.Ioc 0 r, U_ext s, hdomF⟩ =
      U_ext r - U₀ - ∫ s in Set.Ioc 0 r, f_ext s at hmapS
    rw [← (waveDampingPerturbation a V ha hV).integral_comp_comm (hInt hmild_S.continuousOn)]
      at hmapS
    have hadd_int : ∫ s in Set.Ioc 0 r, (waveDampingPerturbation a V ha hV (U_ext s) + f_ext s) =
        (∫ s in Set.Ioc 0 r, waveDampingPerturbation a V ha hV (U_ext s)) +
          ∫ s in Set.Ioc 0 r, f_ext s :=
      integral_add (hInt ((waveDampingPerturbation a V ha hV).continuous.comp_continuousOn
        hmild_S.continuousOn)) (hInt hf_ext_cont)
    rw [hadd_int, eq_sub_of_add_eq' hmapS]
    abel
  rw [← freeWaveSemigroup_generator] at hmild_free
  intro t ht
  rw [hU_eq t ht, hmild_free.eq_duhamel ht.1,
    freeWaveSemigroup.duhamel_eq_add_intervalIntegral _ U₀ ht.1,
    freeWaveSemigroup.duhamel_eq_add_intervalIntegral _ U₀ ht.1]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hst : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  simp only [f_ext, N_ext, show p s = s by simp [p, min_eq_left hst.2, max_eq_right hst.1],
    hU_eq s hst]

private lemma norm_tail_free_step_pos (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (R t s : ℝ) (hts : 0 ≤ t - s) (U_s : WavePhase) (N_s : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t))
        (TauCeti.h1ValueL (wavePos (freeWaveSemigroup.realOperator (t - s)
          (waveDampingPerturbation a V ha hV U_s + wavePair 0 N_s))))‖ ≤
      (t - s) * ‖indicatorL2CLM {x : ℝ | R + s < |x|} (measurableSet_abs_gt (R + s))
        (-hV.mulL2CLM (TauCeti.h1ValueL (wavePos U_s)) - ha.mulL2CLM (waveVel U_s) + N_s)‖ := by
  rw [freeWaveSemigroup_realOperator_eq_dAlembert _ hts, waveDampingPerturbation_apply,
    wavePair_add, zero_add, indicatorL2CLM_abs_gt_congr (by ring : R + t = (R + s) + (t - s))]
  exact norm_indicatorL2CLM_dAlembertWave_zero_pos_le (R + s) hts _

private lemma norm_tail_free_step_vel (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    (R t s : ℝ) (hts : 0 ≤ t - s) (U_s : WavePhase) (N_s : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t))
        (waveVel (freeWaveSemigroup.realOperator (t - s)
          (waveDampingPerturbation a V ha hV U_s + wavePair 0 N_s)))‖ ≤
      ‖indicatorL2CLM {x : ℝ | R + s < |x|} (measurableSet_abs_gt (R + s))
        (-hV.mulL2CLM (TauCeti.h1ValueL (wavePos U_s)) - ha.mulL2CLM (waveVel U_s) + N_s)‖ := by
  rw [freeWaveSemigroup_realOperator_eq_dAlembert _ hts, waveDampingPerturbation_apply,
    wavePair_add, zero_add, indicatorL2CLM_abs_gt_congr (by ring : R + t = (R + s) + (t - s))]
  exact norm_indicatorL2CLM_dAlembertWave_zero_vel_le (R + s) hts _

/-- Finite speed of propagation for Duhamel solutions of `waveSemigroup a V ha hV` with forcing
`(0, N s)` satisfying `‖1_{|x| > R + s} N(s)‖ ≤ C_N ‖1_{|x| > R + s} u(s)‖`. -/
theorem isCompactlySupportedData_duhamel_of_tail_bound (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    {R T : ℝ} (hT : 0 ≤ T) {N : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hN : ContinuousOn N (Set.Icc 0 T)) {U₀ : WavePhase} {U : ℝ → WavePhase}
    (hU₀ : IsCompactlySupportedData R (wavePos U₀) (waveVel U₀))
    (hU_cont : ContinuousOn U (Set.Icc 0 T))
    (hU : ∀ t ∈ Set.Icc 0 T,
      U t = (waveSemigroup a V ha hV).duhamel (fun s ↦ wavePair 0 (N s)) U₀ t)
    (hbound : ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ s ∈ Set.Icc 0 T,
      ‖indicatorL2CLM {x : ℝ | R + s < |x|} (measurableSet_abs_gt (R + s)) (N s)‖ ≤
        C_N * ‖indicatorL2CLM {x : ℝ | R + s < |x|} (measurableSet_abs_gt (R + s))
          (TauCeti.h1ValueL (wavePos (U s)))‖) :
    ∀ t ∈ Set.Icc 0 T, IsCompactlySupportedData (R + t) (wavePos (U t)) (waveVel (U t)) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    simpa [hU 0 ⟨le_rfl, le_rfl⟩, (waveSemigroup a V ha hV).duhamel_zero_right] using hU₀
  obtain ⟨C_N, hCN_nn, hCN⟩ := hbound
  obtain ⟨M_a, hMa⟩ := ha.exists_abs_le
  have hMa_nn : 0 ≤ M_a := (abs_nonneg _).trans (hMa 0)
  obtain ⟨M_V, hMV⟩ := hV.exists_abs_le
  have hMV_nn : 0 ≤ M_V := (abs_nonneg _).trans (hMV 0)
  have hduhamel := duhamel_waveSemigroup_eq_duhamel_free a V ha hV hT hN hU
  let tailPos : ℝ → ℝ := fun t ↦
    ‖indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t))
      (TauCeti.h1ValueL (wavePos (U t)))‖
  let tailVel : ℝ → ℝ := fun t ↦
    ‖indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) (waveVel (U t))‖
  let tail : ℝ → ℝ := fun t ↦ tailPos t + tailVel t
  have htailPos_cont : ContinuousOn tailPos (Set.Icc 0 T) :=
    continuousOn_norm_indicatorL2CLM_abs_gt
      ((TauCeti.h1ValueL.comp wavePos).continuous.comp_continuousOn hU_cont)
  have htailVel_cont : ContinuousOn tailVel (Set.Icc 0 T) :=
    continuousOn_norm_indicatorL2CLM_abs_gt (waveVel.continuous.comp_continuousOn hU_cont)
  have htail_cont : ContinuousOn tail (Set.Icc 0 T) := htailPos_cont.add htailVel_cont
  have htail_nn : ∀ t : ℝ, 0 ≤ tail t := fun t ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  let K : ℝ := (T + 1) * (M_V + M_a + C_N) + 1
  have hK_pos : 0 < K := by positivity
  have htail_bound : ∀ t ∈ Set.Icc 0 T, tail t ≤ K * ∫ s in (0 : ℝ)..t, tail s := by
    intro t ht
    let F : ℝ → WavePhase := fun s ↦ waveDampingPerturbation a V ha hV (U s) + wavePair 0 (N s)
    have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
      ((waveDampingPerturbation a V ha hV).continuous.comp_continuousOn hU_cont).add
        (((WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
          (Lp ℝ 2 (volume : Measure ℝ))).symm.continuous.comp_continuousOn
          (continuousOn_const.prodMk hN : ContinuousOn
            (fun s ↦ ((0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2), N s)) (Set.Icc 0 T))).congr
          fun _ _ ↦ by rw [wavePair_def]; rfl)
    have hfree_sup := isCompactlySupportedData_freeWaveSemigroup hU₀ ht.1
    have hF_conv : ContinuousOn (fun s ↦ freeWaveSemigroup.realOperator (t - s) (F s))
        (Set.Icc 0 t) :=
      freeWaveSemigroup.continuousOn_realOperator_apply
        (continuousOn_const.sub continuousOn_id) (hF_cont.mono (Icc_subset_Icc_right ht.2))
    have hF_int : IntervalIntegrable
        (fun s ↦ freeWaveSemigroup.realOperator (t - s) (F s)) volume 0 t :=
      hF_conv.intervalIntegrable_of_Icc ht.1
    have ht_eq' : U t = freeWaveSemigroup.realOperator t U₀ +
        ∫ s in (0 : ℝ)..t, freeWaveSemigroup.realOperator (t - s) (F s) := by
      have h1 := hduhamel t ht
      rw [freeWaveSemigroup.duhamel_eq_add_intervalIntegral _ U₀ ht.1] at h1
      exact h1
    let g : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun s ↦
      -hV.mulL2CLM (TauCeti.h1ValueL (wavePos (U s))) - ha.mulL2CLM (waveVel (U s)) + N s
    have hg_tail : ∀ s ∈ Set.Icc 0 T,
        ‖indicatorL2CLM {x : ℝ | R + s < |x|} (measurableSet_abs_gt (R + s)) (g s)‖ ≤
          (M_V + M_a + C_N) * tail s := fun s hs ↦ by
      set L_s := indicatorL2CLM {x : ℝ | R + s < |x|} (measurableSet_abs_gt (R + s))
      have h1 : ‖L_s (-hV.mulL2CLM (TauCeti.h1ValueL (wavePos (U s))))‖ ≤ M_V * tailPos s := by
        rw [map_neg, norm_neg]; exact norm_indicatorL2CLM_mulL2CLM_le hV hMV_nn hMV _ _ _
      have h2 : ‖L_s (ha.mulL2CLM (waveVel (U s)))‖ ≤ M_a * tailVel s :=
        norm_indicatorL2CLM_mulL2CLM_le ha hMa_nn hMa _ _ _
      have htri : ‖L_s (g s)‖ ≤
          ‖L_s (-hV.mulL2CLM (TauCeti.h1ValueL (wavePos (U s))))‖ +
            ‖L_s (ha.mulL2CLM (waveVel (U s)))‖ + ‖L_s (N s)‖ := by
        have hsp : L_s (g s) = L_s (-hV.mulL2CLM (TauCeti.h1ValueL (wavePos (U s)))) -
            L_s (ha.mulL2CLM (waveVel (U s))) + L_s (N s) := by simp only [g, map_add, map_sub]
        rw [hsp]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      have hle1 : M_V + C_N ≤ M_V + M_a + C_N := by linarith
      have hle2 : M_a ≤ M_V + M_a + C_N := by linarith
      have halg : M_V * tailPos s + M_a * tailVel s + C_N * tailPos s ≤
          (M_V + M_a + C_N) * (tailPos s + tailVel s) :=
        (show M_V * tailPos s + M_a * tailVel s + C_N * tailPos s =
            (M_V + C_N) * tailPos s + M_a * tailVel s by ring).trans_le
          ((add_le_add (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hle2 (norm_nonneg _))).trans_eq (by ring))
      exact htri.trans ((add_le_add (add_le_add h1 h2) (hCN s hs)).trans halg)
    let L_pos : WavePhase →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
      (indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t))).comp
        (TauCeti.h1ValueL.comp wavePos)
    let L_vel : WavePhase →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
      (indicatorL2CLM {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t))).comp waveVel
    have hcomp_bound : ∀ (L : WavePhase →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (c : ℝ),
        L (freeWaveSemigroup.realOperator t U₀) = 0 →
        (∀ s ∈ Set.Icc 0 t,
          ‖L (freeWaveSemigroup.realOperator (t - s) (F s))‖ ≤
            c * (M_V + M_a + C_N) * tail s) →
        ‖L (U t)‖ ≤ c * (M_V + M_a + C_N) * ∫ s in (0 : ℝ)..t, tail s := fun L c hL0 hL_b ↦ by
      have h1 : L (U t) = ∫ s in (0 : ℝ)..t, L (freeWaveSemigroup.realOperator (t - s) (F s)) := by
        rw [ht_eq', map_add, hL0, zero_add]; exact (L.intervalIntegral_comp_comm hF_int).symm
      calc ‖L (U t)‖
          ≤ ∫ s in (0 : ℝ)..t, ‖L (freeWaveSemigroup.realOperator (t - s) (F s))‖ := by
            rw [h1]; exact intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, c * (M_V + M_a + C_N) * tail s :=
            intervalIntegral.integral_mono_on ht.1
              ((L.continuous.comp_continuousOn hF_conv).norm.intervalIntegrable_of_Icc ht.1)
              (((htail_cont.mono (Icc_subset_Icc_right ht.2)).const_mul _).intervalIntegrable_of_Icc
                ht.1) hL_b
        _ = c * (M_V + M_a + C_N) * ∫ s in (0 : ℝ)..t, tail s :=
            intervalIntegral.integral_const_mul _ _
    have hpos_le : tailPos t ≤ T * (M_V + M_a + C_N) * ∫ s in (0 : ℝ)..t, tail s :=
      hcomp_bound L_pos T
        ((indicatorL2CLM_eq_zero_iff {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) _).mpr
          hfree_sup.h1ValueL_ae)
        fun s hs ↦ (norm_tail_free_step_pos a V ha hV R t s (sub_nonneg.mpr hs.2) (U s) (N s)).trans
          ((mul_le_mul (by linarith [hs.1, ht.2]) (hg_tail s ⟨hs.1, hs.2.trans ht.2⟩)
            (norm_nonneg _) hT).trans_eq (by ring))
    have hvel_le : tailVel t ≤ 1 * (M_V + M_a + C_N) * ∫ s in (0 : ℝ)..t, tail s :=
      hcomp_bound L_vel 1
        ((indicatorL2CLM_eq_zero_iff {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) _).mpr
          hfree_sup.u1_ae)
        fun s hs ↦ by
          rw [one_mul]
          exact (norm_tail_free_step_vel a V ha hV R t s (sub_nonneg.mpr hs.2) (U s) (N s)).trans
            (hg_tail s ⟨hs.1, hs.2.trans ht.2⟩)
    calc tail t = tailPos t + tailVel t := rfl
      _ ≤ (T + 1) * (M_V + M_a + C_N) * ∫ s in (0 : ℝ)..t, tail s := by linarith
      _ ≤ K * ∫ s in (0 : ℝ)..t, tail s := mul_le_mul_of_nonneg_right
          (by dsimp only [K]; linarith) (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ htail_nn s)
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, tail s
  let H : ℝ → ℝ := fun t ↦ Real.exp (-K * t) * G t
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    (uIcc_of_le hT).subst (intervalIntegral.continuousOn_primitive_interval' (a := 0)
      (htail_cont.intervalIntegrable_of_Icc hT) (by simp [hT]))
  have hH_anti : AntitoneOn H (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x ↦ -K * Real.exp (-K * x) * G x + Real.exp (-K * x) * tail x)
      (convex_Icc 0 T)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hG_cont)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      have hG_deriv : HasDerivAt G (tail x) x := intervalIntegral.integral_hasDerivAt_right
        ((htail_cont.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
        ((htail_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (htail_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
      have hexp_deriv : HasDerivAt (fun t ↦ Real.exp (-K * t)) (-K * Real.exp (-K * x)) x :=
        (((hasDerivAt_id' x).const_mul (-K)).exp).congr_deriv (by ring)
      exact ((hexp_deriv.mul hG_deriv).hasDerivWithinAt
        (s := interior (Set.Icc 0 T))).congr_deriv (by ring)
    · rw [interior_Icc] at hx
      nlinarith [htail_bound x ⟨hx.1.le, hx.2.le⟩, (Real.exp_pos (-K * x)).le]
  intro t ht
  have hGt_le : G t ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hHt_le : H t ≤ H 0 := hH_anti ⟨le_rfl, hT⟩ ht ht.1
    have hH0 : H 0 = 0 := by simp [H, G]
    have hpos : 0 < H t := mul_pos (Real.exp_pos _) hgt
    linarith
  have htail_t_le : tail t ≤ 0 :=
    (htail_bound t ht).trans (mul_nonpos_of_nonneg_of_nonpos hK_pos.le hGt_le)
  have hpos0 : tailPos t = 0 := le_antisymm (by linarith [norm_nonneg (indicatorL2CLM
    {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t)) (waveVel (U t)))]) (norm_nonneg _)
  have hvel0 : tailVel t = 0 := le_antisymm (by linarith [norm_nonneg (indicatorL2CLM
    {x : ℝ | R + t < |x|} (measurableSet_abs_gt (R + t))
    (TauCeti.h1ValueL (wavePos (U t))))]) (norm_nonneg _)
  rw [isCompactlySupportedData_iff]
  exact ⟨(indicatorL2CLM_eq_zero_iff _ _ _).mp (norm_eq_zero.mp hpos0),
    (indicatorL2CLM_eq_zero_iff _ _ _).mp (norm_eq_zero.mp hvel0)⟩

/-- Finite speed of propagation for the linear damped wave semigroup `waveSemigroup a V ha hV`. -/
theorem isCompactlySupportedData_waveSemigroup (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    {R : ℝ} {U₀ : WavePhase} (hU₀ : IsCompactlySupportedData R (wavePos U₀) (waveVel U₀))
    {t : ℝ} (ht : 0 ≤ t) :
    IsCompactlySupportedData (R + t)
      (wavePos ((waveSemigroup a V ha hV).realOperator t U₀))
      (waveVel ((waveSemigroup a V ha hV).realOperator t U₀)) :=
  isCompactlySupportedData_duhamel_of_tail_bound a V ha hV ht continuousOn_const hU₀
    (((waveSemigroup a V ha hV).realOperator_continuousOn_Ici U₀).mono Icc_subset_Ici_self)
    (fun s _ ↦ by
      rw [wavePair_zero]; exact ((waveSemigroup a V ha hV).duhamel_zero_forcing U₀ s).symm)
    ⟨0, le_rfl, fun s _ ↦ by simp⟩ t ⟨ht, le_rfl⟩


end Papers.arxiv_2302_08114
