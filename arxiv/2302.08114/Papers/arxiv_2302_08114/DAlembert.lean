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

public import Papers.arxiv_2302_08114.Semigroup
public import Papers.arxiv_2302_08114.Translation

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# d'Alembert Representation for the Free Wave Semigroup on `ℝ`

Constructs the d'Alembert propagator `dAlembertWave` on `WavePhase = H¹(ℝ) × L²(ℝ)` and proves
that `freeWaveSemigroup.realOperator t U₀ = dAlembertWave t U₀` for all `U₀ ∈ WavePhase` and
`t ≥ 0`.

## Main declarations

* `dAlembertIntegralL2`, `dAlembertIntegralGradL2`, `hasWeakLineDerivOn_dAlembertIntegral`,
  `dAlembertIntegralH1`.
* `dAlembertPos`, `dAlembertVel`, `dAlembertWave`, `dAlembertWave_zero`.
* `freeWaveSemigroup_realOperator_eq_dAlembert`.

## Source correspondence

Supports finite speed of propagation via variation of constants in Section 3 of
`main.tex` (`arXiv:2302.08114`, compiled lines 605–606).

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2302_08114

local instance instFactOneLeTwoDAlembert : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-! ### 3. d'Alembert Representation for the Free Wave Semigroup -/

/-- Assemble an `H¹(ℝ)` element from an `L²(ℝ)` function `u` and weak derivative `v`. -/
private def h1MkOfL2WeakDeriv (u v : Lp ℝ 2 (volume : Measure ℝ))
    (hw : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (u : ℝ → ℝ) (v : ℝ → ℝ) 1) :
    TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
  let u' := (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq).symm u
  let v' := (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq).symm v
  TauCeti.W1p.mk u' v' <| by
    refine TauCeti.hasWeakFDerivOn_iff.mpr fun d ↦ ?_
    have hs : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤
        (u : ℝ → ℝ) (d • (v : ℝ → ℝ)) d := by
      simpa only [smul_eq_mul, mul_one] using hw.smul_direction d
    refine (hs.congr_ae ?_).congr_ae_deriv ?_
    · exact Eventually.of_forall fun x ↦ by
        dsimp only [u']; rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]
    · filter_upwards with x
      dsimp only [v']; rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]
      simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]

private lemma h1ValueL_h1MkOfL2WeakDeriv (u v : Lp ℝ 2 (volume : Measure ℝ))
    (hw : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (u : ℝ → ℝ) (v : ℝ → ℝ) 1) :
    TauCeti.h1ValueL (h1MkOfL2WeakDeriv u v hw) = u := by
  rw [TauCeti.h1ValueL_def, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply,
    h1MkOfL2WeakDeriv, TauCeti.W1p.value_mk]
  exact (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq).apply_symm_apply u

private lemma h1DerivL_h1MkOfL2WeakDeriv (u v : Lp ℝ 2 (volume : Measure ℝ))
    (hw : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (u : ℝ → ℝ) (v : ℝ → ℝ) 1) :
    TauCeti.h1DerivL (h1MkOfL2WeakDeriv u v hw) = v := by
  rw [TauCeti.h1DerivL_def, ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply,
    h1MkOfL2WeakDeriv, TauCeti.W1p.gradient_mk]
  exact (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq).apply_symm_apply v

/-- The `L²(ℝ)` d'Alembert velocity integral `v ↦ (1/2) ∫_{-t}^t τ_y v dy`. -/
def dAlembertIntegralL2 (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (2⁻¹ : ℝ) • ∫ y in (-t)..t, (volume : Measure ℝ).translateLp 2 y v
      map_add' := fun v₁ v₂ ↦ by
        simp only [map_add, ← smul_add]
        congr 1
        exact intervalIntegral.integral_add
          ((Measure.continuous_translateLp ENNReal.ofNat_ne_top v₁).intervalIntegrable _ _)
          ((Measure.continuous_translateLp ENNReal.ofNat_ne_top v₂).intervalIntegrable _ _)
      map_smul' := fun c v ↦ by
        simp only [map_smul, RingHom.id_apply, intervalIntegral.integral_smul, smul_comm c] }
    |t|
    fun v ↦ by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -t) (b := t)
        (f := fun y : ℝ ↦ (volume : Measure ℝ).translateLp 2 y v)
        (C := ‖v‖) (fun y _ ↦ (((volume : Measure ℝ).translateLp 2 y).norm_map v).le)
      rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two] at hle
      change ‖(2⁻¹ : ℝ) • ∫ y in (-t)..t, (volume : Measure ℝ).translateLp 2 y v‖ ≤ |t| * ‖v‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc 2⁻¹ * ‖∫ y in (-t)..t, (volume : Measure ℝ).translateLp 2 y v‖
          ≤ 2⁻¹ * (‖v‖ * (2 * |t|)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = |t| * ‖v‖ := by ring

theorem dAlembertIntegralL2_apply (t : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    dAlembertIntegralL2 t v =
      (2⁻¹ : ℝ) • ∫ y in (-t)..t, (volume : Measure ℝ).translateLp 2 y v := by rfl

/-- Norm bound `‖dAlembertIntegralL2 t v‖ ≤ |t| * ‖v‖`. -/
theorem norm_dAlembertIntegralL2_le (t : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖dAlembertIntegralL2 t v‖ ≤ |t| * ‖v‖ :=
  (dAlembertIntegralL2 t).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (abs_nonneg t) _)
      (norm_nonneg v))

/-- Spatial derivative `(1/2)(τ_t v - τ_{-t} v)` of `dAlembertIntegralL2 t v`. -/
def dAlembertIntegralGradL2 (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (2⁻¹ : ℝ) •
    ((((volume : Measure ℝ).translateLp 2 t).toLinearIsometry.toContinuousLinearMap) -
      (((volume : Measure ℝ).translateLp 2 (-t)).toLinearIsometry.toContinuousLinearMap))

theorem dAlembertIntegralGradL2_apply (t : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    dAlembertIntegralGradL2 t v =
      (2⁻¹ : ℝ) • ((volume : Measure ℝ).translateLp 2 t v -
        (volume : Measure ℝ).translateLp 2 (-t) v) := by rfl

/-- Norm bound `‖dAlembertIntegralGradL2 t v‖ ≤ ‖v‖`. -/
theorem norm_dAlembertIntegralGradL2_le (t : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖dAlembertIntegralGradL2 t v‖ ≤ ‖v‖ := by
  rw [dAlembertIntegralGradL2_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖(volume : Measure ℝ).translateLp 2 t v‖ = ‖v‖ :=
    ((volume : Measure ℝ).translateLp 2 t).norm_map v
  have h2 : ‖(volume : Measure ℝ).translateLp 2 (-t) v‖ = ‖v‖ :=
    ((volume : Measure ℝ).translateLp 2 (-t)).norm_map v
  linarith [norm_sub_le ((volume : Measure ℝ).translateLp 2 t v)
    ((volume : Measure ℝ).translateLp 2 (-t) v)]

/-- Weak derivative identity for `dAlembertIntegralL2 t v` on `ℝ`. -/
theorem hasWeakLineDerivOn_dAlembertIntegral (t : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤
      (dAlembertIntegralL2 t v : ℝ → ℝ) (dAlembertIntegralGradL2 t v : ℝ → ℝ) 1 := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance,
    ((Lp.memLp (dAlembertIntegralL2 t v)).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    ((Lp.memLp (dAlembertIntegralGradL2 t v)).locallyIntegrable
      (by norm_num)).locallyIntegrableOn _,
    fun φ ↦ ?_⟩
  have hlhs : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (dAlembertIntegralL2 t v x) ∂volume =
      inner ℝ (TauCeti.h1DerivL (ofTestFunctionH1 φ)) (dAlembertIntegralL2 t v) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1DerivL_ofTestFunctionH1_ae φ] with x hx
    rw [hx, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv,
      smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
  have hrhs : ∫ x, (φ : ℝ → ℝ) x • (dAlembertIntegralGradL2 t v x) ∂volume =
      inner ℝ (TauCeti.h1ValueL (ofTestFunctionH1 φ)) (dAlembertIntegralGradL2 t v) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1ValueL_ofTestFunctionH1_ae φ] with x hx
    rw [hx, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hlhs, hrhs, dAlembertIntegralL2_apply, dAlembertIntegralGradL2_apply,
    inner_smul_right, inner_smul_right, eq_neg_iff_add_eq_zero, ← mul_add]
  have hint : IntervalIntegrable
      (fun y ↦ (volume : Measure ℝ).translateLp 2 y v) volume (-t) t :=
    (Measure.continuous_translateLp ENNReal.ofNat_ne_top v).intervalIntegrable _ _
  let L : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] ℝ := innerSL ℝ (TauCeti.h1DerivL (ofTestFunctionH1 φ))
  have hcomm : inner ℝ (TauCeti.h1DerivL (ofTestFunctionH1 φ))
      (∫ y in (-t)..t, (volume : Measure ℝ).translateLp 2 y v) =
      ∫ y in (-t)..t, inner ℝ (TauCeti.h1DerivL (ofTestFunctionH1 φ))
        ((volume : Measure ℝ).translateLp 2 y v) := (L.intervalIntegral_comp_comm hint).symm
  let F : ℝ → ℝ := fun y ↦
    inner ℝ ((volume : Measure ℝ).translateLp 2 (-y) (TauCeti.h1ValueL (ofTestFunctionH1 φ))) v
  have hF : ∀ y : ℝ, HasDerivAt F (-(inner ℝ (TauCeti.h1DerivL (ofTestFunctionH1 φ))
      ((volume : Measure ℝ).translateLp 2 y v))) y := fun y ↦ by
    have hd := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_translateLp_neg_ofTestFunctionH1 φ y)
    have heq : F = (innerSL ℝ v) ∘ fun r ↦ (volume : Measure ℝ).translateLp 2 (-r)
        (TauCeti.h1ValueL (ofTestFunctionH1 φ)) := by
      ext r; simp only [Function.comp_apply, F, innerSL_apply_apply, real_inner_comm]
    rw [heq]; convert hd using 1
    rw [innerSL_apply_apply, inner_neg_right, inner_translateLp_right, real_inner_comm]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -t) (b := t)
    (fun y _ ↦ hF y) ((L.continuous.comp
      (Measure.continuous_translateLp ENNReal.ofNat_ne_top v)).neg.intervalIntegrable (-t) t)
  rw [intervalIntegral.integral_neg] at hftc
  have hftc' : ∫ y in (-t)..t, inner ℝ (TauCeti.h1DerivL (ofTestFunctionH1 φ))
      ((volume : Measure ℝ).translateLp 2 y v) = F (-t) - F t := by linarith
  have hFsub : F (-t) - F t + inner ℝ (TauCeti.h1ValueL (ofTestFunctionH1 φ))
      ((volume : Measure ℝ).translateLp 2 t v - (volume : Measure ℝ).translateLp 2 (-t) v) = 0 := by
    simp only [F, neg_neg, inner_sub_right, inner_translateLp_right]; ring
  rw [hcomm, hftc', hFsub, mul_zero]

private lemma norm_h1MkOfL2WeakDeriv_dAlembert_le (t : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖h1MkOfL2WeakDeriv (dAlembertIntegralL2 t v) (dAlembertIntegralGradL2 t v)
      (hasWeakLineDerivOn_dAlembertIntegral t v)‖ ≤ Real.sqrt (|t| ^ 2 + 1) * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [TauCeti.norm_sq_h1_eq, h1ValueL_h1MkOfL2WeakDeriv, h1DerivL_h1MkOfL2WeakDeriv,
    mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_dAlembertIntegralL2_le t v),
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_dAlembertIntegralGradL2_le t v)]

/-- The `H¹(ℝ)` d'Alembert integral operator `v ↦ (1/2) ∫_{-t}^t τ_y v dy`. -/
def dAlembertIntegralH1 (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        h1MkOfL2WeakDeriv (dAlembertIntegralL2 t v) (dAlembertIntegralGradL2 t v)
          (hasWeakLineDerivOn_dAlembertIntegral t v)
      map_add' := fun v₁ v₂ ↦ TauCeti.h1ValueL_injective <| by
        rw [h1ValueL_h1MkOfL2WeakDeriv, TauCeti.h1ValueL.map_add,
          h1ValueL_h1MkOfL2WeakDeriv, h1ValueL_h1MkOfL2WeakDeriv, map_add]
      map_smul' := fun c v ↦ TauCeti.h1ValueL_injective <| by
        rw [RingHom.id_apply, h1ValueL_h1MkOfL2WeakDeriv, TauCeti.h1ValueL.map_smul,
          h1ValueL_h1MkOfL2WeakDeriv, map_smul] }
    (Real.sqrt (|t| ^ 2 + 1))
    (norm_h1MkOfL2WeakDeriv_dAlembert_le t)

/-- Equational unfolding of `dAlembertIntegralH1`. -/
private lemma dAlembertIntegralH1_def (t : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    dAlembertIntegralH1 t v =
      h1MkOfL2WeakDeriv (dAlembertIntegralL2 t v) (dAlembertIntegralGradL2 t v)
        (hasWeakLineDerivOn_dAlembertIntegral t v) := by rfl

@[grind =]
theorem h1ValueL_dAlembertIntegralH1 (t : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    TauCeti.h1ValueL (dAlembertIntegralH1 t v) = dAlembertIntegralL2 t v := by
  rw [dAlembertIntegralH1_def, h1ValueL_h1MkOfL2WeakDeriv]

@[grind =]
theorem h1DerivL_dAlembertIntegralH1 (t : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    TauCeti.h1DerivL (dAlembertIntegralH1 t v) = dAlembertIntegralGradL2 t v := by
  rw [dAlembertIntegralH1_def, h1DerivL_h1MkOfL2WeakDeriv]

@[grind =]
theorem dAlembertIntegralH1_zero (v : Lp ℝ 2 (volume : Measure ℝ)) :
    dAlembertIntegralH1 0 v = 0 :=
  TauCeti.h1ValueL_injective <| by
    rw [h1ValueL_dAlembertIntegralH1, dAlembertIntegralL2_apply, map_zero]; simp

/-- d'Alembert displacement component
`u(t) = (1/2)(τ_t u₀ + τ_{-t} u₀) + (1/2) ∫_{-t}^t τ_y u₁ dy`. -/
def dAlembertPos (t : ℝ) : WavePhase →L[ℝ] TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
  (2⁻¹ : ℝ) • ((h1Translate t + h1Translate (-t)).comp wavePos) +
    (dAlembertIntegralH1 t).comp waveVel

theorem dAlembertPos_apply (t : ℝ) (U₀ : WavePhase) :
    dAlembertPos t U₀ =
      (2⁻¹ : ℝ) • (h1Translate t (wavePos U₀) + h1Translate (-t) (wavePos U₀)) +
        dAlembertIntegralH1 t (waveVel U₀) := by rfl

/-- d'Alembert velocity component
`v(t) = (1/2)(τ_t u₀' - τ_{-t} u₀') + (1/2)(τ_t u₁ + τ_{-t} u₁)`. -/
def dAlembertVel (t : ℝ) : WavePhase →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (2⁻¹ : ℝ) •
      (((((volume : Measure ℝ).translateLp 2 t).toLinearIsometry.toContinuousLinearMap) -
        (((volume : Measure ℝ).translateLp 2 (-t)).toLinearIsometry.toContinuousLinearMap)).comp
        (TauCeti.h1DerivL.comp wavePos)) +
    (2⁻¹ : ℝ) •
      (((((volume : Measure ℝ).translateLp 2 t).toLinearIsometry.toContinuousLinearMap) +
        (((volume : Measure ℝ).translateLp 2 (-t)).toLinearIsometry.toContinuousLinearMap)).comp
        waveVel)

theorem dAlembertVel_apply (t : ℝ) (U₀ : WavePhase) :
    dAlembertVel t U₀ =
      (2⁻¹ : ℝ) • ((volume : Measure ℝ).translateLp 2 t (TauCeti.h1DerivL (wavePos U₀)) -
        (volume : Measure ℝ).translateLp 2 (-t) (TauCeti.h1DerivL (wavePos U₀))) +
      (2⁻¹ : ℝ) • ((volume : Measure ℝ).translateLp 2 t (waveVel U₀) +
        (volume : Measure ℝ).translateLp 2 (-t) (waveVel U₀)) := by rfl

/-- Full d'Alembert propagator on `WavePhase = H¹(ℝ) × L²(ℝ)`. -/
def dAlembertWave (t : ℝ) : WavePhase →L[ℝ] WavePhase :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (Lp ℝ 2 (volume : Measure ℝ))).symm.toContinuousLinearMap).comp
    ((dAlembertPos t).prod (dAlembertVel t))

theorem dAlembertWave_apply (t : ℝ) (U₀ : WavePhase) :
    dAlembertWave t U₀ = wavePair (dAlembertPos t U₀) (dAlembertVel t U₀) := by
  rw [wavePair_def]; rfl

@[grind =]
theorem wavePos_dAlembertWave (t : ℝ) (U₀ : WavePhase) :
    wavePos (dAlembertWave t U₀) = dAlembertPos t U₀ := by
  rw [dAlembertWave_apply, wavePos_wavePair]

@[simp, grind =]
theorem waveVel_dAlembertWave (t : ℝ) (U₀ : WavePhase) :
    waveVel (dAlembertWave t U₀) = dAlembertVel t U₀ := by
  rw [dAlembertWave_apply, waveVel_wavePair]

/-- At `t = 0`, `dAlembertWave 0 U₀ = U₀`. -/
@[simp, grind =]
theorem dAlembertWave_zero (U₀ : WavePhase) : dAlembertWave 0 U₀ = U₀ := by
  apply wavePhase_ext
  · rw [wavePos_dAlembertWave, dAlembertPos_apply, h1Translate_zero, neg_zero,
      h1Translate_zero, dAlembertIntegralH1_zero, add_zero, ← two_smul ℝ, smul_smul]
    norm_num
  · rw [waveVel_dAlembertWave, dAlembertVel_apply, neg_zero, Measure.translateLp_zero,
      sub_self, smul_zero, zero_add, ← two_smul ℝ, smul_smul]
    norm_num

private lemma hasDerivAt_dAlembertIntegralH1_test (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ dAlembertIntegralH1 s (TauCeti.h1ValueL (ofTestFunctionH1 ψ)))
      ((2⁻¹ : ℝ) • (h1Translate t (ofTestFunctionH1 ψ) + h1Translate (-t) (ofTestFunctionH1 ψ)))
      t := by
  set φ₀ := TauCeti.h1ValueL (ofTestFunctionH1 ψ)
  have hc : Continuous (fun y : ℝ ↦ (volume : Measure ℝ).translateLp 2 y φ₀) :=
    Measure.continuous_translateLp ENNReal.ofNat_ne_top φ₀
  have hd_pos : HasDerivAt
      (fun s : ℝ ↦ ∫ y in (0 : ℝ)..s, (volume : Measure ℝ).translateLp 2 y φ₀)
      ((volume : Measure ℝ).translateLp 2 t φ₀) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd_neg : HasDerivAt
      (fun s : ℝ ↦ ∫ y in (0 : ℝ)..(-s), (volume : Measure ℝ).translateLp 2 y φ₀)
      (-((volume : Measure ℝ).translateLp 2 (-t) φ₀)) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (-t))
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    convert h1.scomp t (hasDerivAt_neg t) using 1
    · rfl
    · rw [neg_one_smul]
  have hd_val : HasDerivAt (fun s : ℝ ↦ TauCeti.h1ValueL (dAlembertIntegralH1 s φ₀))
      ((2⁻¹ : ℝ) • ((volume : Measure ℝ).translateLp 2 t φ₀ +
        (volume : Measure ℝ).translateLp 2 (-t) φ₀)) t := by
    convert (hd_pos.sub hd_neg).const_smul (2⁻¹ : ℝ) using 1
    · ext s
      dsimp only [Pi.smul_apply, Pi.sub_apply]
      rw [h1ValueL_dAlembertIntegralH1, dAlembertIntegralL2_apply,
        intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 s)
          (hc.intervalIntegrable 0 (-s))]
    · rw [sub_neg_eq_add]
  have hd_grad : HasDerivAt (fun s : ℝ ↦ TauCeti.h1DerivL (dAlembertIntegralH1 s φ₀))
      ((2⁻¹ : ℝ) • ((volume : Measure ℝ).translateLp 2 t (TauCeti.h1DerivL (ofTestFunctionH1 ψ)) +
        (volume : Measure ℝ).translateLp 2 (-t)
          (TauCeti.h1DerivL (ofTestFunctionH1 ψ)))) t := by
    convert ((hasDerivAt_translateLp_ofTestFunctionH1 ψ t).sub
      (hasDerivAt_translateLp_neg_ofTestFunctionH1 ψ t)).const_smul (2⁻¹ : ℝ) using 1
    · ext s
      dsimp only [Pi.smul_apply, Pi.sub_apply]
      rw [h1DerivL_dAlembertIntegralH1, dAlembertIntegralGradL2_apply]
    · rw [sub_neg_eq_add]
  refine hasDerivAt_of_h1Pair (fun _ ↦ ⟨rfl, rfl⟩) ?_ ?_
  · rw [map_smul, map_add, h1ValueL_h1Translate, h1ValueL_h1Translate]; exact hd_val
  · rw [map_smul, map_add, h1DerivL_h1Translate, h1DerivL_h1Translate]; exact hd_grad

/-- For every `U₀ ∈ WavePhase` and `t ≥ 0`,
`freeWaveSemigroup.realOperator t U₀ = dAlembertWave t U₀`. -/
theorem freeWaveSemigroup_realOperator_eq_dAlembert (U₀ : WavePhase) {t : ℝ} (ht : 0 ≤ t) :
    freeWaveSemigroup.realOperator t U₀ = dAlembertWave t U₀ := by
  have hdense : ∀ φ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      freeWaveSemigroup.realOperator t (testPairToWavePhase φ ψ) =
        dAlembertWave t (testPairToWavePhase φ ψ) := by
    intro φ ψ
    set U_test := testPairToWavePhase φ ψ
    set traj : ℝ → WavePhase := fun s ↦ dAlembertWave s U_test
    have hcl : TauCeti.Semigroups.IsClassicalSolution freeWaveGenerator U_test traj := by
      let u₁ : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2 := fun s ↦ dAlembertPos s U_test
      let v₁ : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2 := fun s ↦
        (2⁻¹ : ℝ) • (h1Translate s (ofTestFunctionH1 (derivTestFunction φ)) +
          h1Translate (-s) (ofTestFunctionH1 (derivTestFunction φ))) +
        (2⁻¹ : ℝ) • (h1Translate s (ofTestFunctionH1 ψ) -
          h1Translate (-s) (ofTestFunctionH1 ψ))
      have hv₁_eq : ∀ s : ℝ, TauCeti.h1ValueL (v₁ s) = TauCeti.h1DerivL (u₁ s) := fun s ↦ by
        simp only [v₁, u₁, dAlembertPos_apply, U_test, testPairToWavePhase_def,
          wavePos_wavePair, waveVel_wavePair, map_add, map_sub, map_smul,
          h1ValueL_h1Translate, h1DerivL_h1Translate,
          h1ValueL_ofTestFunctionH1_derivTestFunction, h1DerivL_dAlembertIntegralH1,
          dAlembertIntegralGradL2_apply]
      let u₂ : ℝ → TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2 := fun s ↦
        TauCeti.h2MkOfH1Deriv (u₁ s) (v₁ s) (hv₁_eq s)
      let v₂ : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2 := fun s ↦
        (2⁻¹ : ℝ) • (h1Translate s (ofTestFunctionH1 (derivTestFunction φ)) -
          h1Translate (-s) (ofTestFunctionH1 (derivTestFunction φ))) +
        (2⁻¹ : ℝ) • (h1Translate s (ofTestFunctionH1 ψ) +
          h1Translate (-s) (ofTestFunctionH1 ψ))
      have hv₂_eq : ∀ s : ℝ, TauCeti.h1ValueL (v₂ s) = dAlembertVel s U_test := fun s ↦ by
        simp only [v₂, dAlembertVel_apply, U_test, testPairToWavePhase_def,
          wavePos_wavePair, waveVel_wavePair, map_add, map_sub, map_smul,
          h1ValueL_h1Translate, h1ValueL_ofTestFunctionH1_derivTestFunction]
      have htraj_eq : ∀ s : ℝ, traj s =
          wavePair (TauCeti.h2ToH1L (u₂ s)) (TauCeti.h1ValueL (v₂ s)) := fun s ↦ by
        rw [TauCeti.h2ToH1L_h2MkOfH1Deriv, hv₂_eq s]; exact dAlembertWave_apply s U_test
      have hmem : ∀ s : ℝ, traj s ∈ freeWaveGenerator.domain := fun s ↦ by
        rw [htraj_eq s, freeWaveGenerator_domain]
        exact pair_mem_waveGeneratorDomain (u₂ s) (v₂ s)
      have hgen : ∀ s : ℝ, freeWaveGenerator ⟨traj s, hmem s⟩ =
          wavePair (v₂ s) (TauCeti.h2SecondDerivL (u₂ s)) := fun s ↦ by
        rw [show (⟨traj s, hmem s⟩ : freeWaveGenerator.domain) =
            ⟨wavePair (TauCeti.h2ToH1L (u₂ s)) (TauCeti.h1ValueL (v₂ s)),
              freeWaveGenerator_domain.symm ▸ pair_mem_waveGeneratorDomain (u₂ s) (v₂ s)⟩ from
            Subtype.ext (htraj_eq s)]
        exact freeWaveGenerator_apply_pair (u₂ s) (v₂ s)
      let φ'' := TauCeti.h1DerivL (ofTestFunctionH1 (derivTestFunction φ))
      let ψ' := TauCeti.h1DerivL (ofTestFunctionH1 ψ)
      let acc : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun s ↦
        (2⁻¹ : ℝ) • ((volume : Measure ℝ).translateLp 2 s φ'' +
          (volume : Measure ℝ).translateLp 2 (-s) φ'') +
        (2⁻¹ : ℝ) • ((volume : Measure ℝ).translateLp 2 s ψ' -
          (volume : Measure ℝ).translateLp 2 (-s) ψ')
      have hacc_eq : ∀ s : ℝ, TauCeti.h2SecondDerivL (u₂ s) = acc s := fun s ↦ by
        rw [TauCeti.h2SecondDerivL_h2MkOfH1Deriv]
        simp only [v₁, acc, φ'', ψ', map_add, map_sub, map_smul, h1DerivL_h1Translate]
      let u' : ℝ → WavePhase := fun s ↦ wavePair (v₂ s) (acc s)
      have hc_v2 : Continuous v₂ := by
        have h1 := continuous_iff_continuousAt.2 fun r ↦
          (hasDerivAt_h1Translate_ofTestFunctionH1 (derivTestFunction φ) r).continuousAt
        have h2 := continuous_iff_continuousAt.2 fun r ↦
          (hasDerivAt_h1Translate_neg_ofTestFunctionH1 (derivTestFunction φ) r).continuousAt
        have h3 := continuous_iff_continuousAt.2 fun r ↦
          (hasDerivAt_h1Translate_ofTestFunctionH1 ψ r).continuousAt
        have h4 := continuous_iff_continuousAt.2 fun r ↦
          (hasDerivAt_h1Translate_neg_ofTestFunctionH1 ψ r).continuousAt
        exact ((h1.sub h2).const_smul (2⁻¹ : ℝ)).add ((h3.add h4).const_smul (2⁻¹ : ℝ))
      have hc_acc : Continuous acc :=
        (((Measure.continuous_translateLp ENNReal.ofNat_ne_top φ'').add
          ((Measure.continuous_translateLp ENNReal.ofNat_ne_top φ'').comp
            continuous_neg)).const_smul (2⁻¹ : ℝ)).add
        (((Measure.continuous_translateLp ENNReal.ofNat_ne_top ψ').sub
          ((Measure.continuous_translateLp ENNReal.ofNat_ne_top ψ').comp
            continuous_neg)).const_smul (2⁻¹ : ℝ))
      have hc_u' : Continuous u' :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
          (Lp ℝ 2 (volume : Measure ℝ))).symm.continuous.comp (hc_v2.prodMk hc_acc)).congr
          fun r ↦ by dsimp only [Function.comp_apply, u']; rw [wavePair_def]; rfl
      rw [TauCeti.Semigroups.isClassicalSolution_iff]
      refine ⟨dAlembertWave_zero U_test, u', hc_u'.continuousOn, fun s _ ↦ ⟨hmem s, ?_, ?_⟩⟩
      · have hd_pos : HasDerivAt (fun r : ℝ ↦ dAlembertPos r U_test) (v₂ s) s := by
          have hsum := (((hasDerivAt_h1Translate_ofTestFunctionH1 φ s).add
            (hasDerivAt_h1Translate_neg_ofTestFunctionH1 φ s)).const_smul (2⁻¹ : ℝ)).add
            (hasDerivAt_dAlembertIntegralH1_test ψ s)
          convert hsum using 1
          · funext r
            simp only [Pi.add_apply, Pi.smul_apply, dAlembertPos_apply, U_test,
              testPairToWavePhase_def, wavePos_wavePair, waveVel_wavePair]
          · simp only [v₂, sub_eq_add_neg]
        have hd_vel : HasDerivAt (fun r : ℝ ↦ dAlembertVel r U_test) (acc s) s := by
          have hsum := (((hasDerivAt_translateLp_ofTestFunctionH1 (derivTestFunction φ) s).sub
            (hasDerivAt_translateLp_neg_ofTestFunctionH1 (derivTestFunction φ) s)).const_smul
              (2⁻¹ : ℝ)).add
            (((hasDerivAt_translateLp_ofTestFunctionH1 ψ s).add
              (hasDerivAt_translateLp_neg_ofTestFunctionH1 ψ s)).const_smul (2⁻¹ : ℝ))
          convert hsum using 1
          · funext r
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, dAlembertVel_apply,
              U_test, testPairToWavePhase_def, wavePos_wavePair, waveVel_wavePair,
              h1ValueL_ofTestFunctionH1_derivTestFunction]
          · simp only [acc, φ'', ψ', sub_eq_add_neg, neg_neg]
        let e := (WithLp.prodContinuousLinearEquiv 2 ℝ
          (TauCeti.W1p (volume : Measure ℝ) ⊤ 2) (Lp ℝ 2 (volume : Measure ℝ))).symm
        have hret := e.hasFDerivAt.comp_hasDerivWithinAt s
          ((HasDerivAt.prodMk hd_pos hd_vel).hasDerivWithinAt (s := Set.Ici 0))
        convert hret using 1
        · funext r
          exact (dAlembertWave_apply r U_test).trans (by rw [wavePair_def]; rfl)
        · dsimp only [u']; rw [wavePair_def]; rfl
      · rw [hgen s, hacc_eq s]
    rw [← freeWaveSemigroup_generator] at hcl
    exact (hcl.eq_realOperator ht).symm
  have hclosed : IsClosed {U : WavePhase |
      freeWaveSemigroup.realOperator t U = dAlembertWave t U} :=
    isClosed_eq (freeWaveSemigroup.realOperator t).continuous (dAlembertWave t).continuous
  have hsub : Set.range (Function.uncurry testPairToWavePhase) ⊆
      {U : WavePhase | freeWaveSemigroup.realOperator t U = dAlembertWave t U} := by
    rintro _ ⟨⟨φ, ψ⟩, rfl⟩
    exact hdense φ ψ
  have hcl_sub := closure_minimal hsub hclosed
  rw [denseRange_testPairToWavePhase.closure_range] at hcl_sub
  exact hcl_sub (mem_univ U₀)

end Papers.arxiv_2302_08114
