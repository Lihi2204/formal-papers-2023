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

public import Papers.arxiv_2302_08114.WavePhase

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.Translation
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Whole-Line Sobolev Translations and Smooth Translation Differentiability

Defines isometric whole-line translation operators `h1Translate` on `H¹(ℝ)`, exterior vanishing
propagation for weak derivatives, and strong `H¹(ℝ)`/`L²(ℝ)` differentiability along translations
of smooth compactly supported test functions.

## Main declarations

* `ae_eq_zero_of_abs_gt_of_h1ValueL`.
* `h1Translate`, `norm_h1Translate`, `h1ValueL_h1Translate`, `h1DerivL_h1Translate`,
  `inner_translateLp_right`, `translateLp_add_apply`, `h1Translate_add`.
* `derivTestFunction`, `hasDerivAt_translateLp_ofTestFunctionH1`,
  `hasDerivAt_translateLp_neg_ofTestFunctionH1`, `hasDerivAt_of_h1Pair`,
  `hasDerivAt_h1Translate_ofTestFunctionH1`, `hasDerivAt_h1Translate_neg_ofTestFunctionH1`.

## Source correspondence

Supports the d'Alembert and finite-speed propagation analysis in Section 3 of
`main.tex` (`arXiv:2302.08114`, compiled lines 605–606).

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2302_08114

local instance instFactOneLeTwo : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma ae_restrict_top_eq :
    ae ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) = ae (volume : Measure ℝ) := by
  rw [restrict_top_volume_eq]

/-- If an `H¹(ℝ)` function vanishes a.e. on `{|x| > R}`, its weak derivative does as well. -/
theorem ae_eq_zero_of_abs_gt_of_h1ValueL (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    {R : ℝ} (hu : ∀ᵐ x : ℝ, R < |x| → TauCeti.h1ValueL u x = 0) :
    ∀ᵐ x : ℝ, R < |x| → TauCeti.h1DerivL u x = 0 := by
  let Ω' : Opens ℝ := ⟨{x : ℝ | R < |x|}, isOpen_lt continuous_const continuous_abs⟩
  have hw1 : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) Ω'
      (TauCeti.h1ValueL u : ℝ → ℝ) (TauCeti.h1DerivL u : ℝ → ℝ) 1 :=
    (TauCeti.hasWeakLineDerivOn_h1ValueL u).mono (le_top : Ω' ≤ ⊤)
  have hw0 : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) Ω'
      (TauCeti.h1ValueL u : ℝ → ℝ) (fun _ ↦ (0 : ℝ)) 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hw1.locallyIntegrableOn, locallyIntegrableOn_const 0, fun φ ↦ ?_⟩
    simp only [smul_zero, integral_zero, neg_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu] with x hx
    by_cases hmem : x ∈ Ω'
    · rw [hx hmem, smul_zero, Pi.zero_apply]
    · have hnot : x ∉ tsupport (φ : ℝ → ℝ) := fun hts ↦ hmem (φ.tsupport_subset hts)
      have hvan : (φ : ℝ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, hvan.fderiv_eq,
        Pi.zero_def, fderiv_const_apply]; simp
  have hae := hw1.ae_eq hw0
  rw [EventuallyEq, ae_restrict_iff' Ω'.isOpen.measurableSet] at hae
  filter_upwards [hae] with x hx hlt
  exact hx hlt

/-! ### 1. Whole-Line `H¹(ℝ)` and `L²(ℝ)` Translation Operators -/

/-- Whole-line translation `u ↦ u(· + h)` on `H¹(ℝ)`. -/
def h1Translate (h : ℝ) :
    TauCeti.W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
  ContinuousLinearMap.codRestrict
    (((((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)).translateLp 2
        h).toLinearIsometry.toContinuousLinearMap).comp
      (TauCeti.w1pSubmodule (volume : Measure ℝ) ⊤ 2).toSubmodule.subtypeL)
    (TauCeti.w1pSubmodule (volume : Measure ℝ) ⊤ 2).toSubmodule
    fun u ↦ TauCeti.Sobolev1JetLp.translateLp_mem_w1pSubmodule h u.2

theorem h1Translate_def (h : ℝ) :
    h1Translate h =
      ContinuousLinearMap.codRestrict
        (((((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)).translateLp 2
            h).toLinearIsometry.toContinuousLinearMap).comp
          (TauCeti.w1pSubmodule (volume : Measure ℝ) ⊤ 2).toSubmodule.subtypeL)
        (TauCeti.w1pSubmodule (volume : Measure ℝ) ⊤ 2).toSubmodule
        fun u ↦ TauCeti.Sobolev1JetLp.translateLp_mem_w1pSubmodule h u.2 := by rfl

/-- `h1Translate h` preserves the `H¹(ℝ)` norm. -/
@[grind =]
theorem norm_h1Translate (h : ℝ) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖h1Translate h u‖ = ‖u‖ := by
  rw [h1Translate_def]
  exact (((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)).translateLp 2 h).norm_map u.1

/-- Operator norm bound `‖h1Translate h‖ ≤ 1`. -/
theorem opNorm_h1Translate_le (h : ℝ) : ‖h1Translate h‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun u ↦ by rw [norm_h1Translate, one_mul]

/-- Translation by `0` is the identity on `H¹(ℝ)`. -/
@[grind =]
theorem h1Translate_zero (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) : h1Translate 0 u = u := by
  apply Subtype.ext
  rw [h1Translate_def]
  exact Measure.translateLp_zero u.1

/-- `h1Translate` commutes with `TauCeti.h1ValueL` and whole-line `L²` translation. -/
@[grind =]
theorem h1ValueL_h1Translate (h : ℝ) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    TauCeti.h1ValueL (h1Translate h u) =
      (volume : Measure ℝ).translateLp 2 h (TauCeti.h1ValueL u) := by
  apply Lp.ext
  have hcoe1 := Measure.coeFn_translateLp
    (mu := (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) h
    (TauCeti.Sobolev1JetLp.value u.1)
  rw [ae_restrict_top_eq] at hcoe1
  have hq := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.tendsto_ae
  filter_upwards [hcoe1, Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) h
    (TauCeti.h1ValueL u), hq.eventually (Eventually.of_forall fun x ↦ TauCeti.coeFn_h1ValueL u x)]
    with x hx1 hx2 hx3
  have hv : TauCeti.W1p.value (h1Translate h u) =
      ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)).translateLp 2 h
        (TauCeti.W1p.value u) := by
    rw [TauCeti.W1p.value_coe, TauCeti.W1p.value_coe]
    exact TauCeti.Sobolev1JetLp.value_translateLp (mu := (volume : Measure ℝ)) (p := 2) h u.1
  rw [TauCeti.coeFn_h1ValueL, hv, TauCeti.W1p.value_coe, hx1, hx2, Function.comp_apply,
    Function.comp_apply, ← TauCeti.W1p.value_coe u]
  exact hx3.symm

/-- `h1Translate` commutes with `TauCeti.h1DerivL` and whole-line `L²` translation. -/
@[grind =]
theorem h1DerivL_h1Translate (h : ℝ) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    TauCeti.h1DerivL (h1Translate h u) =
      (volume : Measure ℝ).translateLp 2 h (TauCeti.h1DerivL u) := by
  apply Lp.ext
  have hcoe1 := Measure.coeFn_translateLp
    (mu := (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) h
    (TauCeti.Sobolev1JetLp.gradient u.1)
  rw [ae_restrict_top_eq] at hcoe1
  have hq := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.tendsto_ae
  filter_upwards [hcoe1, Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) h
    (TauCeti.h1DerivL u), hq.eventually (Eventually.of_forall fun x ↦ TauCeti.coeFn_h1DerivL u x)]
    with x hx1 hx2 hx3
  have hg : TauCeti.W1p.gradient (h1Translate h u) =
      ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)).translateLp 2 h
        (TauCeti.W1p.gradient u) := by
    rw [TauCeti.W1p.gradient_coe, TauCeti.W1p.gradient_coe]
    exact TauCeti.Sobolev1JetLp.gradient_translateLp (mu := (volume : Measure ℝ)) (p := 2) h u.1
  rw [TauCeti.coeFn_h1DerivL, hg, TauCeti.W1p.gradient_coe, hx1, hx2, Function.comp_apply,
    Function.comp_apply, ← TauCeti.W1p.gradient_coe u]
  exact hx3.symm

/-- Adjoint identity for `L²(ℝ)` translation:
`⟪f, τ_h g⟫ = ⟪τ_{-h} f, g⟫`. -/
theorem inner_translateLp_right (h : ℝ) (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ f ((volume : Measure ℝ).translateLp 2 h g) =
      inner ℝ ((volume : Measure ℝ).translateLp 2 (-h) f) g := by
  have hisom := ((volume : Measure ℝ).translateLp (F := ℝ) 2 (-h)).inner_map_map
    f ((volume : Measure ℝ).translateLp 2 h g)
  rw [← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add, neg_add_cancel,
    Measure.translateLp_zero] at hisom
  exact hisom.symm

/-- `L²(ℝ)` translation is an additive group action: `τ_{h₁} (τ_{h₂} f) = τ_{h₁ + h₂} f`. -/
theorem translateLp_add_apply (h₁ h₂ : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (volume : Measure ℝ).translateLp 2 h₁ ((volume : Measure ℝ).translateLp 2 h₂ f) =
      (volume : Measure ℝ).translateLp 2 (h₁ + h₂) f := by
  rw [Measure.translateLp_add]; rfl

/-- `H¹(ℝ)` translation is an additive group action:
`h1Translate h₁ (h1Translate h₂ u) = h1Translate (h₁ + h₂) u`. -/
theorem h1Translate_add (h₁ h₂ : ℝ) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    h1Translate h₁ (h1Translate h₂ u) = h1Translate (h₁ + h₂) u := by
  apply TauCeti.h1ValueL_injective
  rw [h1ValueL_h1Translate, h1ValueL_h1Translate, h1ValueL_h1Translate, translateLp_add_apply]

/-! ### 2. Differentiability of Smooth Test-Function Translations -/

/-- Derivative of a smooth compactly supported test function as a test function in `𝓓(⊤, ℝ)`. -/
def derivTestFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun := deriv (φ : ℝ → ℝ)
  contDiff' := (contDiff_infty_iff_deriv.mp φ.contDiff).2
  hasCompactSupport' := φ.hasCompactSupport.deriv
  tsupport_subset' := fun _ _ ↦ trivial

theorem derivTestFunction_def (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (derivTestFunction φ : ℝ → ℝ) = deriv (φ : ℝ → ℝ) := by rfl

/-- Identifying the weak derivative of `ofTestFunctionH1 φ` with
`ofTestFunctionH1 (derivTestFunction φ)`. -/
@[grind =]
theorem h1ValueL_ofTestFunctionH1_derivTestFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    TauCeti.h1ValueL (ofTestFunctionH1 (derivTestFunction φ)) =
      TauCeti.h1DerivL (ofTestFunctionH1 φ) := by
  apply Lp.ext
  exact (h1ValueL_ofTestFunctionH1_ae (derivTestFunction φ)).trans
    (h1DerivL_ofTestFunctionH1_ae φ).symm

/-- Differentiability of `y ↦ τ_y φ` in `L²(ℝ)` for `φ ∈ C_c^∞(ℝ)`. -/
theorem hasDerivAt_translateLp_ofTestFunctionH1 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ (volume : Measure ℝ).translateLp 2 y (TauCeti.h1ValueL (ofTestFunctionH1 φ)))
      ((volume : Measure ℝ).translateLp 2 t (TauCeti.h1DerivL (ofTestFunctionH1 φ))) t := by
  have h2 : ContDiff ℝ 2 (φ : ℝ → ℝ) := φ.contDiff.of_le (by norm_num)
  have h1d : ContDiff ℝ 1 (deriv (φ : ℝ → ℝ)) := (contDiff_succ_iff_deriv.mp h2).2.2
  have hc2 : Continuous (deriv (deriv (φ : ℝ → ℝ))) := h1d.continuous_deriv (by simp)
  obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport (φ : ℝ → ℝ) ⊆ closedBall 0 R := by
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
    refine ⟨max R 1, by positivity, hR.trans (closedBall_subset_closedBall (le_max_left R 1))⟩
  have h_out : ∀ z : ℝ, R < |z| → (φ : ℝ → ℝ) z = 0 ∧ deriv (φ : ℝ → ℝ) z = 0 := by
    intro z hz
    have hnot : z ∉ tsupport (φ : ℝ → ℝ) := fun hmem ↦ by
      have hb := hR_sub hmem
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      linarith
    have hvan : (φ : ℝ → ℝ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact ⟨hvan.eq_of_nhds,
      by rw [hvan.deriv_eq, show deriv (0 : ℝ → ℝ) z = 0 from deriv_const z 0]⟩
  obtain ⟨M, hM_nn, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, |deriv (deriv (φ : ℝ → ℝ)) z| ≤ M := by
    obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : ℝ) R).exists_isMaxOn
      (nonempty_closedBall.mpr hR_pos.le) hc2.abs.continuousOn
    refine ⟨|deriv (deriv (φ : ℝ → ℝ)) z₀|, abs_nonneg _, fun z ↦ ?_⟩
    by_cases hz : z ∈ closedBall (0 : ℝ) R
    · exact hz₀ hz
    · have hgt : R < |z| := by simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        not_le] using hz
      have hnot : z ∉ tsupport (φ : ℝ → ℝ) := fun hmem ↦ by
        have hb := hR_sub hmem
        rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
        linarith
      have hvan : deriv (φ : ℝ → ℝ) =ᶠ[𝓝 z] 0 := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hnot).deriv] with w hw
        simpa [deriv_const] using hw
      rw [hvan.deriv_eq, show deriv (0 : ℝ → ℝ) z = 0 from deriv_const z 0, abs_zero]
      exact abs_nonneg _
  have hderiv1 : ∀ z : ℝ, HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) z) z := fun z ↦
    (h2.differentiable (by norm_num) z).hasDerivAt
  have hderiv2 : ∀ z : ℝ, HasDerivAt (deriv (φ : ℝ → ℝ)) (deriv (deriv (φ : ℝ → ℝ)) z) z :=
    fun z ↦ (h1d.differentiable (by norm_num) z).hasDerivAt
  have h_taylor : ∀ z s : ℝ, |φ (z + s) - φ z - s * deriv (φ : ℝ → ℝ) z| ≤ M * |s| ^ 2 := by
    intro z s
    let g : ℝ → ℝ := fun r ↦ φ (z + r) - r * deriv (φ : ℝ → ℝ) z
    have hg : ∀ r : ℝ, HasDerivAt g (deriv (φ : ℝ → ℝ) (z + r) - deriv (φ : ℝ → ℝ) z) r := by
      intro r
      have hcomp := (hderiv1 (z + r)).comp r ((hasDerivAt_id r).const_add z)
      simp only [mul_one] at hcomp
      convert hcomp.sub ((hasDerivAt_id r).mul_const (deriv (φ : ℝ → ℝ) z)) using 1
      · ext y; simp [g]
      · simp
    have hbound : ∀ r ∈ segment ℝ 0 s,
        ‖deriv (φ : ℝ → ℝ) (z + r) - deriv (φ : ℝ → ℝ) z‖ ≤ M * |s| := by
      intro r hr
      have hdr : ‖deriv (φ : ℝ → ℝ) (z + r) - deriv (φ : ℝ → ℝ) z‖ ≤ M * ‖(z + r) - z‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ (hderiv2 w).differentiableAt)
          (fun w _ ↦ by simpa only [(hderiv2 w).deriv, Real.norm_eq_abs] using hM w)
          convex_univ (mem_univ _) (mem_univ _)
      have hrs : |r| ≤ |s| := by
        rw [segment_eq_image] at hr
        obtain ⟨θ, hθ, rfl⟩ := hr
        simp only [smul_eq_mul, mul_zero, zero_add, abs_mul, abs_of_nonneg hθ.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
      calc ‖deriv (φ : ℝ → ℝ) (z + r) - deriv (φ : ℝ → ℝ) z‖ ≤ M * ‖(z + r) - z‖ := hdr
        _ = M * |r| := by simp [Real.norm_eq_abs]
        _ ≤ M * |s| := mul_le_mul_of_nonneg_left hrs hM_nn
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun r _ ↦ (hg r).differentiableAt) (fun r hr ↦ by rw [(hg r).deriv]; exact hbound r hr)
      (convex_segment 0 s) (right_mem_segment ℝ 0 s) (left_mem_segment ℝ 0 s)
    simp only [g, add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at hmv
    calc |φ (z + s) - φ z - s * deriv (φ : ℝ → ℝ) z|
        = |φ z - (φ (z + s) - s * deriv (φ : ℝ → ℝ) z)| := by
            rw [← abs_neg]; congr 1; ring
      _ ≤ M * |s| ^ 2 := hmv.trans_eq (by rw [zero_sub, abs_neg]; ring)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  set C : ℝ := Real.sqrt (2 * (R + 1)) * M
  have hC_nn : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hM_nn
  set δ : ℝ := min 1 (ε / (C + 1))
  refine Metric.eventually_nhds_iff.mpr
    ⟨δ, lt_min one_pos (div_pos hε (by linarith)), fun {h} hh ↦ ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hh
  have hh1 : |h| ≤ 1 := hh.le.trans (min_le_left _ _)
  let F : ℝ → ℝ := fun x ↦ φ (x + (t + h)) - φ (x + t) - h * deriv (φ : ℝ → ℝ) (x + t)
  set D := (volume : Measure ℝ).translateLp 2 (t + h) (TauCeti.h1ValueL (ofTestFunctionH1 φ)) -
    (volume : Measure ℝ).translateLp 2 t (TauCeti.h1ValueL (ofTestFunctionH1 φ)) -
    h • (volume : Measure ℝ).translateLp 2 t (TauCeti.h1DerivL (ofTestFunctionH1 φ))
  have hF_ae : (D : ℝ → ℝ) =ᵐ[volume] F := by
    have hq1 : Tendsto (· + (t + h)) (ae (volume : Measure ℝ)) (ae (volume : Measure ℝ)) :=
      (measurePreserving_add_right (volume : Measure ℝ)
        (t + h)).quasiMeasurePreserving.tendsto_ae
    have hq2 : Tendsto (· + t) (ae (volume : Measure ℝ)) (ae (volume : Measure ℝ)) :=
      (measurePreserving_add_right (volume : Measure ℝ) t).quasiMeasurePreserving.tendsto_ae
    filter_upwards [Lp.coeFn_sub
        ((volume : Measure ℝ).translateLp 2 (t + h) (TauCeti.h1ValueL (ofTestFunctionH1 φ)) -
          (volume : Measure ℝ).translateLp 2 t (TauCeti.h1ValueL (ofTestFunctionH1 φ)))
        (h • (volume : Measure ℝ).translateLp 2 t (TauCeti.h1DerivL (ofTestFunctionH1 φ))),
      Lp.coeFn_sub
        ((volume : Measure ℝ).translateLp 2 (t + h) (TauCeti.h1ValueL (ofTestFunctionH1 φ)))
        ((volume : Measure ℝ).translateLp 2 t (TauCeti.h1ValueL (ofTestFunctionH1 φ))),
      Lp.coeFn_smul h
        ((volume : Measure ℝ).translateLp 2 t (TauCeti.h1DerivL (ofTestFunctionH1 φ))),
      Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) (t + h)
        (TauCeti.h1ValueL (ofTestFunctionH1 φ)),
      Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) t
        (TauCeti.h1ValueL (ofTestFunctionH1 φ)),
      Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) t
        (TauCeti.h1DerivL (ofTestFunctionH1 φ)),
      hq1.eventually (h1ValueL_ofTestFunctionH1_ae φ),
      hq2.eventually (h1ValueL_ofTestFunctionH1_ae φ),
      hq2.eventually (h1DerivL_ofTestFunctionH1_ae φ)]
      with x hs1 hs2 hsm ht1 ht2 htd hv1 hv2 hd2
    dsimp only [D]
    rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, ht1, ht2, htd]
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) hv1 hv2) (congrArg (h * ·) hd2)
  set S : Set ℝ := closedBall (-t) (R + 1)
  have hF_bound : ∀ x : ℝ, (F x) ^ 2 ≤ S.indicator (fun _ ↦ (M * |h| ^ 2) ^ 2) x := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have h2 := h_taylor (x + t) h
      rw [show x + t + h = x + (t + h) by ring] at h2
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h2
    · rw [Set.indicator_of_notMem hx]
      have hgt : R + 1 < |x + t| := by
        simpa only [S, mem_closedBall, dist_eq_norm, sub_neg_eq_add, Real.norm_eq_abs, not_le]
          using hx
      have hgt2 : R < |x + (t + h)| := by
        have := abs_sub_abs_le_abs_sub (x + t) (-h)
        rw [sub_neg_eq_add, abs_neg, add_assoc] at this
        linarith
      have h0a := h_out (x + t) (by linarith)
      have h0b := h_out (x + (t + h)) hgt2
      simp only [F, h0a.1, h0a.2, h0b.1, mul_zero, sub_self, sq, le_refl]
  have hnorm_sq : ‖D‖ ^ 2 ≤ C ^ 2 * |h| ^ 4 := by
    have hD_sq : ‖D‖ ^ 2 = ∫ x, (D x) ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
    have hle := integral_mono ((Lp.memLp D).ae_eq hF_ae).integrable_sq
      ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))) hF_bound
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real_def,
      Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hle
    have hC2 : C ^ 2 = 2 * (R + 1) * M ^ 2 := by
      dsimp only [C]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hD_sq, integral_congr_ae (hF_ae.mono fun x hx ↦ by rw [hx])]
    exact hle.trans_eq (by rw [hC2]; ring)
  have hnorm_le : ‖D‖ ≤ C * |h| ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hnorm_sq.trans_eq (by ring))
  have hCε : C * |h| ≤ ε := by
    have hlt : |h| < ε / (C + 1) := hh.trans_le (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left hlt.le hC_nn).trans
      ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
        (mul_div_cancel₀ ε (by linarith)))
  rw [Real.norm_eq_abs]
  calc ‖D‖ ≤ C * |h| ^ 2 := hnorm_le
    _ = C * |h| * |h| := by ring
    _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hCε (abs_nonneg _)

/-- Differentiability of `y ↦ τ_{-y} φ` in `L²(ℝ)` for `φ ∈ C_c^∞(ℝ)`. -/
theorem hasDerivAt_translateLp_neg_ofTestFunctionH1 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦
        (volume : Measure ℝ).translateLp 2 (-y) (TauCeti.h1ValueL (ofTestFunctionH1 φ)))
      (-((volume : Measure ℝ).translateLp 2 (-t) (TauCeti.h1DerivL (ofTestFunctionH1 φ)))) t := by
  convert (hasDerivAt_translateLp_ofTestFunctionH1 φ (-t)).scomp t (hasDerivAt_neg t) using 1
  · rfl
  · rw [neg_one_smul]

private def h1PairIsometry :
    TauCeti.W1p (volume : Measure ℝ) ⊤ 2 →ₗᵢ[ℝ]
      WithLp 2 (Lp ℝ 2 (volume : Measure ℝ) × Lp ℝ 2 (volume : Measure ℝ)) where
  toLinearMap :=
    { toFun := fun u ↦ WithLp.toLp 2 (TauCeti.h1ValueL u, TauCeti.h1DerivL u)
      map_add' := fun u₁ u₂ ↦ by apply WithLp.ofLp_injective 2; simp [map_add]
      map_smul' := fun c u ↦ by apply WithLp.ofLp_injective 2; simp [map_smul] }
  norm_map' := fun u ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    exact (TauCeti.norm_sq_h1_eq u).symm

/-- Componentwise differentiability criterion for maps into `H¹(ℝ)`. -/
theorem hasDerivAt_of_h1Pair {f : ℝ → TauCeti.W1p (volume : Measure ℝ) ⊤ 2}
    {v d : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    {f' : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {t : ℝ}
    (hf : ∀ s, TauCeti.h1ValueL (f s) = v s ∧ TauCeti.h1DerivL (f s) = d s)
    (hv : HasDerivAt v (TauCeti.h1ValueL f') t)
    (hd : HasDerivAt d (TauCeti.h1DerivL f') t) :
    HasDerivAt f f' t := by
  have hdPair : HasDerivAt (fun s ↦ h1PairIsometry (f s)) (h1PairIsometry f') t := by
    have heq := (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 (volume : Measure ℝ))
      (Lp ℝ 2 (volume : Measure ℝ))).symm.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk hv hd)
    convert heq using 1
    · ext s; simp [h1PairIsometry, (hf s).1, (hf s).2]
    · rfl
  rw [hasDerivAt_iff_tendsto] at hdPair ⊢
  refine hdPair.congr' (Eventually.of_forall fun y ↦ ?_)
  simp only [← h1PairIsometry.map_sub, ← h1PairIsometry.map_smul, h1PairIsometry.norm_map]

/-- Differentiability of `y ↦ h1Translate y (ofTestFunctionH1 φ)` in `H¹(ℝ)`
for `φ ∈ C_c^∞(ℝ)`. -/
theorem hasDerivAt_h1Translate_ofTestFunctionH1 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ h1Translate y (ofTestFunctionH1 φ))
      (h1Translate t (ofTestFunctionH1 (derivTestFunction φ))) t := by
  refine hasDerivAt_of_h1Pair (fun s ↦ ⟨h1ValueL_h1Translate s _, h1DerivL_h1Translate s _⟩) ?_ ?_
  · rw [h1ValueL_h1Translate, h1ValueL_ofTestFunctionH1_derivTestFunction]
    exact hasDerivAt_translateLp_ofTestFunctionH1 φ t
  · rw [h1DerivL_h1Translate, ← h1ValueL_ofTestFunctionH1_derivTestFunction]
    exact hasDerivAt_translateLp_ofTestFunctionH1 (derivTestFunction φ) t

/-- Differentiability of `y ↦ h1Translate (-y) (ofTestFunctionH1 φ)` in `H¹(ℝ)`
for `φ ∈ C_c^∞(ℝ)`. -/
theorem hasDerivAt_h1Translate_neg_ofTestFunctionH1 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ h1Translate (-y) (ofTestFunctionH1 φ))
      (-(h1Translate (-t) (ofTestFunctionH1 (derivTestFunction φ)))) t := by
  convert (hasDerivAt_h1Translate_ofTestFunctionH1 φ (-t)).scomp t (hasDerivAt_neg t) using 1
  · rfl
  · rw [neg_one_smul]


end Papers.arxiv_2302_08114
