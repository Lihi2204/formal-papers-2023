/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar F. Bandtlow, Wolfram Just, Julia
   Slipantschuk, "EDMD for expanding circle maps and their complex perturbations",
   arXiv:2308.01467, https://arxiv.org/abs/2308.01467, DOI:
   https://doi.org/10.1016/j.acha.2024.101690. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AnnulusHardy.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Expanding Circle Maps and Holomorphically Expansive Annulus Maps

This module formalizes the dynamical hypotheses from Sections 1 and 2 of
Bandtlow--Just--Slipantschuk (*EDMD for expanding circle maps and their complex perturbations*,
`arXiv:2308.01467`):

1. **Analytic expanding circle maps (`IsExpandingCircleMap`)**:
   circle-preserving maps analytic on a symmetric open annulus `Complex.openAnnulus r r⁻¹`
   (`0 < r < 1`) with `1 < ‖deriv τ z‖` on `Metric.sphere (0 : ℂ) 1`, together with attainment and
   bounds for `circleDerivModMin` ($\tau'_{\mathrm{min}}$) and `circleDerivModMax`
   ($\tau'_{\mathrm{max}}$).
2. **Angular derivative, orientation dichotomy, and real lifts**:
   `circleAngularDeriv τ z = (z * deriv τ z / τ z).re` is real-valued on the unit circle with
   `|circleAngularDeriv τ z| = ‖deriv τ z‖ > 1`, yielding the dichotomy
   `IsOrientationPreservingCircleMap τ ∨ IsOrientationReversingCircleMap τ` and a global
   differentiable real lift `f : ℝ → ℝ` with `τ (exp (t * I)) = exp (f t * I)`.
3. **Holomorphically expansive annulus maps (`IsHolomorphicallyExpansive`)**:
   maps analytic on `Complex.closedAnnulus r₁ r₁⁻¹` (`0 < r₃ < r₂ < r₁ < 1`) satisfying either
   the orientation-preserving (`IsHolomorphicallyExpansiveOp`) or orientation-reversing
   (`IsHolomorphicallyExpansiveRev`) boundary-modulus separation, its interior-nonvanishing
   refinement `IsNonvanishingHolomorphicallyExpansive`, the supremum/infimum criterion
   `isHolomorphicallyExpansive_of_sup_inf`, and the complex-expansivity lemma
   `exists_radii_of_isExpandingCircleMap` with asymptotic exponents $\tau'_{\mathrm{min}}$ and
   $\tau'_{\mathrm{max}}$.

## Main declarations

* `circleDerivModMin`, `circleDerivModMin_def`,
  `circleDerivModMax`, `circleDerivModMax_def`.
* `IsExpandingCircleMap`,
  `exists_mem_sphere_norm_deriv_eq_circleDerivModMin`,
  `exists_mem_sphere_norm_deriv_eq_circleDerivModMax`,
  `one_lt_circleDerivModMin`, `circleDerivModMin_le`,
  `le_circleDerivModMax`, `circleDerivModMin_le_circleDerivModMax`.
* `circleAngularDeriv`, `circleAngularDeriv_def`,
  `IsOrientationPreservingCircleMap`,
  `isOrientationPreservingCircleMap_iff`,
  `IsOrientationReversingCircleMap`,
  `isOrientationReversingCircleMap_iff`,
  `ofReal_circleAngularDeriv_eq`, `abs_circleAngularDeriv_eq_norm_deriv`,
  `one_lt_abs_circleAngularDeriv`,
  `isOrientationPreserving_or_isOrientationReversing`,
  `not_isOrientationPreserving_and_isOrientationReversing`,
  `exists_real_lift_of_isExpandingCircleMap`.
* `IsHolomorphicallyExpansive`, `IsHolomorphicallyExpansiveOp`,
  `IsHolomorphicallyExpansiveRev`, `isHolomorphicallyExpansive_iff`,
  `ne_zero_on_sphere_of_isHolomorphicallyExpansive`,
  `IsNonvanishingHolomorphicallyExpansive`, `ne_zero_on_closedAnnulus`,
  `isHolomorphicallyExpansive_of_sup_inf`.
* `exists_radii_of_isExpandingCircleMap`.
* `witness_sq`, `witness_inv_sq`.

## Source correspondence

In `mistwon_final.tex`:
* Lines 279--282, 344--346: `circleDerivModMin`, `circleDerivModMax`, `IsExpandingCircleMap`.
* Lines 375--386: `circleAngularDeriv`, `IsOrientationPreservingCircleMap`,
  `IsOrientationReversingCircleMap`, `exists_real_lift_of_isExpandingCircleMap`.
* `\label{lem:compexp}` (lines 346--463): `exists_radii_of_isExpandingCircleMap`.
* Definition (`defn`, lines 467--482): `IsHolomorphicallyExpansive`,
  `IsHolomorphicallyExpansiveOp`, `IsHolomorphicallyExpansiveRev`,
  `IsNonvanishingHolomorphicallyExpansive`.
* Remark (1) (lines 492--504): `isHolomorphicallyExpansive_of_sup_inf`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2308_01467

/-! ### 1. Circle Derivative Moduli and Analytic Expanding Circle Maps -/

/-- Minimal modulus $\tau'_{\mathrm{min}} = \inf_{|z|=1} |\tau'(z)|$ on the unit circle. -/
def circleDerivModMin (τ : ℂ → ℂ) : ℝ :=
  sInf ((fun z ↦ ‖deriv τ z‖) '' Metric.sphere (0 : ℂ) 1)

/-- Definitional formula for `circleDerivModMin`. -/
theorem circleDerivModMin_def (τ : ℂ → ℂ) :
    circleDerivModMin τ = sInf ((fun z ↦ ‖deriv τ z‖) '' Metric.sphere (0 : ℂ) 1) := rfl

/-- Maximal modulus $\tau'_{\mathrm{max}} = \sup_{|z|=1} |\tau'(z)|$ on the unit circle. -/
def circleDerivModMax (τ : ℂ → ℂ) : ℝ :=
  sSup ((fun z ↦ ‖deriv τ z‖) '' Metric.sphere (0 : ℂ) 1)

/-- Definitional formula for `circleDerivModMax`. -/
theorem circleDerivModMax_def (τ : ℂ → ℂ) :
    circleDerivModMax τ = sSup ((fun z ↦ ‖deriv τ z‖) '' Metric.sphere (0 : ℂ) 1) := rfl

/-- An analytic expanding circle map: $\tau$ maps `Metric.sphere 0 1` into itself, extends
analytically to some symmetric open annulus `Complex.openAnnulus r r⁻¹` (`0 < r < 1`), and
satisfies `1 < ‖deriv τ z‖` everywhere on the unit circle. -/
structure IsExpandingCircleMap (τ : ℂ → ℂ) : Prop where
  /-- Symmetric open annulus `openAnnulus r r⁻¹` (`0 < r < 1`) where `τ` is analytic. -/
  exists_annulus : ∃ r ∈ Set.Ioo (0 : ℝ) 1, AnalyticOnNhd ℂ τ (Complex.openAnnulus r r⁻¹)
  /-- Invariance of the unit circle `Metric.sphere 0 1` under `τ`. -/
  mapsTo_circle : Set.MapsTo τ (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1)
  /-- Strict expansion `1 < ‖deriv τ z‖` on the unit circle. -/
  one_lt_deriv_norm : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 1 < ‖deriv τ z‖

private lemma sphere_one_subset_openAnnulus {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Metric.sphere (0 : ℂ) 1 ⊆ Complex.openAnnulus r r⁻¹ :=
  Complex.sphere_subset_openAnnulus_symm hr1 ((one_lt_inv₀ hr0).mpr hr1)

private lemma exp_ofReal_mul_I_mem_sphere (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
  simp [Complex.norm_exp_ofReal_mul_I]

private lemma exp_arg_eq_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
  simpa [Circle.coe_exp] using congrArg (fun c : Circle ↦ (c : ℂ)) (Circle.exp_arg ⟨z, hz⟩)

private lemma continuousOn_deriv_sphere {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ) :
    ContinuousOn (fun z ↦ ‖deriv τ z‖) (Metric.sphere (0 : ℂ) 1) := by
  obtain ⟨r, ⟨hr0, hr1⟩, han⟩ := hτ.exists_annulus
  exact (han.deriv.continuousOn.mono (sphere_one_subset_openAnnulus hr0 hr1)).norm

private lemma unit_mem_sphere_zero_one : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp

private lemma bddBelow_circleDerivModImage (τ : ℂ → ℂ) :
    BddBelow ((fun z ↦ ‖deriv τ z‖) '' Metric.sphere (0 : ℂ) 1) :=
  ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩

private lemma bddAbove_circleDerivModImage {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ) :
    BddAbove ((fun z ↦ ‖deriv τ z‖) '' Metric.sphere (0 : ℂ) 1) :=
  ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
    (continuousOn_deriv_sphere hτ)).bddAbove

/-- Attainment of `circleDerivModMin τ` on `Metric.sphere 0 1` for expanding circle maps. -/
theorem exists_mem_sphere_norm_deriv_eq_circleDerivModMin {τ : ℂ → ℂ}
    (hτ : IsExpandingCircleMap τ) :
    ∃ z ∈ Metric.sphere (0 : ℂ) 1, ‖deriv τ z‖ = circleDerivModMin τ := by
  obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    ⟨1, unit_mem_sphere_zero_one⟩ (continuousOn_deriv_sphere hτ)
  exact ⟨z, hz, le_antisymm
    (le_csInf ⟨‖deriv τ 1‖, 1, unit_mem_sphere_zero_one, rfl⟩ fun _ ⟨_, hw, h⟩ ↦ h ▸ hmin hw)
    (csInf_le (bddBelow_circleDerivModImage τ) ⟨z, hz, rfl⟩)⟩

/-- Attainment of `circleDerivModMax τ` on `Metric.sphere 0 1` for expanding circle maps. -/
theorem exists_mem_sphere_norm_deriv_eq_circleDerivModMax {τ : ℂ → ℂ}
    (hτ : IsExpandingCircleMap τ) :
    ∃ z ∈ Metric.sphere (0 : ℂ) 1, ‖deriv τ z‖ = circleDerivModMax τ := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, unit_mem_sphere_zero_one⟩ (continuousOn_deriv_sphere hτ)
  exact ⟨z, hz, le_antisymm (le_csSup (bddAbove_circleDerivModImage hτ) ⟨z, hz, rfl⟩)
    (csSup_le ⟨‖deriv τ 1‖, 1, unit_mem_sphere_zero_one, rfl⟩ fun _ ⟨_, hw, h⟩ ↦ h ▸ hmax hw)⟩

/-- Lower bound `circleDerivModMin τ ≤ ‖deriv τ z‖` for every `z ∈ Metric.sphere 0 1`. -/
theorem circleDerivModMin_le {τ : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    circleDerivModMin τ ≤ ‖deriv τ z‖ :=
  csInf_le (bddBelow_circleDerivModImage τ) ⟨z, hz, rfl⟩

/-- Upper bound `‖deriv τ z‖ ≤ circleDerivModMax τ` for an analytic expanding circle map on
`Metric.sphere 0 1`. -/
theorem le_circleDerivModMax {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : ‖deriv τ z‖ ≤ circleDerivModMax τ :=
  le_csSup (bddAbove_circleDerivModImage hτ) ⟨z, hz, rfl⟩

/-- Strict expansion `1 < circleDerivModMin τ` for an analytic expanding circle map. -/
theorem one_lt_circleDerivModMin {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ) :
    1 < circleDerivModMin τ := by
  obtain ⟨z, hz, hmin⟩ := exists_mem_sphere_norm_deriv_eq_circleDerivModMin hτ
  exact hmin ▸ hτ.one_lt_deriv_norm z hz

/-- Ordering `circleDerivModMin τ ≤ circleDerivModMax τ` for an analytic expanding circle map. -/
theorem circleDerivModMin_le_circleDerivModMax {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ) :
    circleDerivModMin τ ≤ circleDerivModMax τ :=
  (circleDerivModMin_le unit_mem_sphere_zero_one).trans
    (le_circleDerivModMax hτ unit_mem_sphere_zero_one)

/-! ### 2. Angular Derivative, Orientation Dichotomy, and Real Circle Lift -/

/-- The angular derivative `Re (z * deriv τ z / τ z)` along the unit circle. -/
def circleAngularDeriv (τ : ℂ → ℂ) (z : ℂ) : ℝ := (z * deriv τ z / τ z).re

/-- Definitional formula for `circleAngularDeriv`. -/
theorem circleAngularDeriv_def (τ : ℂ → ℂ) (z : ℂ) :
    circleAngularDeriv τ z = (z * deriv τ z / τ z).re := rfl

/-- Orientation-preserving circle map: `0 < circleAngularDeriv τ z` on `Metric.sphere 0 1`. -/
def IsOrientationPreservingCircleMap (τ : ℂ → ℂ) : Prop :=
  ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < circleAngularDeriv τ z

/-- Equivalence unfolding `IsOrientationPreservingCircleMap`. -/
theorem isOrientationPreservingCircleMap_iff (τ : ℂ → ℂ) :
    IsOrientationPreservingCircleMap τ ↔
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < circleAngularDeriv τ z := Iff.rfl

/-- Orientation-reversing circle map: `circleAngularDeriv τ z < 0` on `Metric.sphere 0 1`. -/
def IsOrientationReversingCircleMap (τ : ℂ → ℂ) : Prop :=
  ∀ z ∈ Metric.sphere (0 : ℂ) 1, circleAngularDeriv τ z < 0

/-- Equivalence unfolding `IsOrientationReversingCircleMap`. -/
theorem isOrientationReversingCircleMap_iff (τ : ℂ → ℂ) :
    IsOrientationReversingCircleMap τ ↔
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, circleAngularDeriv τ z < 0 := Iff.rfl

private lemma hasDerivAt_norm_sq_complex {F : ℝ → ℂ} {F' : ℂ} {t : ℝ}
    (hF : HasDerivAt F F' t) :
    HasDerivAt (fun x ↦ ‖F x‖ ^ 2) (2 * ((F t).re * F'.re + (F t).im * F'.im)) t := by
  have hre : HasDerivAt (fun x ↦ (F x).re) F'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hF
  have him : HasDerivAt (fun x ↦ (F x).im) F'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hF
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private lemma hasDerivAt_exp_ofReal_mul_I (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
  simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp

private lemma ofReal_circleAngularDeriv_eq_of_analytic
    {τ : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (han : AnalyticOnNhd ℂ τ (Complex.openAnnulus r r⁻¹))
    (hmaps : Set.MapsTo τ (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ((circleAngularDeriv τ z : ℝ) : ℂ) = z * deriv τ z / τ z := by
  have hzt := exp_arg_eq_of_mem_sphere hz
  let γ : ℝ → ℂ := fun x ↦ τ (Complex.exp ((x : ℂ) * Complex.I))
  have hγ_deriv : HasDerivAt γ (Complex.I * z * deriv τ z) (Complex.arg z) := by
    have hmem := sphere_one_subset_openAnnulus hr0 hr1 (exp_ofReal_mul_I_mem_sphere (Complex.arg z))
    simpa only [γ, Function.comp_def, smul_eq_mul, hzt] using
      (han _ hmem).differentiableAt.hasDerivAt.scomp (Complex.arg z)
        (hasDerivAt_exp_ofReal_mul_I (Complex.arg z))
  have hns : (fun x : ℝ ↦ ‖γ x‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext x; simp [γ, mem_sphere_zero_iff_norm.mp (hmaps (exp_ofReal_mul_I_mem_sphere x))]
  have hzero :=
    (hasDerivAt_norm_sq_complex hγ_deriv).unique (hns ▸ hasDerivAt_const (Complex.arg z) (1 : ℝ))
  have hdot : (Complex.I * z * deriv τ z).re * (γ (Complex.arg z)).re +
      (Complex.I * z * deriv τ z).im * (γ (Complex.arg z)).im = 0 := by linarith
  have him_zero : (z * deriv τ z / τ z).im = 0 := by
    simpa [Complex.mul_re] using (by
      rw [show Complex.I * (z * deriv τ z / τ z) = (Complex.I * z * deriv τ z) / γ (Complex.arg z)
        by simp only [γ, hzt]; ring, Complex.div_re, ← add_div, hdot, zero_div] :
      (Complex.I * (z * deriv τ z / τ z)).re = 0)
  apply Complex.ext <;> simp [circleAngularDeriv_def, him_zero]

/-- On the unit circle, `z * deriv τ z / τ z` equals `(circleAngularDeriv τ z : ℂ)`. -/
theorem ofReal_circleAngularDeriv_eq {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ((circleAngularDeriv τ z : ℝ) : ℂ) = z * deriv τ z / τ z := by
  obtain ⟨r, ⟨hr0, hr1⟩, han⟩ := hτ.exists_annulus
  exact ofReal_circleAngularDeriv_eq_of_analytic hr0 hr1 han hτ.mapsTo_circle hz

/-- On the unit circle, `|circleAngularDeriv τ z| = ‖deriv τ z‖`. -/
theorem abs_circleAngularDeriv_eq_norm_deriv {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    |circleAngularDeriv τ z| = ‖deriv τ z‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_circleAngularDeriv_eq hτ hz, norm_div,
    norm_mul, mem_sphere_zero_iff_norm.mp hz, mem_sphere_zero_iff_norm.mp (hτ.mapsTo_circle hz),
    one_mul, div_one]

/-- On the unit circle, an analytic expanding circle map satisfies `1 < |circleAngularDeriv τ z|`.
-/
theorem one_lt_abs_circleAngularDeriv {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : 1 < |circleAngularDeriv τ z| :=
  (abs_circleAngularDeriv_eq_norm_deriv hτ hz).symm ▸ hτ.one_lt_deriv_norm z hz

private lemma continuous_circleAngularDeriv_exp {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ) :
    Continuous (fun t : ℝ ↦ circleAngularDeriv τ (Complex.exp ((t : ℂ) * Complex.I))) := by
  obtain ⟨r, ⟨hr0, hr1⟩, han⟩ := hτ.exists_annulus
  have hce : Continuous (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) := by fun_prop
  have hm : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) ∈ Complex.openAnnulus r r⁻¹ := fun t ↦
    sphere_one_subset_openAnnulus hr0 hr1 (exp_ofReal_mul_I_mem_sphere t)
  exact Complex.continuous_re.comp
    ((hce.mul (han.deriv.continuousOn.comp_continuous hce hm)).div
      (han.continuousOn.comp_continuous hce hm) fun t ↦ norm_pos_iff.mp (by
        linarith [mem_sphere_zero_iff_norm.mp (hτ.mapsTo_circle (exp_ofReal_mul_I_mem_sphere t))]))

/-- Every analytic expanding circle map is either orientation-preserving or orientation-reversing.
-/
theorem isOrientationPreserving_or_isOrientationReversing {τ : ℂ → ℂ}
    (hτ : IsExpandingCircleMap τ) :
    IsOrientationPreservingCircleMap τ ∨ IsOrientationReversingCircleMap τ := by
  let φ : ℝ → ℝ := fun t ↦ circleAngularDeriv τ (Complex.exp ((t : ℂ) * Complex.I))
  have hcont := continuous_circleAngularDeriv_exp hτ
  have hne0 : ∀ t : ℝ, φ t ≠ 0 := fun t h0 ↦ by
    have hgt := one_lt_abs_circleAngularDeriv hτ (exp_ofReal_mul_I_mem_sphere t)
    have h0' : circleAngularDeriv τ (Complex.exp ((t : ℂ) * Complex.I)) = 0 := h0
    rw [h0', abs_zero] at hgt; linarith
  have same_sign : ∀ t : ℝ, (0 < φ 0 → 0 < φ t) ∧ (φ 0 < 0 → φ t < 0) := fun t ↦
    ⟨fun h0 ↦ by_contra fun ht ↦ by
      obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hcont.continuousOn (a := t) (b := 0)
        (Set.mem_uIcc.mpr (Or.inl ⟨not_lt.mp ht, h0.le⟩))
      exact hne0 s hs,
     fun h0 ↦ by_contra fun ht ↦ by
      obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hcont.continuousOn (a := 0) (b := t)
        (Set.mem_uIcc.mpr (Or.inl ⟨h0.le, not_lt.mp ht⟩))
      exact hne0 s hs⟩
  rcases lt_trichotomy (φ 0) 0 with hneg | hzero | hpos
  · exact Or.inr fun z hz ↦ exp_arg_eq_of_mem_sphere hz ▸ (same_sign (Complex.arg z)).2 hneg
  · exact False.elim (hne0 0 hzero)
  · exact Or.inl fun z hz ↦ exp_arg_eq_of_mem_sphere hz ▸ (same_sign (Complex.arg z)).1 hpos

/-- No map can be both orientation-preserving and orientation-reversing on the unit circle. -/
theorem not_isOrientationPreserving_and_isOrientationReversing (τ : ℂ → ℂ) :
    ¬ (IsOrientationPreservingCircleMap τ ∧ IsOrientationReversingCircleMap τ) := by
  rintro ⟨hop, hor⟩; linarith [hop 1 unit_mem_sphere_zero_one, hor 1 unit_mem_sphere_zero_one]

/-- Existence of a differentiable real angular lift `f : ℝ → ℝ` for any analytic expanding circle
map `τ`, satisfying `f'(t) = circleAngularDeriv τ (exp (t * I))` and
`τ (exp (t * I)) = exp (f t * I)`. -/
theorem exists_real_lift_of_isExpandingCircleMap {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ) :
    ∃ f : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt f (circleAngularDeriv τ (Complex.exp ((t : ℂ) * Complex.I))) t) ∧
      ∀ t : ℝ, τ (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp ((f t : ℂ) * Complex.I) := by
  obtain ⟨r, ⟨hr0, hr1⟩, han⟩ := hτ.exists_annulus
  let φ : ℝ → ℝ := fun t ↦ circleAngularDeriv τ (Complex.exp ((t : ℂ) * Complex.I))
  have hcont := continuous_circleAngularDeriv_exp hτ
  let θ₀ := Complex.arg (τ 1); let f : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in (0 : ℝ)..t, φ s
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (φ t) t := fun t ↦ by
    simpa only [f, zero_add] using (intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _)
      hcont.continuousAt).const_add θ₀
  refine ⟨f, hf_deriv, fun t ↦ ?_⟩
  let g : ℝ → ℂ := fun s ↦ τ (Complex.exp ((s : ℂ) * Complex.I))
  let e : ℝ → ℂ := fun s ↦ Complex.exp (-((f s : ℂ) * Complex.I)); let h := g * e
  have hh_deriv : ∀ x : ℝ, HasDerivAt h 0 x := fun x ↦ by
    set u := Complex.exp ((x : ℂ) * Complex.I)
    have hx_sph := exp_ofReal_mul_I_mem_sphere x
    have hg_d : HasDerivAt g (Complex.I * u * deriv τ u) x := by
      simpa only [g, Function.comp_def, smul_eq_mul, u] using
        (han _ (sphere_one_subset_openAnnulus hr0 hr1 hx_sph)).differentiableAt.hasDerivAt.scomp
          x (hasDerivAt_exp_ofReal_mul_I x)
    have he_d : HasDerivAt e (-((φ x : ℂ) * Complex.I) * e x) x := by
      simpa only [e, mul_comm] using ((hf_deriv x).ofReal_comp.mul_const Complex.I).fun_neg.cexp
    have hτx_ne : τ u ≠ 0 :=
      norm_pos_iff.mp (by linarith [mem_sphere_zero_iff_norm.mp (hτ.mapsTo_circle hx_sph)])
    have hzero :
        (Complex.I * u * deriv τ u) * e x + g x * (-((φ x : ℂ) * Complex.I) * e x) = 0 := by
      change (Complex.I * u * deriv τ u) * e x + τ u * (-((φ x : ℂ) * Complex.I) * e x) = 0
      rw [show (φ x : ℂ) = u * deriv τ u / τ u from ofReal_circleAngularDeriv_eq hτ hx_sph]
      field_simp [hτx_ne]; ring
    rw [← hzero]; exact hg_d.mul he_d
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hh_deriv x).differentiableAt)
    (fun x ↦ (hh_deriv x).deriv) t 0
  have h0 : h 0 = 1 := by
    simp only [h, Pi.mul_apply, g, e, Complex.ofReal_zero, zero_mul, Complex.exp_zero, f,
      intervalIntegral.integral_same, add_zero]
    rw [← exp_arg_eq_of_mem_sphere (hτ.mapsTo_circle unit_mem_sphere_zero_one),
      ← Complex.exp_add]; simp [θ₀]
  rw [show τ (Complex.exp ((t : ℂ) * Complex.I)) = h t * Complex.exp ((f t : ℂ) * Complex.I) by
    simp only [h, Pi.mul_apply, g, e, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one], hconst.trans h0, one_mul]

/-! ### 3. Holomorphically Expansive Annulus Maps and Supremum/Infimum Criterion -/

/-- A map $\tau : \mathbb{C} \to \mathbb{C}$ is holomorphically $(r_2, r_3)$-expansive on
$A_{r_1}$ if $0 < r_3 < r_2 < r_1 < 1$, $\tau$ is analytic on `Complex.closedAnnulus r₁ r₁⁻¹`,
and $\tau$ maps the inner and outer boundary circles of $A_{r_1}$ into $(r_3, r_2)$ and
$(r_2^{-1}, r_3^{-1})$ (in either order). -/
structure IsHolomorphicallyExpansive (τ : ℂ → ℂ) (r₁ r₂ r₃ : ℝ) : Prop where
  /-- Positivity `0 < r₃`. -/
  hr₃_pos : 0 < r₃
  /-- Strict ordering `r₃ < r₂`. -/
  hr₃₂ : r₃ < r₂
  /-- Strict ordering `r₂ < r₁`. -/
  hr₂₁ : r₂ < r₁
  /-- Strict ordering `r₁ < 1`. -/
  hr₁_lt : r₁ < 1
  /-- Analyticity of `τ` on `Complex.closedAnnulus r₁ r₁⁻¹`. -/
  analyticOn : AnalyticOnNhd ℂ τ (Complex.closedAnnulus r₁ r₁⁻¹)
  /-- Boundary-modulus separation on `Metric.sphere 0 r₁` and `Metric.sphere 0 r₁⁻¹`. -/
  bounds :
    ((∀ z ∈ Metric.sphere (0 : ℂ) r₁, r₃ < ‖τ z‖ ∧ ‖τ z‖ < r₂) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹, r₂⁻¹ < ‖τ z‖ ∧ ‖τ z‖ < r₃⁻¹)) ∨
    ((∀ z ∈ Metric.sphere (0 : ℂ) r₁, r₂⁻¹ < ‖τ z‖ ∧ ‖τ z‖ < r₃⁻¹) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹, r₃ < ‖τ z‖ ∧ ‖τ z‖ < r₂))

/-- Orientation-preserving branch of `IsHolomorphicallyExpansive`. -/
structure IsHolomorphicallyExpansiveOp (τ : ℂ → ℂ) (r₁ r₂ r₃ : ℝ) : Prop where
  /-- Positivity `0 < r₃`. -/
  hr₃_pos : 0 < r₃
  /-- Strict ordering `r₃ < r₂`. -/
  hr₃₂ : r₃ < r₂
  /-- Strict ordering `r₂ < r₁`. -/
  hr₂₁ : r₂ < r₁
  /-- Strict ordering `r₁ < 1`. -/
  hr₁_lt : r₁ < 1
  /-- Analyticity of `τ` on `Complex.closedAnnulus r₁ r₁⁻¹`. -/
  analyticOn : AnalyticOnNhd ℂ τ (Complex.closedAnnulus r₁ r₁⁻¹)
  /-- Inner-circle contraction bound on `Metric.sphere 0 r₁`. -/
  inner_bounds : ∀ z ∈ Metric.sphere (0 : ℂ) r₁, r₃ < ‖τ z‖ ∧ ‖τ z‖ < r₂
  /-- Outer-circle expansion bound on `Metric.sphere 0 r₁⁻¹`. -/
  outer_bounds : ∀ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹, r₂⁻¹ < ‖τ z‖ ∧ ‖τ z‖ < r₃⁻¹

/-- Orientation-reversing branch of `IsHolomorphicallyExpansive`. -/
structure IsHolomorphicallyExpansiveRev (τ : ℂ → ℂ) (r₁ r₂ r₃ : ℝ) : Prop where
  /-- Positivity `0 < r₃`. -/
  hr₃_pos : 0 < r₃
  /-- Strict ordering `r₃ < r₂`. -/
  hr₃₂ : r₃ < r₂
  /-- Strict ordering `r₂ < r₁`. -/
  hr₂₁ : r₂ < r₁
  /-- Strict ordering `r₁ < 1`. -/
  hr₁_lt : r₁ < 1
  /-- Analyticity of `τ` on `Complex.closedAnnulus r₁ r₁⁻¹`. -/
  analyticOn : AnalyticOnNhd ℂ τ (Complex.closedAnnulus r₁ r₁⁻¹)
  /-- Inner-circle expansion bound on `Metric.sphere 0 r₁`. -/
  inner_bounds : ∀ z ∈ Metric.sphere (0 : ℂ) r₁, r₂⁻¹ < ‖τ z‖ ∧ ‖τ z‖ < r₃⁻¹
  /-- Outer-circle contraction bound on `Metric.sphere 0 r₁⁻¹`. -/
  outer_bounds : ∀ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹, r₃ < ‖τ z‖ ∧ ‖τ z‖ < r₂

/-- Equivalence splitting `IsHolomorphicallyExpansive` into its orientation-preserving and
orientation-reversing cases. -/
theorem isHolomorphicallyExpansive_iff {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ} :
    IsHolomorphicallyExpansive τ r₁ r₂ r₃ ↔
      IsHolomorphicallyExpansiveOp τ r₁ r₂ r₃ ∨ IsHolomorphicallyExpansiveRev τ r₁ r₂ r₃ :=
  ⟨fun ⟨a, b, c, d, e, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨a, b, c, d, e, h1, h2⟩)
      (fun ⟨h1, h2⟩ ↦ .inr ⟨a, b, c, d, e, h1, h2⟩),
    fun h ↦ h.elim (fun ⟨a, b, c, d, e, h1, h2⟩ ↦ ⟨a, b, c, d, e, .inl ⟨h1, h2⟩⟩)
      (fun ⟨a, b, c, d, e, h1, h2⟩ ↦ ⟨a, b, c, d, e, .inr ⟨h1, h2⟩⟩)⟩

/-- Any holomorphically expansive map is nonvanishing on both boundary circles `Metric.sphere 0 r₁`
and `Metric.sphere 0 r₁⁻¹`. -/
theorem ne_zero_on_sphere_of_isHolomorphicallyExpansive {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsHolomorphicallyExpansive τ r₁ r₂ r₃) :
    (∀ z ∈ Metric.sphere (0 : ℂ) r₁, τ z ≠ 0) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹, τ z ≠ 0) := by
  have hr₂_pos : 0 < r₂ := hτ.hr₃_pos.trans hτ.hr₃₂
  rcases hτ.bounds with ⟨hin, hout⟩ | ⟨hin, hout⟩
  · exact ⟨fun z hz ↦ norm_pos_iff.mp (hτ.hr₃_pos.trans (hin z hz).1),
      fun z hz ↦ norm_pos_iff.mp ((inv_pos.mpr hr₂_pos).trans (hout z hz).1)⟩
  · exact ⟨fun z hz ↦ norm_pos_iff.mp ((inv_pos.mpr hr₂_pos).trans (hin z hz).1),
      fun z hz ↦ norm_pos_iff.mp (hτ.hr₃_pos.trans (hout z hz).1)⟩

/-- Holomorphically $(r_2, r_3)$-expansive map on $A_{r_1}$ that is additionally nonvanishing on
the open annulus `Complex.openAnnulus r₁ r₁⁻¹`. -/
structure IsNonvanishingHolomorphicallyExpansive (τ : ℂ → ℂ) (r₁ r₂ r₃ : ℝ) : Prop where
  /-- Underlying holomorphically expansive condition on `closedAnnulus r₁ r₁⁻¹`. -/
  expansive : IsHolomorphicallyExpansive τ r₁ r₂ r₃
  /-- Nonvanishing on the open annulus `openAnnulus r₁ r₁⁻¹`. -/
  ne_zero_on : ∀ z ∈ Complex.openAnnulus r₁ r₁⁻¹, τ z ≠ 0

/-- Any `IsNonvanishingHolomorphicallyExpansive` map is nonvanishing on the entire closed annulus
`Complex.closedAnnulus r₁ r₁⁻¹`. -/
theorem ne_zero_on_closedAnnulus {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) :
    ∀ z ∈ Complex.closedAnnulus r₁ r₁⁻¹, τ z ≠ 0 := by
  intro z hz; rw [Complex.mem_closedAnnulus] at hz
  obtain ⟨hs1, hs2⟩ := ne_zero_on_sphere_of_isHolomorphicallyExpansive hτ.expansive
  rcases eq_or_lt_of_le hz.1 with h1 | h1
  · exact hs1 z (by simpa [Metric.mem_sphere, dist_zero_right] using h1.symm)
  · exact (eq_or_lt_of_le hz.2).elim
      (fun h2 ↦ hs2 z (by simpa [Metric.mem_sphere, dist_zero_right] using h2))
      (fun h2 ↦ hτ.ne_zero_on z (Complex.mem_openAnnulus.mpr ⟨h1, h2⟩))

private lemma sphere_norm_bounds_of_analytic {τ : ℂ → ℂ} {r₁ R : ℝ}
    (hR_pos : 0 < R) (hR_mem : R ∈ Set.Icc r₁ r₁⁻¹)
    (hτ : AnalyticOnNhd ℂ τ (Complex.closedAnnulus r₁ r₁⁻¹))
    (hne : ∀ z ∈ Metric.sphere (0 : ℂ) R, τ z ≠ 0) :
    0 < sInf ((fun z ↦ ‖τ z‖) '' Metric.sphere (0 : ℂ) R) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) R,
        sInf ((fun z ↦ ‖τ z‖) '' Metric.sphere (0 : ℂ) R) ≤ ‖τ z‖ ∧
        ‖τ z‖ ≤ sSup ((fun z ↦ ‖τ z‖) '' Metric.sphere (0 : ℂ) R)) := by
  have hcont := (hτ.continuousOn.mono fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    exact Complex.mem_closedAnnulus.mpr ⟨hz.symm ▸ hR_mem.1, hz.symm ▸ hR_mem.2⟩).norm
  have hzR : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by simp [abs_of_pos hR_pos]
  obtain ⟨zmin, hzmin, hmin⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMinOn ⟨(R : ℂ), hzR⟩ hcont
  have hlo : BddBelow ((fun z ↦ ‖τ z‖) '' Metric.sphere (0 : ℂ) R) :=
    ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩
  have hhi : BddAbove ((fun z ↦ ‖τ z‖) '' Metric.sphere (0 : ℂ) R) :=
    ((isCompact_sphere (0 : ℂ) R).image_of_continuousOn hcont).bddAbove
  have hsInf_eq : sInf ((fun z ↦ ‖τ z‖) '' Metric.sphere (0 : ℂ) R) = ‖τ zmin‖ := le_antisymm
    (csInf_le hlo ⟨zmin, hzmin, rfl⟩)
    (le_csInf ⟨‖τ (R : ℂ)‖, (R : ℂ), hzR, rfl⟩ fun _ ⟨w, hw, h⟩ ↦ h ▸ hmin hw)
  exact ⟨hsInf_eq.symm ▸ norm_pos_iff.mpr (hne zmin hzmin),
    fun z hz ↦ ⟨csInf_le hlo ⟨z, hz, rfl⟩, le_csSup hhi ⟨z, hz, rfl⟩⟩⟩

private lemma exists_radii_from_sphere_sup_inf {r₁ I_a S_a I_b S_b : ℝ}
    (hr₁_pos : 0 < r₁) (hI_a_pos : 0 < I_a)
    (hS_a_lt : S_a < r₁) (hr₁_inv_lt : r₁⁻¹ < I_b) (hI_b_le : I_b ≤ S_b) :
    ∃ r₂ r₃ : ℝ,
      0 < r₃ ∧ r₃ < r₂ ∧ r₂ < r₁ ∧ (S_a < r₂ ∧ r₃ < I_a) ∧ (r₂⁻¹ < I_b ∧ S_b < r₃⁻¹) := by
  have hI_b_pos := (inv_pos.mpr hr₁_pos).trans hr₁_inv_lt
  have hI_b_inv : I_b⁻¹ < r₁ := by
    simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hr₁_pos) hr₁_inv_lt
  let r₂ := (max S_a I_b⁻¹ + r₁) / 2
  have hr₂_gt : max S_a I_b⁻¹ < r₂ := by dsimp only [r₂]; linarith [max_lt hS_a_lt hI_b_inv]
  have hr₂_lt : r₂ < r₁ := by dsimp only [r₂]; linarith [max_lt hS_a_lt hI_b_inv]
  have hm_pos : 0 < min I_a (min r₂ S_b⁻¹) := lt_min hI_a_pos (lt_min ((inv_pos.mpr hI_b_pos).trans
    ((le_max_right S_a I_b⁻¹).trans_lt hr₂_gt)) (inv_pos.mpr (hI_b_pos.trans_le hI_b_le)))
  let r₃ := min I_a (min r₂ S_b⁻¹) / 2
  have hr₃_pos : 0 < r₃ := half_pos hm_pos
  have hr₃_lt : r₃ < min I_a (min r₂ S_b⁻¹) := half_lt_self hm_pos
  exact ⟨r₂, r₃, hr₃_pos, hr₃_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)), hr₂_lt,
    ⟨(le_max_left _ _).trans_lt hr₂_gt, hr₃_lt.trans_le (min_le_left _ _)⟩,
    ⟨by simpa [inv_inv] using
        inv_strictAnti₀ (inv_pos.mpr hI_b_pos) ((le_max_right S_a I_b⁻¹).trans_lt hr₂_gt),
     by simpa [inv_inv] using
        inv_strictAnti₀ hr₃_pos (hr₃_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩

/-- Supremum/infimum sufficiency criterion for holomorphic expansivity on $A_{r_1}$. -/
theorem isHolomorphicallyExpansive_of_sup_inf {τ : ℂ → ℂ} {r₁ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < 1)
    (hτ : AnalyticOnNhd ℂ τ (Complex.closedAnnulus r₁ r₁⁻¹))
    (hne₁ : ∀ z ∈ Metric.sphere (0 : ℂ) r₁, τ z ≠ 0)
    (hne₂ : ∀ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹, τ z ≠ 0)
    (hbound :
      (sSup ((fun z ↦ ‖τ z‖) '' Metric.sphere (0 : ℂ) r₁) < r₁ ∧
        r₁⁻¹ < sInf ((fun z ↦ ‖τ z‖) '' Metric.sphere (0 : ℂ) r₁⁻¹)) ∨
      (sSup ((fun z ↦ ‖τ z‖) '' Metric.sphere (0 : ℂ) r₁⁻¹) < r₁ ∧
        r₁⁻¹ < sInf ((fun z ↦ ‖τ z‖) '' Metric.sphere (0 : ℂ) r₁))) :
    ∃ r₂ r₃ : ℝ, IsHolomorphicallyExpansive τ r₁ r₂ r₃ := by
  have hr₁_le : r₁ ≤ r₁⁻¹ := hr₁_lt.le.trans ((one_lt_inv₀ hr₁_pos).mpr hr₁_lt).le
  obtain ⟨hI₁, hbd₁⟩ := sphere_norm_bounds_of_analytic hr₁_pos ⟨le_rfl, hr₁_le⟩ hτ hne₁
  obtain ⟨hI₂, hbd₂⟩ :=
    sphere_norm_bounds_of_analytic (inv_pos.mpr hr₁_pos) ⟨hr₁_le, le_rfl⟩ hτ hne₂
  have hle₁ := let h := hbd₁ (r₁ : ℂ) (by simp [hr₁_pos.le]); h.1.trans h.2
  have hle₂ := let h := hbd₂ (r₁⁻¹ : ℂ) (by simp [hr₁_pos.le]); h.1.trans h.2
  rcases hbound with ⟨hS₁, hI₂'⟩ | ⟨hS₂, hI₁'⟩
  · obtain ⟨r₂, r₃, hr₃, hr₃₂, hr₂₁, ⟨hS₁', hr₃'⟩, ⟨hr₂', hS₂'⟩⟩ :=
      exists_radii_from_sphere_sup_inf hr₁_pos hI₁ hS₁ hI₂' hle₂
    exact ⟨r₂, r₃, hr₃, hr₃₂, hr₂₁, hr₁_lt, hτ, Or.inl ⟨fun z hz ↦ ⟨hr₃'.trans_le (hbd₁ z hz).1,
      (hbd₁ z hz).2.trans_lt hS₁'⟩, fun z hz ↦ ⟨hr₂'.trans_le (hbd₂ z hz).1,
        (hbd₂ z hz).2.trans_lt hS₂'⟩⟩⟩
  · obtain ⟨r₂, r₃, hr₃, hr₃₂, hr₂₁, ⟨hS₂', hr₃'⟩, ⟨hr₂', hS₁'⟩⟩ :=
      exists_radii_from_sphere_sup_inf hr₁_pos hI₂ hS₂ hI₁' hle₁
    exact ⟨r₂, r₃, hr₃, hr₃₂, hr₂₁, hr₁_lt, hτ, Or.inr ⟨fun z hz ↦ ⟨hr₂'.trans_le (hbd₁ z hz).1,
      (hbd₁ z hz).2.trans_lt hS₁'⟩, fun z hz ↦ ⟨hr₃'.trans_le (hbd₂ z hz).1,
        (hbd₂ z hz).2.trans_lt hS₂'⟩⟩⟩

/-! ### 4. Complex Expansivity of Analytic Expanding Circle Maps -/

private lemma closedAnnulus_subset_openAnnulus_symm {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    Complex.closedAnnulus r₂ r₂⁻¹ ⊆ Complex.openAnnulus r₁ r₁⁻¹ := fun _ hz ↦ by
  rw [Complex.mem_closedAnnulus] at hz
  exact Complex.mem_openAnnulus.mpr ⟨h12.trans_le hz.1, hz.2.trans_lt (inv_strictAnti₀ hr₁ h12)⟩

private lemma exists_openAnnulus_analytic_ne_zero {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ) :
    ∃ r_a ∈ Set.Ioo (0 : ℝ) 1,
      AnalyticOnNhd ℂ τ (Complex.openAnnulus r_a r_a⁻¹) ∧
      ∀ z ∈ Complex.openAnnulus r_a r_a⁻¹, τ z ≠ 0 := by
  obtain ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, han₀⟩ := hτ.exists_annulus
  let U := {z ∈ Complex.openAnnulus r₀ r₀⁻¹ | τ z ≠ 0}
  have hU_open : IsOpen U := ContinuousOn.isOpen_inter_preimage
    han₀.continuousOn (Complex.isOpen_openAnnulus r₀ r₀⁻¹) isOpen_ne
  obtain ⟨δ, hδ_pos, hthick⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    hU_open fun z hz ↦ ⟨sphere_one_subset_openAnnulus hr₀_pos hr₀_lt hz,
      norm_pos_iff.mp (by linarith [mem_sphere_zero_iff_norm.mp (hτ.mapsTo_circle hz)])⟩
  let ε := min (δ / 4) (1 / 4); have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_lt : ε ≤ 1 / 4 := min_le_right _ _; let r_a := max r₀ (1 - ε)
  have hsub_ann : Complex.openAnnulus r_a r_a⁻¹ ⊆ U := fun z hz ↦ by
    rw [Complex.mem_openAnnulus] at hz
    have h1ε : 0 < 1 - ε := by linarith
    have hz1 : 1 - ε < ‖z‖ := (le_max_right r₀ (1 - ε)).trans_lt hz.1
    have hz2 : ‖z‖ < (1 - ε)⁻¹ := hz.2.trans_le (inv_anti₀ h1ε (le_max_right r₀ (1 - ε)))
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
    let w : ℂ := ((‖z‖ : ℂ)⁻¹) * z
    have hw_sph : w ∈ Metric.sphere (0 : ℂ) 1 := by
      simp [w, Complex.norm_real, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
    refine hthick (Metric.mem_thickening_iff.mpr ⟨w, hw_sph, ?_⟩)
    rw [dist_eq_norm, show z - w = ((‖z‖ - 1 : ℝ) : ℂ) * w by
      simp only [w, Complex.ofReal_sub, Complex.ofReal_one]
      field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)], norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hw_sph, mul_one, abs_lt]
    have hinv : (1 - ε)⁻¹ - 1 < 2 * ε := by
      rw [inv_eq_one_div, div_sub_one h1ε.ne', div_lt_iff₀ h1ε]; nlinarith
    exact ⟨by linarith [min_le_left (δ / 4) (1 / 4)], by linarith [min_le_left (δ / 4) (1 / 4)]⟩
  exact ⟨r_a, ⟨lt_max_of_lt_left hr₀_pos, max_lt hr₀_lt (by linarith)⟩,
    han₀.mono fun z hz ↦ (hsub_ann hz).1, fun z hz ↦ (hsub_ann hz).2⟩

private lemma hasDerivAt_log_norm_comp {F : ℝ → ℂ} {F' : ℂ} {t : ℝ}
    (hF : HasDerivAt F F' t) (hFt : F t ≠ 0) :
    HasDerivAt (fun x ↦ Real.log ‖F x‖) ((F' / F t).re) t := by
  have hns : ‖F t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hFt)
  refine ((((Real.hasDerivAt_log hns).comp t (hasDerivAt_norm_sq_complex hF)).const_mul
    (2⁻¹ : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_def]; rw [Real.log_pow]; push_cast; ring
  · rw [Complex.div_re, ← Complex.normSq_eq_norm_sq]; ring

private lemma radial_log_norm_taylor_bound {τ : ℂ → ℂ} {r_a r_b : ℝ}
    (hr_a_pos : 0 < r_a) (hr_ab : r_a < r_b) (hr_b_lt : r_b < 1)
    (han : AnalyticOnNhd ℂ τ (Complex.openAnnulus r_a r_a⁻¹))
    (hmaps : Set.MapsTo τ (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1))
    (hne : ∀ z ∈ Complex.openAnnulus r_a r_a⁻¹, τ z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Metric.sphere (0 : ℂ) 1, ∀ ρ ∈ Set.Icc r_b r_b⁻¹,
        |-Real.log ‖τ ((ρ : ℂ) * u)‖ - (1 - ρ) * circleAngularDeriv τ u| ≤ C * (1 - ρ) ^ 2 := by
  have hr_b_pos := hr_a_pos.trans hr_ab
  have hsub_cl := closedAnnulus_subset_openAnnulus_symm hr_a_pos hr_ab
  let g : ℂ → ℂ := fun z ↦ z * deriv τ z / τ z
  have hg_an : AnalyticOnNhd ℂ g (Complex.openAnnulus r_a r_a⁻¹) :=
    (analyticOnNhd_id.mul han.deriv).div han hne
  have h1_Icc : (1 : ℝ) ∈ Set.Icc r_b r_b⁻¹ :=
    ⟨hr_b_lt.le, ((one_lt_inv₀ hr_b_pos).mpr hr_b_lt).le⟩
  obtain ⟨zmax, _, hzmax⟩ := (Complex.isCompact_closedAnnulus r_b r_b⁻¹).exists_isMaxOn
    ⟨1, by rw [Complex.mem_closedAnnulus, norm_one]; exact h1_Icc⟩
    (hg_an.deriv.continuousOn.mono hsub_cl).norm
  obtain ⟨wmax, _, hwmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, unit_mem_sphere_zero_one⟩ (han.deriv.continuousOn.mono
      (sphere_one_subset_openAnnulus hr_a_pos (hr_ab.trans hr_b_lt))).norm
  let M := ‖deriv g zmax‖; let M₀ := ‖deriv τ wmax‖; let C := (M + M₀) / r_b
  refine ⟨C, div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hr_b_pos.le,
    fun u hu ρ hρ ↦ ?_⟩
  have hu1 := mem_sphere_zero_iff_norm.mp hu; have hτu1 := mem_sphere_zero_iff_norm.mp (hmaps hu)
  have hM₀_u : |circleAngularDeriv τ u| ≤ M₀ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_circleAngularDeriv_eq_of_analytic
      hr_a_pos (hr_ab.trans hr_b_lt) han hmaps hu, norm_div, norm_mul, hu1, hτu1, one_mul, div_one]
    exact hwmax hu
  have hmul_mem : ∀ s ∈ Set.Icc r_b r_b⁻¹, (s : ℂ) * u ∈ Complex.closedAnnulus r_b r_b⁻¹ :=
    fun s hs ↦ by rw [Complex.mem_closedAnnulus, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hr_b_pos.trans_le hs.1).le, hu1, mul_one]; exact hs
  have hlin : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) * u) u s := fun s ↦ by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const u
  have hg_lip : ∀ s ∈ Set.Icc r_b r_b⁻¹, ‖g ((s : ℂ) * u) - g u‖ ≤ M * |s - 1| := fun s hs ↦ by
    have hd_w : ∀ x ∈ Set.Icc r_b r_b⁻¹, HasDerivWithinAt (fun t : ℝ ↦ g ((t : ℂ) * u))
        (u * deriv g ((x : ℂ) * u)) (Set.Icc r_b r_b⁻¹) x := fun x hx ↦ by
      simpa only [Function.comp_def, smul_eq_mul] using ((hg_an _ (hsub_cl
        (hmul_mem x hx))).differentiableAt.hasDerivAt.scomp x (hlin x)).hasDerivWithinAt
    have hbd_w : ∀ x ∈ Set.Icc r_b r_b⁻¹, ‖u * deriv g ((x : ℂ) * u)‖ ≤ M :=
      fun x hx ↦ by rw [norm_mul, hu1, one_mul]; exact hzmax (hmul_mem x hx)
    simpa [Real.norm_eq_abs] using
      (convex_Icc r_b r_b⁻¹).norm_image_sub_le_of_norm_hasDerivWithin_le hd_w hbd_w h1_Icc hs
  let H : ℝ → ℝ := fun s ↦ -Real.log ‖τ ((s : ℂ) * u)‖ - (1 - s) * circleAngularDeriv τ u
  have hH_deriv : ∀ s ∈ Set.Icc r_b r_b⁻¹,
      HasDerivAt H (circleAngularDeriv τ u - s⁻¹ * (g ((s : ℂ) * u)).re) s := fun s hs ↦ by
    have hs_pos := hr_b_pos.trans_le hs.1; have hsu := hsub_cl (hmul_mem s hs)
    have hlog_s := hasDerivAt_log_norm_comp (by simpa only [Function.comp_def, smul_eq_mul] using
      (han _ hsu).differentiableAt.hasDerivAt.scomp s (hlin s)) (hne _ hsu)
    rw [show (u * deriv τ ((s : ℂ) * u) / τ ((s : ℂ) * u)).re = s⁻¹ * (g ((s : ℂ) * u)).re by
      rw [show u * deriv τ ((s : ℂ) * u) / τ ((s : ℂ) * u) = ((s⁻¹ : ℝ) : ℂ) * g ((s : ℂ) * u)
        by simp only [g, Complex.ofReal_inv]; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne'],
        Complex.re_ofReal_mul]] at hlog_s
    convert hlog_s.neg.sub (by simpa using
      ((hasDerivAt_id s).const_sub (1 : ℝ)).mul_const (circleAngularDeriv τ u)) using 1; ring
  have hH'_bd : ∀ s ∈ Set.uIcc 1 ρ,
      ‖circleAngularDeriv τ u - s⁻¹ * (g ((s : ℂ) * u)).re‖ ≤ C * |1 - ρ| := fun s hs ↦ by
    have hs_Icc := Set.uIcc_subset_Icc h1_Icc hρ hs; have hs_pos := hr_b_pos.trans_le hs_Icc.1
    have hs_sub : |s - 1| ≤ |1 - ρ| := by
      rcases le_or_gt 1 ρ with h1 | h1 <;> [rw [Set.uIcc_of_le h1] at hs;
        rw [Set.uIcc_of_ge h1.le] at hs] <;> [rw [abs_of_nonneg (by linarith [hs.1]),
        abs_of_nonpos (by linarith)]; rw [abs_of_nonpos (by linarith [hs.2]),
        abs_of_pos (by linarith)]] <;> linarith [hs.1, hs.2]
    let f' := circleAngularDeriv τ u; let d := f' - (g ((s : ℂ) * u)).re
    have hd1 : |d| ≤ ‖g ((s : ℂ) * u) - g u‖ := by
      simpa [d, f', g, circleAngularDeriv_def, Complex.sub_re, abs_sub_comm] using
        Complex.abs_re_le_norm (g ((s : ℂ) * u) - g u)
    have hd : |d| ≤ M * |s - 1| := hd1.trans (hg_lip s hs_Icc)
    have hinv_d : |1 - s⁻¹| = |s - 1| / s := by
      rw [show (1 : ℝ) - s⁻¹ = (s - 1) / s by field_simp [hs_pos.ne'], abs_div, abs_of_pos hs_pos]
    have hinv_le : s⁻¹ ≤ r_b⁻¹ := inv_anti₀ hr_b_pos hs_Icc.1
    rw [Real.norm_eq_abs, show f' - s⁻¹ * (g ((s : ℂ) * u)).re = s⁻¹ * d + (1 - s⁻¹) * f' by
      dsimp only [d, f']; ring]
    calc |s⁻¹ * d + (1 - s⁻¹) * f'| ≤ s⁻¹ * |d| + |1 - s⁻¹| * |f'| := by
          simpa only [abs_mul, abs_of_pos (inv_pos.mpr hs_pos)] using
            abs_add_le (s⁻¹ * d) ((1 - s⁻¹) * f')
      _ ≤ s⁻¹ * (M * |s - 1|) + (|s - 1| / s) * M₀ := by rw [hinv_d]; gcongr
      _ ≤ r_b⁻¹ * (M + M₀) * |1 - ρ| := by
          rw [show s⁻¹ * (M * |s - 1|) + (|s - 1| / s) * M₀ = s⁻¹ * (M + M₀) * |s - 1| by ring]
          gcongr
      _ = C * |1 - ρ| := by simp only [C, div_eq_mul_inv]; ring
  have hmvt_H := (convex_uIcc (1 : ℝ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hH_deriv s (Set.uIcc_subset_Icc h1_Icc hρ hs)).hasDerivWithinAt)
    hH'_bd Set.left_mem_uIcc Set.right_mem_uIcc
  rw [show H 1 = 0 by simp [H, hτu1], sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_sub_comm ρ 1] at hmvt_H; simpa only [mul_assoc, ← sq, sq_abs] using hmvt_H

private lemma tendsto_sub_one_div_log :
    Filter.Tendsto (fun r₁ : ℝ ↦ (r₁ - 1) / Real.log r₁) (𝓝[<] 1) (𝓝 1) := by
  have hsub_ne : Filter.Tendsto (fun r₁ : ℝ ↦ r₁ - 1) (𝓝[≠] 1) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_sub_nhds_zero_iff.mpr tendsto_id).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ hx ↦ sub_ne_zero.mpr hx⟩
  have hslope : Filter.Tendsto (fun r₁ : ℝ ↦ Real.log r₁ / (r₁ - 1)) (𝓝[≠] 1) (𝓝 1) := by
    have hc := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero.comp hsub_ne
    rw [inv_one] at hc; refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _; simp [Real.log_one, div_eq_mul_inv, mul_comm]
  have hinv := (hslope.inv₀ one_ne_zero).congr fun x ↦ by rw [inv_div]
  rw [inv_one] at hinv; exact hinv.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)

private lemma sub_lt_inv_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 1 - r < r⁻¹ - 1 := by
  rw [← sub_pos, show r⁻¹ - 1 - (1 - r) = (1 - r) ^ 2 / r by field_simp [hr0.ne']]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hr1)) hr0

private lemma sphere_bounds_of_log_remainder {τ : ℂ → ℂ}
    (hτ : IsExpandingCircleMap τ) (hop : IsOrientationPreservingCircleMap τ)
    {r_a r_b r₁ R₁ R₂ e C : ℝ}
    (hr_a_pos : 0 < r_a) (hr_ab : r_a < r_b) (hr_b_pos : 0 < r_b) (hr_b_lt : r_b < 1)
    (hr₁_gt_rb : r_b < r₁) (hr₁_lt : r₁ < 1)
    (hne : ∀ z ∈ Complex.openAnnulus r_a r_a⁻¹, τ z ≠ 0) (hC_nonneg : 0 ≤ C)
    (hC_bd : ∀ u ∈ Metric.sphere (0 : ℂ) 1, ∀ ρ ∈ Set.Icc r_b r_b⁻¹,
      |-Real.log ‖τ ((ρ : ℂ) * u)‖ - (1 - ρ) * circleAngularDeriv τ u| ≤ C * (1 - ρ) ^ 2)
    (hR_pos : 0 < R₂)
    (hR₁_eq : R₁ = Real.exp (-(1 - r₁) * (circleDerivModMin τ - e)))
    (hR₂_eq : R₂ = Real.exp (-(r₁⁻¹ - 1) * (circleDerivModMax τ + e)))
    (hmin_pos : 0 < circleDerivModMin τ - e) (hrem_bd : C * (r₁⁻¹ - 1) < e) :
    (∀ z ∈ Metric.sphere (0 : ℂ) r₁, R₂ < ‖τ z‖ ∧ ‖τ z‖ < R₁) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹, R₁⁻¹ < ‖τ z‖ ∧ ‖τ z‖ < R₂⁻¹) := by
  have hr₁_pos := hr_b_pos.trans hr₁_gt_rb; have h1mr := sub_pos.mpr hr₁_lt
  have hr₁_inv_pos : 0 < r₁⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hr₁_pos).mpr hr₁_lt)
  have hinv_gt := sub_lt_inv_sub hr₁_pos hr₁_lt
  have he_pos : 0 < e := (mul_nonneg hC_nonneg hr₁_inv_pos.le).trans_lt hrem_bd
  have hmax_pos : 0 < circleDerivModMax τ + e := by
    linarith [circleDerivModMin_le_circleDerivModMax hτ]
  have hf'_bd : ∀ u ∈ Metric.sphere (0 : ℂ) 1, circleDerivModMin τ ≤ circleAngularDeriv τ u ∧
      circleAngularDeriv τ u ≤ circleDerivModMax τ := fun u hu ↦ by
    rw [← abs_of_pos (hop u hu), abs_circleAngularDeriv_eq_norm_deriv hτ hu]
    exact ⟨circleDerivModMin_le hu, le_circleDerivModMax hτ hu⟩
  have hsphere_u : ∀ {ρ : ℝ} {z : ℂ}, 0 < ρ → z ∈ Metric.sphere (0 : ℂ) ρ →
      ∃ u ∈ Metric.sphere (0 : ℂ) 1, (ρ : ℂ) * u = z := fun {ρ z} hρ hz ↦
    ⟨((ρ : ℂ)⁻¹) * z, by rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, mem_sphere_zero_iff_norm.mp hz, inv_mul_cancel₀ hρ.ne'],
      by rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne'), one_mul]⟩
  have hr₁_Ioo : r₁ ∈ Set.Ioo r_a r_a⁻¹ :=
    ⟨hr_ab.trans hr₁_gt_rb, hr₁_lt.trans ((one_lt_inv₀ hr_a_pos).mpr (hr_ab.trans hr_b_lt))⟩
  have hr₁_inv_Ioo :=
    Complex.inv_mem_Ioo_of_mem_Ioc hr_a_pos (hr_ab.trans hr_b_lt) ⟨hr₁_Ioo.1, hr₁_lt.le⟩
  have hr₁_Icc : r₁ ∈ Set.Icc r_b r_b⁻¹ :=
    ⟨hr₁_gt_rb.le, hr₁_lt.le.trans ((one_lt_inv₀ hr_b_pos).mpr hr_b_lt).le⟩
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨u, hu, hu_eq⟩ := hsphere_u hr₁_pos hz
    have hnp := norm_pos_iff.mpr (hne z (Complex.sphere_subset_openAnnulus_symm
      hr₁_Ioo.1 hr₁_Ioo.2 hz))
    have hrem : |-Real.log ‖τ z‖ - (1 - r₁) * circleAngularDeriv τ u| < (1 - r₁) * e := by
      have hbd := hC_bd u hu r₁ hr₁_Icc
      rw [hu_eq, show C * (1 - r₁) ^ 2 = (1 - r₁) * (C * (1 - r₁)) by ring] at hbd
      exact hbd.trans_lt (mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left hinv_gt.le
        hC_nonneg).trans_lt hrem_bd) h1mr)
    rw [abs_lt] at hrem; obtain ⟨hf'_lo, hf'_hi⟩ := hf'_bd u hu; refine ⟨?_, ?_⟩
    · rw [← Real.log_lt_log_iff hR_pos hnp, hR₂_eq, Real.log_exp]
      linarith [mul_le_mul_of_nonneg_left hf'_hi h1mr.le, mul_lt_mul_of_pos_right hinv_gt hmax_pos]
    · rw [← Real.log_lt_log_iff hnp (hR₁_eq ▸ Real.exp_pos _), hR₁_eq, Real.log_exp]
      linarith [mul_le_mul_of_nonneg_left hf'_lo h1mr.le]
  · obtain ⟨u, hu, hu_eq⟩ := hsphere_u (inv_pos.mpr hr₁_pos) hz
    have hnp := norm_pos_iff.mpr (hne z (Complex.sphere_subset_openAnnulus_symm
      hr₁_inv_Ioo.1 hr₁_inv_Ioo.2 hz))
    have hrem : |-Real.log ‖τ z‖ - (1 - r₁⁻¹) * circleAngularDeriv τ u| < (r₁⁻¹ - 1) * e := by
      have hbd := hC_bd u hu r₁⁻¹ (Complex.inv_mem_Icc_of_mem_Icc hr_b_pos hr₁_Icc)
      rw [hu_eq, show (1 - r₁⁻¹) ^ 2 = (r₁⁻¹ - 1) ^ 2 by ring, show C * (r₁⁻¹ - 1) ^ 2 =
        (r₁⁻¹ - 1) * (C * (r₁⁻¹ - 1)) by ring] at hbd
      exact hbd.trans_lt (mul_lt_mul_of_pos_left hrem_bd hr₁_inv_pos)
    rw [abs_lt] at hrem; obtain ⟨hf'_lo, hf'_hi⟩ := hf'_bd u hu
    let f' := circleAngularDeriv τ u; have hneg : (1 - r₁⁻¹) * f' = -((r₁⁻¹ - 1) * f') := by ring
    refine ⟨?_, ?_⟩
    · rw [← Real.log_lt_log_iff (inv_pos.mpr (hR₁_eq ▸ Real.exp_pos _)) hnp, Real.log_inv,
        hR₁_eq, Real.log_exp]
      linarith [mul_lt_mul_of_pos_right hinv_gt hmin_pos,
        mul_le_mul_of_nonneg_left hf'_lo hr₁_inv_pos.le]
    · rw [← Real.log_lt_log_iff hnp (inv_pos.mpr hR_pos), Real.log_inv, hR₂_eq, Real.log_exp]
      linarith [mul_le_mul_of_nonneg_left hf'_hi hr₁_inv_pos.le]

private lemma exists_radii_of_isOrientationPreserving {τ : ℂ → ℂ}
    (hτ : IsExpandingCircleMap τ) (hop : IsOrientationPreservingCircleMap τ)
    {r_a : ℝ} (hr_a_pos : 0 < r_a) (hr_a_lt : r_a < 1)
    (han : AnalyticOnNhd ℂ τ (Complex.openAnnulus r_a r_a⁻¹))
    (hne : ∀ z ∈ Complex.openAnnulus r_a r_a⁻¹, τ z ≠ 0) :
    ∃ r_tilde ∈ Set.Ico r_a 1, ∃ r₂ r₃ : ℝ → ℝ,
      (∀ r₁ ∈ Set.Ioo r_tilde 1,
        0 < r₃ r₁ ∧ r₃ r₁ < r₂ r₁ ∧ r₂ r₁ < r₁ ∧ r₁ < 1 ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) r₁, r₃ r₁ < ‖τ z‖ ∧ ‖τ z‖ < r₂ r₁) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹, (r₂ r₁)⁻¹ < ‖τ z‖ ∧ ‖τ z‖ < (r₃ r₁)⁻¹)) ∧
      Filter.Tendsto (fun r₁ ↦ Real.log (r₂ r₁) / Real.log r₁) (𝓝[<] 1)
        (𝓝 (circleDerivModMin τ)) ∧
      Filter.Tendsto (fun r₁ ↦ Real.log (r₃ r₁) / Real.log r₁) (𝓝[<] 1)
        (𝓝 (circleDerivModMax τ)) := by
  let r_b := (r_a + 1) / 2; have hr_ab : r_a < r_b := by dsimp only [r_b]; linarith
  have hr_b_pos := hr_a_pos.trans hr_ab; have hr_b_lt : r_b < 1 := by dsimp only [r_b]; linarith
  obtain ⟨C, hC_nonneg, hC_bd⟩ :=
    radial_log_norm_taylor_bound hr_a_pos hr_ab hr_b_lt han hτ.mapsTo_circle hne
  let τ_min := circleDerivModMin τ; let τ_max := circleDerivModMax τ
  have hτ_min_gt : 1 < τ_min := one_lt_circleDerivModMin hτ
  have hτ_min_max : τ_min ≤ τ_max := circleDerivModMin_le_circleDerivModMax hτ
  let ε : ℝ → ℝ := fun r₁ ↦ ((τ_min - 1) / 2) * Real.sqrt |1 - r₁|
  let r₂ : ℝ → ℝ := fun r₁ ↦ Real.exp (-(1 - r₁) * (τ_min - ε r₁))
  let r₃ : ℝ → ℝ := fun r₁ ↦ Real.exp (-(r₁⁻¹ - 1) * (τ_max + ε r₁))
  let L := (τ_min + 1) / 2; have hL_gt : 1 < L := by dsimp only [L]; linarith
  let δ_sq := ((τ_min - 1) * r_b / (2 * (C + 1))) ^ 2; have hδ_pos : 0 < δ_sq := by positivity
  let r_tilde := max (max r_b L⁻¹) (1 - δ_sq / 2)
  have hr_tilde_ge : r_b ≤ r_tilde := (le_max_left r_b L⁻¹).trans (le_max_left _ _)
  have hr_tilde_lt : r_tilde < 1 :=
    max_lt (max_lt hr_b_lt (inv_lt_one_of_one_lt₀ hL_gt)) (by linarith)
  have hε_lim : Filter.Tendsto ε (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt ε 1 :=
      continuousAt_const.mul ((continuous_const.sub continuous_id).abs.continuousAt.sqrt)
    simpa [ε] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨r_tilde, ⟨hr_ab.le.trans hr_tilde_ge, hr_tilde_lt⟩, r₂, r₃, fun r₁ hr₁ ↦ ?_, ?_, ?_⟩
  · have hr₁_gt_rb := hr_tilde_ge.trans_lt hr₁.1
    have hr₁_gt_L : L⁻¹ < r₁ := ((le_max_right r_b L⁻¹).trans (le_max_left _ _)).trans_lt hr₁.1
    have hr₁_gt_δ : 1 - δ_sq / 2 < r₁ := (le_max_right _ _).trans_lt hr₁.1
    have hr₁_pos := hr_b_pos.trans hr₁_gt_rb; have hr₁_lt := hr₁.2; have h1mr := sub_pos.mpr hr₁_lt
    have hε_pos : 0 < ε r₁ := mul_pos (by linarith) (Real.sqrt_pos.mpr (abs_pos.mpr h1mr.ne'))
    have hε_lt : ε r₁ < (τ_min - 1) / 2 := by
      dsimp only [ε]; rw [abs_of_pos h1mr]; simpa only [mul_one] using mul_lt_mul_of_pos_left
        ((Real.sqrt_lt' one_pos).mpr (by linarith)) (by linarith : 0 < (τ_min - 1) / 2)
    have hL_le : L < τ_min - ε r₁ := by dsimp only [L]; linarith
    have hr₃_pos : 0 < r₃ r₁ := Real.exp_pos _; have hinv_gt := sub_lt_inv_sub hr₁_pos hr₁_lt
    have hr₃₂ : r₃ r₁ < r₂ r₁ := by
      dsimp only [r₂, r₃]; rw [Real.exp_lt_exp]
      have hpos_m : 0 < τ_min - ε r₁ := (zero_lt_one.trans hL_gt).trans hL_le
      linarith [mul_lt_mul' hinv_gt.le (by linarith : τ_min - ε r₁ < τ_max + ε r₁) hpos_m.le
        (by linarith [hinv_gt])]
    have hr₂₁ : r₂ r₁ < r₁ := by
      dsimp only [r₂]; rw [← Real.log_lt_log_iff (Real.exp_pos _) hr₁_pos, Real.log_exp]
      have hlog_inv : -Real.log r₁ ≤ r₁⁻¹ * (1 - r₁) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr₁_pos)
        rw [Real.log_inv] at h; exact h.trans_eq (by field_simp [hr₁_pos.ne'])
      have hinv_lt_L : r₁⁻¹ < L := by
        simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr (zero_lt_one.trans hL_gt)) hr₁_gt_L
      linarith [mul_lt_mul_of_pos_right (hinv_lt_L.trans hL_le) h1mr]
    have hrem_bd : C * (r₁⁻¹ - 1) < ε r₁ := by
      have hsqrt : Real.sqrt (1 - r₁) < (τ_min - 1) * r_b / (2 * (C + 1)) := by
        rw [Real.sqrt_lt' (by positivity)]; dsimp only [δ_sq] at hr₁_gt_δ; linarith
      have hinv_sub : r₁⁻¹ - 1 ≤ (1 - r₁) / r_b := by
        rw [show r₁⁻¹ - 1 = (1 - r₁) / r₁ by field_simp [hr₁_pos.ne']]
        exact div_le_div_of_nonneg_left h1mr.le hr_b_pos hr₁_gt_rb.le
      have h1 : ((C + 1) / r_b) * Real.sqrt (1 - r₁) < (τ_min - 1) / 2 :=
        (mul_lt_mul_of_pos_left hsqrt (div_pos (by linarith) hr_b_pos)).trans_eq
          (by field_simp [hr_b_pos.ne', (by linarith : C + 1 ≠ 0)])
      have h2 : ((C + 1) / r_b) * (1 - r₁) < ε r₁ := by
        have hm := mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr h1mr)
        rw [mul_assoc, Real.mul_self_sqrt h1mr.le] at hm; simpa only [ε, abs_of_pos h1mr] using hm
      exact (mul_le_mul_of_nonneg_left hinv_sub hC_nonneg).trans_lt (((mul_lt_mul_of_pos_right
        (by linarith : C < C + 1) (div_pos h1mr hr_b_pos)).trans_eq (by ring)).trans h2)
    obtain ⟨hin, hout⟩ := sphere_bounds_of_log_remainder hτ hop hr_a_pos hr_ab hr_b_pos hr_b_lt
      hr₁_gt_rb hr₁_lt hne hC_nonneg hC_bd hr₃_pos rfl rfl
      ((zero_lt_one.trans hL_gt).trans hL_le) hrem_bd
    exact ⟨hr₃_pos, hr₃₂, hr₂₁, hr₁_lt, hin, hout⟩
  · rw [show circleDerivModMin τ = 1 * (τ_min - 0) by ring]
    refine (tendsto_sub_one_div_log.mul ((tendsto_const_nhds (x := τ_min)).sub hε_lim)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r₁ _
    simp only [r₂, Real.log_exp]; ring
  · have hinv_lim : Filter.Tendsto (fun r₁ : ℝ ↦ r₁⁻¹) (𝓝[<] 1) (𝓝 1) := by
      simpa using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    rw [show circleDerivModMax τ = 1 * 1 * (τ_max + 0) by ring]
    refine ((tendsto_sub_one_div_log.mul hinv_lim).mul
      ((tendsto_const_nhds (x := τ_max)).add hε_lim)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r₁ hr₁
    simp only [r₃, Real.log_exp]; field_simp [hr₁.1.ne']; ring

private lemma inv_isExpandingCircleMap {τ : ℂ → ℂ} {r_a : ℝ}
    (hr_a_pos : 0 < r_a) (hr_a_lt : r_a < 1) (hτ : IsExpandingCircleMap τ)
    (han : AnalyticOnNhd ℂ τ (Complex.openAnnulus r_a r_a⁻¹))
    (hne : ∀ z ∈ Complex.openAnnulus r_a r_a⁻¹, τ z ≠ 0) :
    IsExpandingCircleMap (fun z ↦ (τ z)⁻¹) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1,
        circleAngularDeriv (fun w ↦ (τ w)⁻¹) z = -circleAngularDeriv τ z) ∧
      circleDerivModMin (fun w ↦ (τ w)⁻¹) = circleDerivModMin τ ∧
      circleDerivModMax (fun w ↦ (τ w)⁻¹) = circleDerivModMax τ := by
  let σ : ℂ → ℂ := fun z ↦ (τ z)⁻¹
  have hderiv_eq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, deriv σ z = -deriv τ z / τ z ^ 2 := fun z hz ↦
    have hz_open := sphere_one_subset_openAnnulus hr_a_pos hr_a_lt hz
    ((han z hz_open).differentiableAt.hasDerivAt.inv (hne z hz_open)).deriv
  have hnorm_eq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖deriv σ z‖ = ‖deriv τ z‖ := fun z hz ↦ by
    rw [hderiv_eq z hz, norm_div, norm_neg, norm_pow,
      mem_sphere_zero_iff_norm.mp (hτ.mapsTo_circle hz), one_pow, div_one]
  exact ⟨⟨⟨r_a, ⟨hr_a_pos, hr_a_lt⟩, han.inv hne⟩, fun z hz ↦ by
      rw [mem_sphere_zero_iff_norm]; simp [mem_sphere_zero_iff_norm.mp (hτ.mapsTo_circle hz)],
    fun z hz ↦ (hnorm_eq z hz).symm ▸ hτ.one_lt_deriv_norm z hz⟩, fun z hz ↦ by
      have hτ_ne := hne z (sphere_one_subset_openAnnulus hr_a_pos hr_a_lt hz)
      simp only [circleAngularDeriv_def, σ, hderiv_eq z hz]
      rw [show z * (-deriv τ z / τ z ^ 2) / (τ z)⁻¹ = -(z * deriv τ z / τ z) by
        field_simp [hτ_ne], Complex.neg_re],
    congrArg sInf (Set.image_congr hnorm_eq), congrArg sSup (Set.image_congr hnorm_eq)⟩

private lemma inv_sphere_bounds {τ : ℂ → ℂ} {R a b : ℝ} (ha : 0 < a)
    (hne : ∀ z ∈ Metric.sphere (0 : ℂ) R, τ z ≠ 0)
    (hbd : ∀ z ∈ Metric.sphere (0 : ℂ) R, a < ‖(τ z)⁻¹‖ ∧ ‖(τ z)⁻¹‖ < b) :
    ∀ z ∈ Metric.sphere (0 : ℂ) R, b⁻¹ < ‖τ z‖ ∧ ‖τ z‖ < a⁻¹ := fun z hz ↦ by
  obtain ⟨h1, h2⟩ := hbd z hz; rw [norm_inv] at h1 h2
  exact ⟨by simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr (norm_pos_iff.mpr (hne z hz))) h2,
    by simpa [inv_inv] using inv_strictAnti₀ ha h1⟩

/-- **Complex expansivity for analytic expanding circle maps**: there exist `r_tilde ∈ (0, 1)`
and radius functions `r₂, r₃ : ℝ → ℝ` on which `τ` is analytic and nonvanishing on
`openAnnulus r_tilde r_tilde⁻¹`, holomorphically `(r₂ r₁, r₃ r₁)`-expansive and nonvanishing on
`A_{r₁}` for every `r₁ ∈ (r_tilde, 1)`, and satisfies
`log (r₂ r₁) / log r₁ → circleDerivModMin τ` and
`log (r₃ r₁) / log r₁ → circleDerivModMax τ` as `r₁ → 1⁻`. -/
theorem exists_radii_of_isExpandingCircleMap {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ) :
    ∃ r_tilde ∈ Set.Ioo (0 : ℝ) 1, ∃ r₂ r₃ : ℝ → ℝ,
      AnalyticOnNhd ℂ τ (Complex.openAnnulus r_tilde r_tilde⁻¹) ∧
      (∀ z ∈ Complex.openAnnulus r_tilde r_tilde⁻¹, τ z ≠ 0) ∧
      (∀ r₁ ∈ Set.Ioo r_tilde 1,
        0 < r₃ r₁ ∧ r₃ r₁ < r₂ r₁ ∧ r₂ r₁ < r₁ ∧ r₁ < 1 ∧
        (IsOrientationPreservingCircleMap τ →
          (∀ z ∈ Metric.sphere (0 : ℂ) r₁, r₃ r₁ < ‖τ z‖ ∧ ‖τ z‖ < r₂ r₁) ∧
          (∀ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹, (r₂ r₁)⁻¹ < ‖τ z‖ ∧ ‖τ z‖ < (r₃ r₁)⁻¹)) ∧
        (IsOrientationReversingCircleMap τ →
          (∀ z ∈ Metric.sphere (0 : ℂ) r₁, (r₂ r₁)⁻¹ < ‖τ z‖ ∧ ‖τ z‖ < (r₃ r₁)⁻¹) ∧
          (∀ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹, r₃ r₁ < ‖τ z‖ ∧ ‖τ z‖ < r₂ r₁)) ∧
        IsNonvanishingHolomorphicallyExpansive τ r₁ (r₂ r₁) (r₃ r₁)) ∧
      Filter.Tendsto (fun r₁ ↦ Real.log (r₂ r₁) / Real.log r₁) (𝓝[<] 1)
        (𝓝 (circleDerivModMin τ)) ∧
      Filter.Tendsto (fun r₁ ↦ Real.log (r₃ r₁) / Real.log r₁) (𝓝[<] 1)
        (𝓝 (circleDerivModMax τ)) := by
  obtain ⟨r_a, ⟨hr_a_pos, hr_a_lt⟩, han_a, hne_a⟩ := exists_openAnnulus_analytic_ne_zero hτ
  have hnonvan : ∀ r₁ ∈ Set.Ioo r_a 1,
      AnalyticOnNhd ℂ τ (Complex.closedAnnulus r₁ r₁⁻¹) ∧
      ∀ z ∈ Complex.openAnnulus r₁ r₁⁻¹, τ z ≠ 0 := fun r₁ hr₁ ↦
    ⟨han_a.mono (closedAnnulus_subset_openAnnulus_symm hr_a_pos hr₁.1), fun z hz ↦ hne_a z
      (Complex.openAnnulus_mono hr₁.1.le (inv_anti₀ hr_a_pos hr₁.1.le) hz)⟩
  rcases isOrientationPreserving_or_isOrientationReversing hτ with hop | hor
  · obtain ⟨r_tilde, ⟨hrt_ge, hrt_lt⟩, r₂, r₃, hbd, hlim2, hlim3⟩ :=
      exists_radii_of_isOrientationPreserving hτ hop hr_a_pos hr_a_lt han_a hne_a
    have hsub := Complex.openAnnulus_mono hrt_ge (inv_anti₀ hr_a_pos hrt_ge)
    refine ⟨r_tilde, ⟨hr_a_pos.trans_le hrt_ge, hrt_lt⟩, r₂, r₃,
      han_a.mono hsub, fun z hz ↦ hne_a z (hsub hz), fun r₁ hr₁ ↦ ?_, hlim2, hlim3⟩
    obtain ⟨hr₃_pos, hr₃₂, hr₂₁, hr₁_lt, hin, hout⟩ := hbd r₁ hr₁
    obtain ⟨han₁, hne₁⟩ := hnonvan r₁ ⟨hrt_ge.trans_lt hr₁.1, hr₁.2⟩
    exact ⟨hr₃_pos, hr₃₂, hr₂₁, hr₁_lt, fun _ ↦ ⟨hin, hout⟩,
      fun h ↦ False.elim (not_isOrientationPreserving_and_isOrientationReversing τ ⟨hop, h⟩),
      ⟨⟨hr₃_pos, hr₃₂, hr₂₁, hr₁_lt, han₁, Or.inl ⟨hin, hout⟩⟩, hne₁⟩⟩
  · obtain ⟨hσ_exp, hang_eq, hmin_eq, hmax_eq⟩ :=
      inv_isExpandingCircleMap hr_a_pos hr_a_lt hτ han_a hne_a
    obtain ⟨r_tilde, ⟨hrt_ge, hrt_lt⟩, r₂, r₃, hbd, hlim2, hlim3⟩ :=
      exists_radii_of_isOrientationPreserving hσ_exp
        (fun z hz ↦ by rw [hang_eq z hz]; exact neg_pos.mpr (hor z hz))
        hr_a_pos hr_a_lt (han_a.inv hne_a) (fun z hz ↦ inv_ne_zero (hne_a z hz))
    have hsub := Complex.openAnnulus_mono hrt_ge (inv_anti₀ hr_a_pos hrt_ge)
    rw [hmin_eq] at hlim2; rw [hmax_eq] at hlim3
    refine ⟨r_tilde, ⟨hr_a_pos.trans_le hrt_ge, hrt_lt⟩, r₂, r₃,
      han_a.mono hsub, fun z hz ↦ hne_a z (hsub hz), fun r₁ hr₁ ↦ ?_, hlim2, hlim3⟩
    obtain ⟨hr₃_pos, hr₃₂, hr₂₁, hr₁_lt, hinσ, houtσ⟩ := hbd r₁ hr₁
    obtain ⟨han₁, hne₁⟩ := hnonvan r₁ ⟨hrt_ge.trans_lt hr₁.1, hr₁.2⟩
    have hr₁_a : r₁ ∈ Set.Ioo r_a r_a⁻¹ :=
      ⟨hrt_ge.trans_lt hr₁.1, hr₁_lt.trans ((one_lt_inv₀ hr_a_pos).mpr hr_a_lt)⟩
    have hr₁_inv := Complex.inv_mem_Ioo_of_mem_Ioc hr_a_pos hr_a_lt ⟨hr₁_a.1, hr₁_lt.le⟩
    have hin := inv_sphere_bounds hr₃_pos (fun z hz ↦
      hne_a z (Complex.sphere_subset_openAnnulus_symm hr₁_a.1 hr₁_a.2 hz)) hinσ
    have hout : ∀ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹, r₃ r₁ < ‖τ z‖ ∧ ‖τ z‖ < r₂ r₁ := by
      simpa [inv_inv] using inv_sphere_bounds (inv_pos.mpr (hr₃_pos.trans hr₃₂))
        (fun z hz ↦ hne_a z (Complex.sphere_subset_openAnnulus_symm hr₁_inv.1 hr₁_inv.2 hz)) houtσ
    exact ⟨hr₃_pos, hr₃₂, hr₂₁, hr₁_lt,
      fun h ↦ False.elim (not_isOrientationPreserving_and_isOrientationReversing τ ⟨h, hor⟩),
      fun _ ↦ ⟨hin, hout⟩, ⟨⟨hr₃_pos, hr₃₂, hr₂₁, hr₁_lt, han₁, Or.inr ⟨hin, hout⟩⟩, hne₁⟩⟩

/-! ### 5. Concrete Non-Degenerate Witnesses -/

/-- Non-degenerate orientation-preserving witness `z ↦ z ^ 2`: expanding circle map,
orientation-preserving on `Metric.sphere 0 1`, and nonvanishing holomorphically expansive on
`Complex.openAnnulus (1 / 2) 2`. -/
theorem witness_sq :
    IsExpandingCircleMap (fun z : ℂ ↦ z ^ 2) ∧
      IsOrientationPreservingCircleMap (fun z : ℂ ↦ z ^ 2) ∧
      IsNonvanishingHolomorphicallyExpansive (fun z : ℂ ↦ z ^ 2) (1 / 2) (1 / 3) (1 / 5) := by
  have hd : ∀ z : ℂ, deriv (fun w : ℂ ↦ w ^ 2) z = 2 * z := fun z ↦ by simp
  refine ⟨⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, by fun_prop⟩,
      fun z hz ↦ by rw [mem_sphere_zero_iff_norm] at hz ⊢; rw [norm_pow, hz, one_pow],
      fun z hz ↦ by
        rw [hd z, norm_mul, Complex.norm_ofNat, mem_sphere_zero_iff_norm.mp hz]; norm_num⟩,
      fun z hz ↦ ?_, ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by fun_prop,
      Or.inl ⟨fun z hz ↦ by rw [norm_pow, mem_sphere_zero_iff_norm.mp hz]; norm_num,
        fun z hz ↦ by rw [norm_pow, mem_sphere_zero_iff_norm.mp hz]; norm_num⟩⟩,
      fun z hz ↦ pow_ne_zero 2 (Complex.ne_zero_of_mem_openAnnulus (by norm_num) hz)⟩⟩
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith [mem_sphere_zero_iff_norm.mp hz])
  simp only [circleAngularDeriv_def, hd z]
  rw [show z * (2 * z) / z ^ 2 = 2 by field_simp [hz_ne]]; norm_num

/-- Non-degenerate orientation-reversing witness `z ↦ z ^ (-2 : ℤ)`: expanding circle map,
orientation-reversing on `Metric.sphere 0 1`, and nonvanishing holomorphically expansive on
`Complex.openAnnulus (1 / 2) 2`. -/
theorem witness_inv_sq :
    IsExpandingCircleMap (fun z : ℂ ↦ z ^ (-2 : ℤ)) ∧
      IsOrientationReversingCircleMap (fun z : ℂ ↦ z ^ (-2 : ℤ)) ∧
      IsNonvanishingHolomorphicallyExpansive
        (fun z : ℂ ↦ z ^ (-2 : ℤ)) (1 / 2) (1 / 3) (1 / 5) := by
  have heq : (fun w : ℂ ↦ w ^ (-2 : ℤ)) = fun w ↦ (w ^ 2)⁻¹ := by ext w; rw [zpow_neg, zpow_ofNat]
  obtain ⟨hexp, hang, _⟩ := inv_isExpandingCircleMap (τ := fun w : ℂ ↦ w ^ 2) (r_a := 1 / 2)
    (by norm_num) (by norm_num) witness_sq.1 (by fun_prop)
    (fun z hz ↦ pow_ne_zero 2 (Complex.ne_zero_of_mem_openAnnulus (by norm_num) hz))
  rw [← heq] at hexp hang
  refine ⟨hexp, fun z hz ↦ by rw [hang z hz]; exact neg_lt_zero.mpr (witness_sq.2.1 z hz),
    ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, fun z hz ↦ by
      rw [Complex.mem_closedAnnulus] at hz; rw [heq]
      exact (analyticAt_id.pow 2).inv (pow_ne_zero 2 ((norm_pos_iff (a := z)).mp (by linarith))),
    Or.inr ⟨fun z hz ↦ by rw [norm_zpow, mem_sphere_zero_iff_norm.mp hz]; norm_num,
      fun z hz ↦ by rw [norm_zpow, mem_sphere_zero_iff_norm.mp hz]; norm_num⟩⟩,
    fun z hz ↦ zpow_ne_zero (-2 : ℤ) (Complex.ne_zero_of_mem_openAnnulus (by norm_num) hz)⟩⟩

end Papers.arxiv_2308_01467
