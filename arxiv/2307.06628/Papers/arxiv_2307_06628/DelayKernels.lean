/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Kaslik, Emanuel-Attila Kokovics, Anca
   Radulescu, "Stability of coupled Wilson-Cowan systems with distributed delays",
   arXiv:2307.06628, https://arxiv.org/abs/2307.06628. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Delay Distribution Kernels, Laplace Transforms, Dirac and Weak Gamma Measures

This module formalizes the delay kernels `h(t)` and Laplace transforms `H(z)`, `\hat{H}(z)`
used in Sections 2 and 3 of Kaslik–Kökövics–Rădulescu (`arXiv:2307.06628`) on canonical
`MeasureTheory.Measure ℝ` probability distributions supported on `[0, ∞)`.

## Main declarations

* `IsDelayKernel`, `laplaceTransform`, `normLaplaceTransform`, `HasLaplaceExpMoment`.
* `norm_laplaceTransform_le_one`, `norm_normLaplaceTransform_le_one`, `laplaceTransform_ofReal_pos`,
  `continuousOn_re_laplaceTransform_Ici`, `hasDerivAt_laplaceTransform_zero`,
  `hasDerivAt_normLaplaceTransform_zero`,
  `differentiableOn_laplaceTransform_of_hasLaplaceExpMoment`,
  `differentiableOn_normLaplaceTransform_of_hasLaplaceExpMoment`.
* `diracDelayMeasure`, `isDelayKernel_diracDelayMeasure`, `hasLaplaceExpMoment_diracDelayMeasure`,
  `laplaceTransform_diracDelayMeasure`, `normLaplaceTransform_diracDelayMeasure`.
* `weakGammaMeasure`, `isDelayKernel_weakGammaMeasure`, `hasLaplaceExpMoment_weakGammaMeasure`,
  `laplaceTransform_weakGammaMeasure`, `normLaplaceTransform_weakGammaMeasure`.

## Source correspondence

- `main2.tex` lines 99–133, 224–253, 406–409, 448–451.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_06628

open Complex MeasureTheory Set Filter Topology

/-- A delay distribution kernel is a probability measure on `ℝ` supported on `[0, ∞)`. -/
def IsDelayKernel (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Iio 0) = 0

/-- Characterization of `IsDelayKernel`. -/
@[simp]
lemma isDelayKernel_iff {μ : Measure ℝ} :
    IsDelayKernel μ ↔ IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 := Iff.rfl

/-- Almost everywhere nonnegativity of `s` under a delay kernel `μ`. -/
lemma IsDelayKernel.ae_nonneg {μ : Measure ℝ} (hμ : IsDelayKernel μ) :
    ∀ᵐ s ∂μ, 0 ≤ s := by
  have hzero : μ {s : ℝ | ¬ (0 ≤ s)} = 0 := by
    simpa [not_le, Iio_def] using hμ.2
  exact ae_iff.mpr hzero

/-- Complex Laplace transform `H(z) = ∫ s, exp (-z * s) ∂μ` of a measure `μ` on `ℝ`. -/
@[expose] noncomputable def laplaceTransform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ s : ℝ, Complex.exp (-z * (s : ℂ)) ∂μ

/-- Definitional unfolding of `laplaceTransform`. -/
lemma laplaceTransform_def (μ : Measure ℝ) (z : ℂ) :
    laplaceTransform μ z = ∫ s : ℝ, Complex.exp (-z * (s : ℂ)) ∂μ := rfl

/-- Normalized Laplace transform `H_hat(z) = H(z / τ)` with respect to mean delay `τ`. -/
@[expose] noncomputable def normLaplaceTransform (μ : Measure ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  laplaceTransform μ (z / (τ : ℂ))

/-- Definitional unfolding of `normLaplaceTransform`. -/
lemma normLaplaceTransform_def (μ : Measure ℝ) (τ : ℝ) (z : ℂ) :
    normLaplaceTransform μ τ z = laplaceTransform μ (z / (τ : ℂ)) := rfl

/-- At `z = 0`, the Laplace transform of a probability measure equals `1`. -/
@[simp]
lemma laplaceTransform_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    laplaceTransform μ 0 = 1 := by
  simp [laplaceTransform_def, integral_const, probReal_univ]

/-- At `z = 0`, the normalized Laplace transform of a probability measure equals `1`. -/
@[simp]
lemma normLaplaceTransform_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ) :
    normLaplaceTransform μ τ 0 = 1 := by
  simp [normLaplaceTransform_def]

/-- For `Re(z) ≥ 0`, `s ↦ exp (-z * s)` is bounded in norm by `1` on `s ≥ 0`, hence integrable. -/
lemma integrable_exp_neg_mul_of_re_nonneg {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ))) μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ))) μ :=
    Continuous.aestronglyMeasurable
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine Integrable.of_bound hmeas 1 ?_
  filter_upwards [hμ.ae_nonneg] with s hs
  rw [Complex.norm_exp]
  have hre : (-z * (s : ℂ)).re = -(z.re * s) := by simp
  rw [hre, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hz hs)

/-- Contraction bound: for any delay kernel `μ` and any `z` with `0 ≤ z.re`,
`‖laplaceTransform μ z‖ ≤ 1`. -/
theorem norm_laplaceTransform_le_one {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖laplaceTransform μ z‖ ≤ 1 := by
  have : IsProbabilityMeasure μ := hμ.1
  calc ‖laplaceTransform μ z‖
      ≤ ∫ s : ℝ, ‖Complex.exp (-z * (s : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := by
        refine integral_mono_ae ?_ (integrable_const (1 : ℝ)) ?_
        · exact (integrable_exp_neg_mul_of_re_nonneg hμ hz).norm
        · filter_upwards [hμ.ae_nonneg] with s hs
          rw [Complex.norm_exp]
          have hre : (-z * (s : ℂ)).re = -(z.re * s) := by simp
          rw [hre, Real.exp_le_one_iff]
          exact neg_nonpos.mpr (mul_nonneg hz hs)
    _ = 1 := by simp [probReal_univ]

/-- Contraction bound for `normLaplaceTransform` when `0 < τ` and `0 ≤ z.re`. -/
theorem norm_normLaplaceTransform_le_one {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {τ : ℝ} (hτ : 0 < τ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖normLaplaceTransform μ τ z‖ ≤ 1 := by
  rw [normLaplaceTransform_def]
  refine norm_laplaceTransform_le_one hμ ?_
  rw [Complex.div_ofReal_re]
  exact div_nonneg hz hτ.le

/-- Along the nonnegative real axis `x ≥ 0`, `laplaceTransform μ x` is real and lies in `(0, 1]`. -/
theorem laplaceTransform_ofReal_pos {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {x : ℝ} (hx : 0 ≤ x) :
    (laplaceTransform μ (x : ℂ)).im = 0 ∧
      0 < (laplaceTransform μ (x : ℂ)).re ∧ (laplaceTransform μ (x : ℂ)).re ≤ 1 := by
  have : IsProbabilityMeasure μ := hμ.1
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-x * s)) μ := by
    refine Integrable.of_bound
      (Continuous.aestronglyMeasurable
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))) 1 ?_
    filter_upwards [hμ.ae_nonneg] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hx hs)
  have hcast : laplaceTransform μ (x : ℂ) =
      ((∫ s : ℝ, Real.exp (-x * s) ∂μ : ℝ) : ℂ) := by
    rw [laplaceTransform_def]
    have hfun : (fun s : ℝ ↦ Complex.exp (-(x : ℂ) * (s : ℂ))) =
        fun s : ℝ ↦ ((Real.exp (-x * s) : ℝ) : ℂ) := by
      ext s
      rw [show (-(x : ℂ) * (s : ℂ)) = ((-x * s : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hfun]
    exact integral_ofReal
  have him : (laplaceTransform μ (x : ℂ)).im = 0 := by rw [hcast, Complex.ofReal_im]
  have hre_eq : (laplaceTransform μ (x : ℂ)).re = ∫ s : ℝ, Real.exp (-x * s) ∂μ := by
    rw [hcast, Complex.ofReal_re]
  have hre_pos : 0 < ∫ s : ℝ, Real.exp (-x * s) ∂μ := by
    have hnonneg : ∀ s : ℝ, 0 ≤ Real.exp (-x * s) := fun s ↦ (Real.exp_pos _).le
    by_contra hle
    push Not at hle
    have hnonneg_int : 0 ≤ ∫ s : ℝ, Real.exp (-x * s) ∂μ :=
      integral_nonneg hnonneg
    have hzero : ∫ s : ℝ, Real.exp (-x * s) ∂μ = 0 := le_antisymm hle hnonneg_int
    have hae := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hzero
    have hne : ∀ s : ℝ, Real.exp (-x * s) ≠ 0 := fun s ↦ (Real.exp_pos _).ne'
    have hev : ∀ᵐ s ∂μ, False := hae.mono fun s hs ↦ hne s hs
    exact absurd (ae_iff.mp hev) (by simp [measure_univ])
  have hre_le : ∫ s : ℝ, Real.exp (-x * s) ∂μ ≤ 1 := by
    calc ∫ s : ℝ, Real.exp (-x * s) ∂μ
        ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := by
          refine integral_mono_ae hint (integrable_const 1) ?_
          filter_upwards [hμ.ae_nonneg] with s hs
          rw [Real.exp_le_one_iff, neg_mul]
          exact neg_nonpos.mpr (mul_nonneg hx hs)
      _ = 1 := by simp [probReal_univ]
  exact ⟨him, hre_eq ▸ hre_pos, hre_eq ▸ hre_le⟩

/-- Along `0 ≤ x`, the real Laplace transform `x ↦ (laplaceTransform μ x).re` is continuous. -/
theorem continuousOn_re_laplaceTransform_Ici {μ : Measure ℝ} (hμ : IsDelayKernel μ) :
    ContinuousOn (fun x : ℝ ↦ (laplaceTransform μ (x : ℂ)).re) (Ici 0) := by
  have : IsProbabilityMeasure μ := hμ.1
  have hfun : (fun x : ℝ ↦ (laplaceTransform μ (x : ℂ)).re) =
      fun x : ℝ ↦ ∫ s : ℝ, Real.exp (-x * s) ∂μ := by
    ext x
    rw [laplaceTransform_def]
    have hcast : (fun s : ℝ ↦ Complex.exp (-(x : ℂ) * (s : ℂ))) =
        fun s : ℝ ↦ ((Real.exp (-x * s) : ℝ) : ℂ) := by
      ext s
      rw [show (-(x : ℂ) * (s : ℂ)) = ((-x * s : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hcast, integral_complex_ofReal]
    exact Complex.ofReal_re _
  rw [hfun]
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  refine continuous_of_dominated (F := fun (x : Ici (0 : ℝ)) (s : ℝ) ↦ Real.exp (-x.1 * s))
    (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro x
    exact Continuous.aestronglyMeasurable
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  · intro x
    filter_upwards [hμ.ae_nonneg] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg x.2 hs)
  · filter_upwards with s
    exact Real.continuous_exp.comp ((continuous_subtype_val.neg).mul continuous_const)

/-- Exponential-moment condition on a delay kernel guaranteeing holomorphicity of the Laplace
transform on `{z : ℂ | -ε < z.re}`. -/
def HasLaplaceExpMoment (μ : Measure ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ Integrable (fun s : ℝ ↦ Real.exp (ε * s)) μ

/-- Under `HasLaplaceExpMoment μ ε`, the Laplace transform is complex-differentiable at `0` with
derivative equal to `-∫ s, (s : ℂ) ∂μ`. -/
theorem hasDerivAt_laplaceTransform_zero {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {ε : ℝ} (hmom : HasLaplaceExpMoment μ ε) :
    HasDerivAt (laplaceTransform μ) (-((∫ s : ℝ, s ∂μ : ℝ) : ℂ)) 0 := by
  have : IsProbabilityMeasure μ := hμ.1
  rcases hmom with ⟨hε, hint_exp⟩
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε
  let bound : ℝ → ℝ := fun s ↦ |s| * Real.exp (r * s)
  have hbound_le : ∀ᵐ s ∂μ, bound s ≤ (2 / ε) * Real.exp (ε * s) := by
    filter_upwards [hμ.ae_nonneg] with s hs
    have h1 : r * s ≤ Real.exp (r * s) := by linarith [Real.add_one_le_exp (r * s)]
    have hs_le : s ≤ r⁻¹ * Real.exp (r * s) := by
      calc s = r⁻¹ * (r * s) := by field_simp [hr_pos.ne']
        _ ≤ r⁻¹ * Real.exp (r * s) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr_pos.le)
    have hr_eq : r + r = ε := add_halves ε
    have hmul_exp : Real.exp (r * s) * Real.exp (r * s) = Real.exp (ε * s) := by
      rw [← Real.exp_add, ← add_mul, hr_eq]
    calc bound s = s * Real.exp (r * s) := by dsimp only [bound]; rw [abs_of_nonneg hs]
      _ ≤ (r⁻¹ * Real.exp (r * s)) * Real.exp (r * s) :=
          mul_le_mul_of_nonneg_right hs_le (Real.exp_pos _).le
      _ = r⁻¹ * (Real.exp (r * s) * Real.exp (r * s)) := by ring
      _ = (2 / ε) * Real.exp (ε * s) := by
          rw [hmul_exp]
          have : r⁻¹ = 2 / ε := by dsimp [r]; field_simp
          rw [this]
  have hbound_meas : AEStronglyMeasurable bound μ :=
    Continuous.aestronglyMeasurable
      (continuous_abs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hbound_int : Integrable bound μ := by
    refine Integrable.mono' (hint_exp.const_mul (2 / ε)) hbound_meas ?_
    filter_upwards [hbound_le] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg s) (Real.exp_pos _).le)]
    exact hs
  have hF_meas : ∀ᶠ z in 𝓝 (0 : ℂ),
      AEStronglyMeasurable (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ))) μ :=
    Eventually.of_forall fun z ↦
      Continuous.aestronglyMeasurable
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hF_int : Integrable (fun s : ℝ ↦ Complex.exp (-(0 : ℂ) * (s : ℂ))) μ := by
    simp
  let F' : ℂ → ℝ → ℂ := fun z s ↦ -((s : ℂ)) * Complex.exp (-z * (s : ℂ))
  have hF'_meas : AEStronglyMeasurable (F' 0) μ :=
    Continuous.aestronglyMeasurable <|
      Complex.continuous_ofReal.neg.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have h_bound : ∀ᵐ s ∂μ, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖F' z s‖ ≤ bound s := by
    filter_upwards [hμ.ae_nonneg] with s hs
    intro z hz
    have hre : (-z * (s : ℂ)).re ≤ r * s := by
      have hz_norm : |z.re| ≤ r := by
        have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        exact h1.trans (mem_ball_zero_iff.mp hz).le
      have hre_eq : (-z * (s : ℂ)).re = -z.re * s := by simp
      rw [hre_eq]
      exact mul_le_mul_of_nonneg_right (neg_le.mp (abs_le.mp hz_norm).1) hs
    dsimp [F', bound]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (abs_nonneg s)
  have h_diff : ∀ᵐ (s : ℝ) ∂μ, ∀ z ∈ Metric.ball (0 : ℂ) r,
      HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (s : ℂ))) (F' z s) z := by
    refine ae_of_all μ fun s z _ ↦ ?_
    have h1 : HasDerivAt (fun w : ℂ ↦ -w * (s : ℂ)) (-(s : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (s : ℂ)
    simpa [F', mul_comm] using h1.cexp
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℂ) hr_pos) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hval : ∫ s : ℝ, F' 0 s ∂μ = -((∫ s : ℝ, s ∂μ : ℝ) : ℂ) := by
    have h1 : (fun s : ℝ ↦ F' 0 s) = fun s : ℝ ↦ ((-s : ℝ) : ℂ) := by
      ext s
      simp [F']
    rw [h1, integral_complex_ofReal, integral_neg, Complex.ofReal_neg]
  rw [hval] at hd
  have hfn : (fun n : ℂ ↦ ∫ a : ℝ, Complex.exp (-n * (a : ℂ)) ∂μ) = laplaceTransform μ := by
    ext n
    rw [laplaceTransform_def]
  rwa [hfn] at hd

/-- Under `HasLaplaceExpMoment μ ε`, the Laplace transform is complex-differentiable on the open
half-plane `{z : ℂ | -(ε / 2) < z.re}`. -/
theorem differentiableOn_laplaceTransform_of_hasLaplaceExpMoment {μ : Measure ℝ}
    (hμ : IsDelayKernel μ) {ε : ℝ} (hmom : HasLaplaceExpMoment μ ε) :
    DifferentiableOn ℂ (laplaceTransform μ) {z : ℂ | -(ε / 2) < z.re} := by
  have : IsProbabilityMeasure μ := hμ.1
  rcases hmom with ⟨hε, hint_exp⟩
  intro z₀ hz₀
  have hz₀_re : -(ε / 2) < z₀.re := hz₀
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε
  let δ : ℝ := (z₀.re + r) / 2
  have hδ_pos : 0 < δ := by dsimp [δ, r]; linarith
  have hz_bound : ∀ z ∈ Metric.ball z₀ δ, -r ≤ z.re := by
    intro z hz
    have hdist : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    have hlt : ‖z - z₀‖ < δ := by
      simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
    have hleft : -δ ≤ z.re - z₀.re := (abs_le.mp (hdist.trans hlt.le)).1
    dsimp [δ, r] at hleft ⊢
    linarith
  let bound : ℝ → ℝ := fun s ↦ |s| * Real.exp (r * s)
  have hbound_le : ∀ᵐ s ∂μ, bound s ≤ (2 / ε) * Real.exp (ε * s) := by
    filter_upwards [hμ.ae_nonneg] with s hs
    have h1 : r * s ≤ Real.exp (r * s) := by linarith [Real.add_one_le_exp (r * s)]
    have hs_le : s ≤ r⁻¹ * Real.exp (r * s) := by
      calc s = r⁻¹ * (r * s) := by field_simp [hr_pos.ne']
        _ ≤ r⁻¹ * Real.exp (r * s) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr_pos.le)
    have hr_eq : r + r = ε := add_halves ε
    have hmul_exp : Real.exp (r * s) * Real.exp (r * s) = Real.exp (ε * s) := by
      rw [← Real.exp_add, ← add_mul, hr_eq]
    calc bound s = s * Real.exp (r * s) := by dsimp only [bound]; rw [abs_of_nonneg hs]
      _ ≤ (r⁻¹ * Real.exp (r * s)) * Real.exp (r * s) :=
          mul_le_mul_of_nonneg_right hs_le (Real.exp_pos _).le
      _ = r⁻¹ * (Real.exp (r * s) * Real.exp (r * s)) := by ring
      _ = (2 / ε) * Real.exp (ε * s) := by
          rw [hmul_exp]
          have : r⁻¹ = 2 / ε := by dsimp [r]; field_simp
          rw [this]
  have hbound_meas : AEStronglyMeasurable bound μ :=
    Continuous.aestronglyMeasurable
      (continuous_abs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hbound_int : Integrable bound μ := by
    refine Integrable.mono' (hint_exp.const_mul (2 / ε)) hbound_meas ?_
    filter_upwards [hbound_le] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg s) (Real.exp_pos _).le)]
    exact hs
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ))) μ :=
    Eventually.of_forall fun z ↦
      Continuous.aestronglyMeasurable
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hF_int : Integrable (fun s : ℝ ↦ Complex.exp (-z₀ * (s : ℂ))) μ := by
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ Complex.exp (-z₀ * (s : ℂ))) μ :=
      Continuous.aestronglyMeasurable
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    refine Integrable.mono' (hint_exp.const_mul 1) hmeas ?_
    filter_upwards [hμ.ae_nonneg] with s hs
    rw [Complex.norm_exp, one_mul]
    have hre : (-z₀ * (s : ℂ)).re = -z₀.re * s := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hs)
  let F' : ℂ → ℝ → ℂ := fun z s ↦ -((s : ℂ)) * Complex.exp (-z * (s : ℂ))
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ :=
    Continuous.aestronglyMeasurable <|
      Complex.continuous_ofReal.neg.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have h_bound : ∀ᵐ s ∂μ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z s‖ ≤ bound s := by
    filter_upwards [hμ.ae_nonneg] with s hs
    intro z hz
    have hre : (-z * (s : ℂ)).re ≤ r * s := by
      have hre_eq : (-z * (s : ℂ)).re = -z.re * s := by simp
      rw [hre_eq]
      exact mul_le_mul_of_nonneg_right (neg_le.mp (hz_bound z hz)) hs
    dsimp [F', bound]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (abs_nonneg s)
  have h_diff : ∀ᵐ (s : ℝ) ∂μ, ∀ z ∈ Metric.ball z₀ δ,
      HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (s : ℂ))) (F' z s) z := by
    refine ae_of_all μ fun s z _ ↦ ?_
    have h1 : HasDerivAt (fun w : ℂ ↦ -w * (s : ℂ)) (-(s : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (s : ℂ)
    simpa [F', mul_comm] using h1.cexp
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hδ_pos) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hfn : (fun n : ℂ ↦ ∫ a : ℝ, Complex.exp (-n * (a : ℂ)) ∂μ) = laplaceTransform μ := by
    ext n
    rw [laplaceTransform_def]
  rw [hfn] at hd
  exact hd.differentiableAt.differentiableWithinAt

/-- Under `HasLaplaceExpMoment μ ε` and mean delay `∫ s, s ∂μ = τ > 0`, the normalized Laplace
transform `normLaplaceTransform μ τ` has derivative `-1` at `0`. -/
theorem hasDerivAt_normLaplaceTransform_zero {μ : Measure ℝ} (hμ : IsDelayKernel μ)
    {ε τ : ℝ} (hmom : HasLaplaceExpMoment μ ε) (hτ : 0 < τ)
    (hmean : ∫ s : ℝ, s ∂μ = τ) :
    HasDerivAt (normLaplaceTransform μ τ) (-1) 0 := by
  have hd := hasDerivAt_laplaceTransform_zero hμ hmom
  rw [hmean] at hd
  have hdiv : HasDerivAt (fun z : ℂ ↦ z / (τ : ℂ)) (τ : ℂ)⁻¹ 0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℂ)).mul_const (τ : ℂ)⁻¹
  have hd' : HasDerivAt (laplaceTransform μ) (-((τ : ℂ))) ((0 : ℂ) / (τ : ℂ)) := by
    simpa using hd
  have hcomp := hd'.comp (0 : ℂ) hdiv
  have hfn : normLaplaceTransform μ τ = (laplaceTransform μ) ∘ (fun z : ℂ ↦ z / (τ : ℂ)) := rfl
  rw [hfn]
  convert hcomp using 1
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  field_simp [hτc]

/-- Under `HasLaplaceExpMoment μ ε` and `0 < τ`, `normLaplaceTransform μ τ` is
complex-differentiable on `{z : ℂ | -(τ * ε / 2) < z.re}`. -/
theorem differentiableOn_normLaplaceTransform_of_hasLaplaceExpMoment {μ : Measure ℝ}
    (hμ : IsDelayKernel μ) {ε τ : ℝ} (hmom : HasLaplaceExpMoment μ ε) (hτ : 0 < τ) :
    DifferentiableOn ℂ (normLaplaceTransform μ τ) {z : ℂ | -(τ * ε / 2) < z.re} := by
  have hdiff := differentiableOn_laplaceTransform_of_hasLaplaceExpMoment hμ hmom
  intro z hz
  have hz' : -(ε / 2) < (z / (τ : ℂ)).re := by
    rw [Complex.div_ofReal_re, lt_div_iff₀ hτ]
    have hzd : -(τ * ε / 2) < z.re := hz
    linarith
  have h1 : DifferentiableAt ℂ (laplaceTransform μ) (z / (τ : ℂ)) :=
    (hdiff (z / (τ : ℂ)) hz').differentiableAt (IsOpen.mem_nhds
      (isOpen_lt continuous_const Complex.continuous_re) hz')
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ w / (τ : ℂ)) z :=
    differentiableAt_id.div_const (τ : ℂ)
  exact (h1.comp z h2).differentiableWithinAt

/-- Discrete Dirac delay measure `δ_τ` concentrated at `τ ≥ 0`. -/
@[expose] noncomputable def diracDelayMeasure (τ : ℝ) : Measure ℝ :=
  Measure.dirac τ

/-- Definitional unfolding of `diracDelayMeasure`. -/
lemma diracDelayMeasure_def (τ : ℝ) : diracDelayMeasure τ = Measure.dirac τ := rfl

/-- For `τ ≥ 0`, `diracDelayMeasure τ` is a delay kernel. -/
theorem isDelayKernel_diracDelayMeasure {τ : ℝ} (hτ : 0 ≤ τ) :
    IsDelayKernel (diracDelayMeasure τ) := by
  refine ⟨Measure.dirac.isProbabilityMeasure, ?_⟩
  rw [diracDelayMeasure_def, Measure.dirac_apply' _ measurableSet_Iio]
  simp [not_lt.mpr hτ]

/-- For `τ ≥ 0`, `diracDelayMeasure τ` has exponential moments of every positive order and
mean delay `τ`. -/
theorem hasLaplaceExpMoment_diracDelayMeasure (τ : ℝ) :
    HasLaplaceExpMoment (diracDelayMeasure τ) 1 ∧ ∫ s : ℝ, s ∂(diracDelayMeasure τ) = τ := by
  refine ⟨⟨one_pos, ?_⟩, ?_⟩
  · rw [diracDelayMeasure_def]
    exact integrable_dirac (by simp)
  · rw [diracDelayMeasure_def, integral_dirac]

/-- Laplace transform of `diracDelayMeasure τ` is `exp (-z * τ)`. -/
@[simp]
theorem laplaceTransform_diracDelayMeasure (τ : ℝ) (z : ℂ) :
    laplaceTransform (diracDelayMeasure τ) z = Complex.exp (-z * (τ : ℂ)) := by
  rw [laplaceTransform_def, diracDelayMeasure_def, integral_dirac]

/-- Normalized Laplace transform of `diracDelayMeasure τ` (`τ > 0`) is `exp (-z)`. -/
@[simp]
theorem normLaplaceTransform_diracDelayMeasure {τ : ℝ} (hτ : 0 < τ) (z : ℂ) :
    normLaplaceTransform (diracDelayMeasure τ) τ z = Complex.exp (-z) := by
  rw [normLaplaceTransform_def, laplaceTransform_diracDelayMeasure]
  congr 1
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  field_simp [hτc]

/-- Weak Gamma delay measure with mean delay `τ > 0` and density `τ⁻¹ exp (-s / τ)` on `(0, ∞)`. -/
@[expose] noncomputable def weakGammaMeasure (τ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun s ↦ ENNReal.ofReal (τ⁻¹ * Real.exp (-s / τ)))

/-- Definitional unfolding of `weakGammaMeasure`. -/
lemma weakGammaMeasure_def (τ : ℝ) :
    weakGammaMeasure τ =
      (volume.restrict (Ioi 0)).withDensity (fun s ↦ ENNReal.ofReal (τ⁻¹ * Real.exp (-s / τ))) :=
  rfl

private lemma integrableOn_weakGammaDensity {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun s : ℝ ↦ τ⁻¹ * Real.exp (-s / τ)) (Ioi 0) volume := by
  have hfun : (fun s : ℝ ↦ τ⁻¹ * Real.exp (-s / τ)) = fun s : ℝ ↦ τ⁻¹ * Real.exp ((-τ⁻¹) * s) := by
    ext s; ring_nf
  rw [hfun]
  exact (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr (inv_pos.mpr hτ)) 0).const_mul τ⁻¹

private lemma lintegral_weakGammaDensity {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (τ⁻¹ * Real.exp (-s / τ)) = 1 := by
  have hint := integrableOn_weakGammaDensity hτ
  have hnonneg : ∀ s : ℝ, 0 ≤ τ⁻¹ * Real.exp (-s / τ) :=
    fun s ↦ mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos _).le
  have hval : ∫ s in Ioi (0 : ℝ), τ⁻¹ * Real.exp (-s / τ) = 1 := by
    have hfun : (fun s : ℝ ↦ τ⁻¹ * Real.exp (-s / τ)) =
        fun s : ℝ ↦ τ⁻¹ * Real.exp ((-τ⁻¹) * s) := by ext s; ring_nf
    rw [hfun, integral_const_mul, integral_exp_mul_Ioi (neg_neg_iff_pos.mpr (inv_pos.mpr hτ)) 0]
    simp [hτ.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg), hval, ENNReal.ofReal_one]

/-- For `τ > 0`, `weakGammaMeasure τ` is a delay kernel. -/
theorem isDelayKernel_weakGammaMeasure {τ : ℝ} (hτ : 0 < τ) :
    IsDelayKernel (weakGammaMeasure τ) := by
  have huniv : weakGammaMeasure τ univ = 1 := by
    rw [weakGammaMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_weakGammaDensity hτ]
  have hprob : IsProbabilityMeasure (weakGammaMeasure τ) := ⟨huniv⟩
  refine ⟨hprob, ?_⟩
  rw [weakGammaMeasure_def, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have hdisj : Iio (0 : ℝ) ∩ Ioi 0 = ∅ := by
    ext s
    simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    linarith
  rw [hdisj, Measure.restrict_empty, lintegral_zero_measure]

/-- For `τ > 0` and `z : ℂ` with `-τ⁻¹ < z.re`, the Laplace transform of `weakGammaMeasure τ`
is `(1 + τ * z)⁻¹`. -/
theorem laplaceTransform_weakGammaMeasure {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : -τ⁻¹ < z.re) :
    laplaceTransform (weakGammaMeasure τ) z = (1 + (τ : ℂ) * z)⁻¹ := by
  rw [laplaceTransform_def, weakGammaMeasure_def]
  have hmeas : Measurable (fun s : ℝ ↦ ENNReal.ofReal (τ⁻¹ * Real.exp (-s / τ))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp (measurable_id.neg.div_const τ)))
  have hre : (-(z + ((τ⁻¹ : ℝ) : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith
  have hint_exp : IntegrableOn (fun s : ℝ ↦ Complex.exp (-(z + ((τ⁻¹ : ℝ) : ℂ)) * (s : ℂ)))
      (Ioi 0) volume :=
    integrableOn_exp_mul_complex_Ioi hre 0
  have hint_scal : IntegrableOn
      (fun s : ℝ ↦ ((τ⁻¹ : ℝ) : ℂ) * Complex.exp (-(z + ((τ⁻¹ : ℝ) : ℂ)) * (s : ℂ)))
      (Ioi 0) volume :=
    hint_exp.const_mul ((τ⁻¹ : ℝ) : ℂ)
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hfun_eq : (fun s : ℝ ↦ (τ⁻¹ * Real.exp (-s / τ)) • Complex.exp (-z * (s : ℂ))) =
      fun s : ℝ ↦ ((τ⁻¹ : ℝ) : ℂ) * Complex.exp (-(z + ((τ⁻¹ : ℝ) : ℂ)) * (s : ℂ)) := by
    ext s
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hτc]
    ring
  have hnonneg : ∀ᵐ s ∂(volume.restrict (Ioi 0)), 0 ≤ τ⁻¹ * Real.exp (-s / τ) :=
    ae_of_all _ fun s ↦ mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos _).le
  rw [integral_withDensity_eq_integral_toReal_smul hmeas]
  · have hcongr : ∫ s : ℝ in Ioi 0,
        (ENNReal.ofReal (τ⁻¹ * Real.exp (-s / τ))).toReal • Complex.exp (-z * (s : ℂ)) =
        ∫ s : ℝ in Ioi 0, (τ⁻¹ * Real.exp (-s / τ)) • Complex.exp (-z * (s : ℂ)) := by
      refine integral_congr_ae ?_
      filter_upwards [hnonneg] with s hs
      rw [ENNReal.toReal_ofReal hs]
    rw [hcongr, show (fun s : ℝ ↦ (τ⁻¹ * Real.exp (-s / τ)) • Complex.exp (-z * (s : ℂ))) =
      fun s : ℝ ↦ ((τ⁻¹ : ℝ) : ℂ) * Complex.exp (-(z + ((τ⁻¹ : ℝ) : ℂ)) * (s : ℂ)) from hfun_eq]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hre 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hdenom : (τ : ℂ) * (z + ((τ⁻¹ : ℝ) : ℂ)) = 1 + (τ : ℂ) * z := by
      push_cast
      field_simp [hτc]
      ring
    have hne : z + ((τ⁻¹ : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hre0 : (z + ((τ⁻¹ : ℝ) : ℂ)).re = 0 := by rw [h0]; simp
      simp only [Complex.add_re, Complex.ofReal_re] at hre0
      linarith
    calc ((τ⁻¹ : ℝ) : ℂ) * (-1 / -(z + ((τ⁻¹ : ℝ) : ℂ)))
        = ((τ : ℂ) * (z + ((τ⁻¹ : ℝ) : ℂ)))⁻¹ := by
          push_cast
          field_simp [hτc, hne]
      _ = (1 + (τ : ℂ) * z)⁻¹ := by rw [hdenom]
  · exact ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top

/-- For `τ > 0`, `weakGammaMeasure τ` satisfies `HasLaplaceExpMoment` with `ε = (2 * τ)⁻¹`. -/
theorem hasLaplaceExpMoment_weakGammaMeasure {τ : ℝ} (hτ : 0 < τ) :
    HasLaplaceExpMoment (weakGammaMeasure τ) (2 * τ)⁻¹ := by
  refine ⟨inv_pos.mpr (by positivity), ?_⟩
  rw [weakGammaMeasure_def]
  have hmeas : Measurable (fun s : ℝ ↦ ENNReal.ofReal (τ⁻¹ * Real.exp (-s / τ))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp (measurable_id.neg.div_const τ)))
  have hfun : (fun s : ℝ ↦ (τ⁻¹ * Real.exp (-s / τ)) * Real.exp ((2 * τ)⁻¹ * s)) =
      fun s : ℝ ↦ τ⁻¹ * Real.exp (-(2 * τ)⁻¹ * s) := by
    ext s
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp [hτ.ne']
    ring
  have hint : Integrable (fun s : ℝ ↦ (τ⁻¹ * Real.exp (-s / τ)) * Real.exp ((2 * τ)⁻¹ * s))
      (volume.restrict (Ioi 0)) := by
    rw [hfun]
    exact (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr (inv_pos.mpr (by positivity))) 0).const_mul
      τ⁻¹
  have hnonneg : ∀ᵐ s ∂(volume.restrict (Ioi 0)), 0 ≤ τ⁻¹ * Real.exp (-s / τ) :=
    ae_of_all _ fun s ↦ mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos _).le
  rw [integrable_withDensity_iff hmeas]
  · refine hint.congr ?_
    filter_upwards [hnonneg] with s hs
    simp [ENNReal.toReal_ofReal hs]
    ring
  · filter_upwards with s
    exact ENNReal.ofReal_lt_top

/-- For `τ > 0` and `-1 < z.re`, the normalized Laplace transform of `weakGammaMeasure τ`
is `(1 + z)⁻¹`. -/
@[simp]
theorem normLaplaceTransform_weakGammaMeasure {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : -1 < z.re) :
    normLaplaceTransform (weakGammaMeasure τ) τ z = (1 + z)⁻¹ := by
  rw [normLaplaceTransform_def, laplaceTransform_weakGammaMeasure hτ]
  · have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    congr 1
    field_simp [hτc]
  · rw [Complex.div_ofReal_re, lt_div_iff₀ hτ, neg_mul, inv_mul_cancel₀ hτ.ne']
    exact hz

end Papers.arxiv_2307_06628
