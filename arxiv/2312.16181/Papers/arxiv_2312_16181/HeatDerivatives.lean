module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Li-Chang Hung, "On generalized Li-Yau inequalities", arXiv:2312.16181,
https://arxiv.org/abs/2312.16181. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2312.16181/README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Spatial Derivatives of the Heat Equation Representation Formula

This module formalizes coordinate partial derivatives, the coordinate gradient norm squared,
the coordinate Laplacian, the heat equation representation formula on $\mathbb{R}^n$, the
normalized Gaussian weight, and the explicit first- through fourth-order spatial derivative
identities for the heat kernel convolution (`arXiv:2312.16181v1`).

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_16181

open MeasureTheory Filter Topology
open scoped Convolution InnerProductSpace Laplacian ContDiff

/-! ## Coordinate Partial Derivatives, Gradient Norm Squared, and Coordinate Laplacian -/

/-- The `i`-th coordinate partial derivative of a real-valued function on
`EuclideanSpace ℝ (Fin n)`, defined as the Fréchet derivative on the `i`-th basis vector. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem partialDeriv_def {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    partialDeriv i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) := by
  unfold partialDeriv
  rfl

@[simp]
theorem partialDeriv_apply {n : ℕ} (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  unfold partialDeriv
  rfl

theorem partialDeriv_add {n : ℕ} (i : Fin n) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (f + g) x = partialDeriv i f x + partialDeriv i g x := by
  simp only [partialDeriv_apply, fderiv_add hf hg, add_apply]

theorem partialDeriv_fun_add {n : ℕ} (i : Fin n) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x :=
  partialDeriv_add i hf hg

theorem partialDeriv_sub {n : ℕ} (i : Fin n) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (f - g) x = partialDeriv i f x - partialDeriv i g x := by
  simp only [partialDeriv_apply, fderiv_sub hf hg, sub_apply]

theorem partialDeriv_fun_sub {n : ℕ} (i : Fin n) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x :=
  partialDeriv_sub i hf hg

theorem partialDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  have hsmul : (fun y ↦ c * f y) = c • f := rfl
  rw [partialDeriv_apply, hsmul, fderiv_const_smul hf, smul_apply, smul_eq_mul, partialDeriv_apply]

theorem partialDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    partialDeriv i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  simp only [partialDeriv_apply, fderiv_fun_sum hf, sum_apply]

/-- The squared Euclidean gradient norm `∑ i, (∂ᵢ f(x))²` in coordinates. -/
noncomputable def gradNormSq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (partialDeriv i f x) ^ 2

theorem gradNormSq_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    gradNormSq f = fun x ↦ ∑ i : Fin n, (partialDeriv i f x) ^ 2 := by
  unfold gradNormSq
  rfl

@[simp]
theorem gradNormSq_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradNormSq f x = ∑ i : Fin n, (partialDeriv i f x) ^ 2 := by
  unfold gradNormSq
  rfl

/-- The coordinate Laplacian `∑ i, ∂ᵢ ∂ᵢ f(x)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordLaplacian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, partialDeriv i (partialDeriv i f) x

theorem coordLaplacian_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    coordLaplacian f = fun x ↦ ∑ i : Fin n, partialDeriv i (partialDeriv i f) x := by
  unfold coordLaplacian
  rfl

@[simp]
theorem coordLaplacian_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordLaplacian f x = ∑ i : Fin n, partialDeriv i (partialDeriv i f) x := by
  unfold coordLaplacian
  rfl

/-- The coordinate sum of squared first partial derivatives equals the operator norm squared of
the Fréchet derivative on `EuclideanSpace ℝ (Fin n)`. -/
theorem gradNormSq_eq_norm_fderiv_sq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    gradNormSq f x = ‖fderiv ℝ f x‖ ^ 2 := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set v : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f x)
  have hv_norm : ‖v‖ = ‖fderiv ℝ f x‖ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _
  have hv_inner (i : Fin n) : ⟪v, b i⟫_ℝ = partialDeriv i f x := by
    rw [InnerProductSpace.toDual_symm_apply]
    simp [b, EuclideanSpace.basisFun_apply]
  rw [← hv_norm, ← b.sum_sq_norm_inner_left v]
  simp only [gradNormSq_apply, hv_inner, Real.norm_eq_abs, sq_abs]

/-- For a `C²` function on `EuclideanSpace ℝ (Fin n)`, the coordinate Laplacian agrees with the
basis-free Laplacian `Δ f x`. -/
theorem coordLaplacian_eq_laplacian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    coordLaplacian f x = Δ f x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable (by decide) x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
  simp [coordLaplacian_apply, partialDeriv_def, EuclideanSpace.basisFun_apply]

/-! ## Heat Equation Representation Formula and Normalized Gaussian Weight -/

/-- The representation formula solution `u(x, t) = (K_t ⋆ g)(x)` to the heat equation on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def heatRep {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (TauCeti.heatKernel t ⋆ g) x

theorem heatRep_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    heatRep g = fun x t ↦ (TauCeti.heatKernel t ⋆ g) x := by
  unfold heatRep
  rfl

@[simp]
theorem heatRep_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatRep g x t = (TauCeti.heatKernel t ⋆ g) x := by
  unfold heatRep
  rfl

/-- The normalized Gaussian probability density `K_t(x - y) g(y) / u(x, t)` associated with the
heat representation formula. -/
noncomputable def heatWeight {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.heatKernel t (x - y) * g y / heatRep g x t

theorem heatWeight_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    heatWeight g = fun x t y ↦ TauCeti.heatKernel t (x - y) * g y / heatRep g x t := by
  unfold heatWeight
  rfl

@[simp]
theorem heatWeight_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    heatWeight g x t y = TauCeti.heatKernel t (x - y) * g y / heatRep g x t := by
  unfold heatWeight
  rfl

/-- Explicit integral formula for `heatRep g x t` on `EuclideanSpace ℝ (Fin n)`. -/
theorem heatRep_eq_integral {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatRep g x t =
      (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin n), g y * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) := by
  rw [heatRep_apply, convolution_lsmul_swap]
  simp only [smul_eq_mul]
  have hcongr : (fun y : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel t (x - y) * g y) =
      fun y ↦ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * (g y * Real.exp (-‖x - y‖ ^ 2 / (4 * t))) := by
    ext y
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
    ring
  rw [hcongr, integral_const_mul]

private theorem integrable_heatKernel_sub_mul {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel t (x - y) * g y := by
  have hk : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel t (x - y) :=
    (TauCeti.integrable_heatKernel ht).comp_sub_left x
  refine (hk.mul_const M).mono' (hk.aestronglyMeasurable.mul hg_meas)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht _)]
  exact mul_le_mul_of_nonneg_left (hg_bdd y) (TauCeti.heatKernel_pos ht _).le

/-- Positivity of the heat representation formula for continuous, bounded, nonnegative,
non-identically-zero initial data `g` and `t > 0`. -/
theorem heatRep_pos {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    0 < heatRep g x t := by
  obtain ⟨M, hM⟩ := hg_bdd
  obtain ⟨y₀, hy₀⟩ := hg_ne
  rw [heatRep_apply, convolution_lsmul_swap]
  simp only [smul_eq_mul]
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ TauCeti.heatKernel t (x - y) * g y
  have hφ_int : Integrable φ := integrable_heatKernel_sub_mul hg_cont.aestronglyMeasurable hM ht x
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y ↦
    mul_nonneg (TauCeti.heatKernel_pos ht _).le (hg_nonneg y)
  have hφ_cont : Continuous φ :=
    ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).mul hg_cont
  have hφ_pos : 0 < φ y₀ :=
    mul_pos (TauCeti.heatKernel_pos ht _) (lt_of_le_of_ne (hg_nonneg y₀) (Ne.symm hy₀))
  have hopen : IsOpen {y | φ y₀ / 2 < φ y} := isOpen_lt continuous_const hφ_cont
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen y₀ (half_lt_self hφ_pos)
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall y₀ (r / 2)
  have hB_sub : B ⊆ Metric.ball y₀ r :=
    Metric.closedBall_subset_ball (half_lt_self hr_pos)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := (isCompact_closedBall y₀ (r / 2)).measure_lt_top
  have hB_pos : 0 < volume B :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume y₀ (half_pos hr_pos))
      (measure_mono Metric.ball_subset_closedBall)
  have hB_real_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_fin.ne
  have h_const_le : ∫ y in B, φ y₀ / 2 ≤ ∫ y in B, φ y := by
    refine setIntegral_mono_on (integrableOn_const hB_fin.ne) hφ_int.integrableOn hB_meas ?_
    intro y hy
    exact (hr_sub (hB_sub hy)).le
  rw [setIntegral_const, smul_eq_mul] at h_const_le
  exact lt_of_lt_of_le (mul_pos hB_real_pos (half_pos hφ_pos))
    (h_const_le.trans (setIntegral_le_integral hφ_int (Filter.Eventually.of_forall hφ_nonneg)))

theorem heatWeight_nonneg {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ heatWeight g x t y := by
  rw [heatWeight_apply]
  exact div_nonneg (mul_nonneg (TauCeti.heatKernel_pos ht _).le (hg_nonneg y))
    (heatRep_pos hg_cont hg_bdd hg_nonneg hg_ne ht x).le

theorem integrable_heatWeight {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (heatWeight g x t) := by
  simpa only [heatWeight_def] using
    (integrable_heatKernel_sub_mul hg_meas hg_bdd ht x).div_const (heatRep g x t)

theorem integral_heatWeight_eq_one {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n), heatWeight g x t y = 1 := by
  have hu_pos : 0 < heatRep g x t := heatRep_pos hg_cont hg_bdd hg_nonneg hg_ne ht x
  simp only [heatWeight_def, integral_div]
  have hconv : ∫ y : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel t (x - y) * g y =
      heatRep g x t := by
    rw [heatRep_apply, convolution_lsmul_swap]
    simp only [smul_eq_mul]
  rw [hconv, div_self hu_pos.ne']

theorem integrable_mul_heatWeight_of_norm_rpow {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 ≤ α) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ α * heatWeight g x t y := by
  have hbase : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖x - y‖ ^ α * TauCeti.heatKernel t (x - y) :=
    (TauCeti.integrable_norm_rpow_mul_heatKernel ht hα).comp_sub_left x
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ α * heatWeight g x t y) =
      fun y ↦ (‖x - y‖ ^ α * TauCeti.heatKernel t (x - y)) * (g y * (heatRep g x t)⁻¹) := by
    ext y
    rw [heatWeight_apply, div_eq_mul_inv]
    ring
  rw [heq]
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (‖x - y‖ ^ α * TauCeti.heatKernel t (x - y)) * (g y * (heatRep g x t)⁻¹)) :=
    hbase.aestronglyMeasurable.mul (hg_meas.mul_const _)
  refine (hbase.mul_const (M / |heatRep g x t|)).mono' hmeas
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_inv, ← div_eq_mul_inv,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    abs_of_pos (TauCeti.heatKernel_pos ht _)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hg_bdd y) (abs_nonneg _))
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (TauCeti.heatKernel_pos ht _).le)

private theorem integrable_coord_pow_mul_heatWeight {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (k : ℕ) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (x.ofLp i - y.ofLp i) ^ k * heatWeight g x t y := by
  have hdom : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖‖x - y‖ ^ (k : ℝ) * heatWeight g x t y‖ :=
    (integrable_mul_heatWeight_of_norm_rpow hg_meas hg_bdd ht x (Nat.cast_nonneg k)).norm
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp i - y.ofLp i) ^ k * heatWeight g x t y) := by
    have hcoord : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp i - y.ofLp i) ^ k :=
      (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).pow k
    exact hcoord.aestronglyMeasurable.mul
      (integrable_heatWeight hg_meas hg_bdd ht x).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Real.rpow_natCast,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have hcoord_le : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcoord_le k)
    (abs_nonneg (heatWeight g x t y))

/-! ## Iterated Derivatives of Heat Convolutions -/

private theorem partialDeriv_eq_iteratedFDeriv_one {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i f x = iteratedFDeriv ℝ 1 f x ![EuclideanSpace.single i 1] := by
  rw [iteratedFDeriv_one_apply, Matrix.cons_val_zero, partialDeriv_apply]

private theorem partialDeriv_two_eq_iteratedFDeriv_two {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (partialDeriv i f) x =
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    (hf.differentiable_iteratedFDeriv (m := 1)
      (WithTop.coe_lt_coe.mpr (by decide))).differentiableAt
  rw [hd.iteratedFDeriv_succ_apply_left', Matrix.cons_val_zero]
  have htail : (fun y ↦ iteratedFDeriv ℝ 1 f y
      (Fin.tail ![EuclideanSpace.single j 1, EuclideanSpace.single i 1])) =
      partialDeriv i f := by
    ext y
    rw [iteratedFDeriv_one_apply]
    rfl
  rw [htail, partialDeriv_apply]

private theorem partialDeriv_three_eq_iteratedFDeriv_three {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (i j k : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv k (partialDeriv j (partialDeriv i f)) x =
      iteratedFDeriv ℝ 3 f x
        ![EuclideanSpace.single k 1, EuclideanSpace.single j 1, EuclideanSpace.single i 1] := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) x :=
    (hf.differentiable_iteratedFDeriv (m := 2)
      (WithTop.coe_lt_coe.mpr (by decide))).differentiableAt
  rw [hd.iteratedFDeriv_succ_apply_left', Matrix.cons_val_zero]
  have htail : (fun y ↦ iteratedFDeriv ℝ 2 f y
      (Fin.tail ![EuclideanSpace.single k 1, EuclideanSpace.single j 1,
        EuclideanSpace.single i 1])) =
      partialDeriv j (partialDeriv i f) := by
    ext y
    exact (partialDeriv_two_eq_iteratedFDeriv_two hf i j y).symm
  rw [htail, partialDeriv_apply]

private theorem partialDeriv_four_eq_iteratedFDeriv_four {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (i j k l : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv l (partialDeriv k (partialDeriv j (partialDeriv i f))) x =
      iteratedFDeriv ℝ 4 f x
        ![EuclideanSpace.single l 1, EuclideanSpace.single k 1,
          EuclideanSpace.single j 1, EuclideanSpace.single i 1] := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 3 f) x :=
    (hf.differentiable_iteratedFDeriv (m := 3)
      (WithTop.coe_lt_coe.mpr (by decide))).differentiableAt
  rw [hd.iteratedFDeriv_succ_apply_left', Matrix.cons_val_zero]
  have htail : (fun y ↦ iteratedFDeriv ℝ 3 f y
      (Fin.tail ![EuclideanSpace.single l 1, EuclideanSpace.single k 1,
        EuclideanSpace.single j 1, EuclideanSpace.single i 1])) =
      partialDeriv k (partialDeriv j (partialDeriv i f)) := by
    ext y
    exact (partialDeriv_three_eq_iteratedFDeriv_three hf i j k y).symm
  rw [htail, partialDeriv_apply]

/-- Differentiating `heatRep g · t` of any order `m` commutes with the integral against `g`. -/
theorem iteratedFDeriv_heatRep_apply {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (m : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ m (fun z ↦ heatRep g z t) x v =
      ∫ y : EuclideanSpace ℝ (Fin n),
        iteratedFDeriv ℝ m (TauCeti.heatKernel t) (x - y) v * g y := by
  have hM' : ∀ᵐ y : EuclideanSpace ℝ (Fin n), ‖g y‖ ≤ M :=
    Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hg_bdd y
  have hint : Integrable fun z : EuclideanSpace ℝ (Fin n) ↦
      (iteratedFDeriv ℝ m (TauCeti.heatKernel t) z).smulRight (g (x - z)) := by
    have hk : Integrable fun z : EuclideanSpace ℝ (Fin n) ↦
        ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t) z‖ := by
      simpa using TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow
        (E := EuclideanSpace ℝ (Fin n)) ht m (α := 0) le_rfl
    have hmeas : AEStronglyMeasurable fun z : EuclideanSpace ℝ (Fin n) ↦
        (iteratedFDeriv ℝ m (TauCeti.heatKernel t) z).smulRight (g (x - z)) := by
      have h1 : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦
          iteratedFDeriv ℝ m (TauCeti.heatKernel t) z :=
        (TauCeti.contDiff_heatKernel t).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
      have h2 : AEStronglyMeasurable fun z : EuclideanSpace ℝ (Fin n) ↦ g (x - z) :=
        hg_meas.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume x)
      exact (ContinuousMultilinearMap.smulRightL ℝ
        (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) ℝ).isBoundedBilinearMap.continuous
        |>.comp_aestronglyMeasurable (h1.aestronglyMeasurable.prodMk h2)
    refine (hk.mul_const M).mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [ContinuousMultilinearMap.norm_smulRight]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hg_bdd (x - z))
      (norm_nonneg _)
  have hfun : (fun z ↦ heatRep g z t) = TauCeti.heatKernel t ⋆ g := rfl
  rw [hfun, TauCeti.iteratedFDeriv_heatKernel_convolution ht hg_meas hM' m x,
    ContinuousMultilinearMap.integral_apply hint v]
  simp only [ContinuousMultilinearMap.smulRight_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self
    (fun y ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel t) (x - y) v * g y) volume x]
  simp [sub_sub_cancel]

private theorem partialDeriv_heatRep_eq_integral {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (fun z ↦ heatRep g z t) x =
      ∫ y : EuclideanSpace ℝ (Fin n), partialDeriv i (TauCeti.heatKernel t) (x - y) * g y := by
  rw [partialDeriv_eq_iteratedFDeriv_one, iteratedFDeriv_heatRep_apply hg_meas hg_bdd ht 1 x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← partialDeriv_eq_iteratedFDeriv_one]

private theorem partialDeriv_two_heatRep_eq_integral {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x =
      ∫ y : EuclideanSpace ℝ (Fin n),
        partialDeriv j (partialDeriv i (TauCeti.heatKernel t)) (x - y) * g y := by
  have hM' : ∀ᵐ y : EuclideanSpace ℝ (Fin n), ‖g y‖ ≤ M :=
    Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hg_bdd y
  have hu_smooth : ContDiff ℝ ∞ (fun z ↦ heatRep g z t) :=
    TauCeti.contDiff_heatKernel_convolution ht hM'
  rw [partialDeriv_two_eq_iteratedFDeriv_two hu_smooth,
    iteratedFDeriv_heatRep_apply hg_meas hg_bdd ht 2 x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← partialDeriv_two_eq_iteratedFDeriv_two (TauCeti.contDiff_heatKernel t)]

private theorem partialDeriv_three_heatRep_eq_integral {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (i j k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv k (partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t))) x =
      ∫ y : EuclideanSpace ℝ (Fin n),
        partialDeriv k (partialDeriv j (partialDeriv i (TauCeti.heatKernel t))) (x - y) * g y := by
  have hM' : ∀ᵐ y : EuclideanSpace ℝ (Fin n), ‖g y‖ ≤ M :=
    Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hg_bdd y
  have hu_smooth : ContDiff ℝ ∞ (fun z ↦ heatRep g z t) :=
    TauCeti.contDiff_heatKernel_convolution ht hM'
  rw [partialDeriv_three_eq_iteratedFDeriv_three hu_smooth,
    iteratedFDeriv_heatRep_apply hg_meas hg_bdd ht 3 x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← partialDeriv_three_eq_iteratedFDeriv_three (TauCeti.contDiff_heatKernel t)]

private theorem partialDeriv_four_heatRep_eq_integral {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (i j k l : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv l (partialDeriv k (partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)))) x =
      ∫ y : EuclideanSpace ℝ (Fin n),
        partialDeriv l (partialDeriv k (partialDeriv j (partialDeriv i
          (TauCeti.heatKernel t)))) (x - y) * g y := by
  have hM' : ∀ᵐ y : EuclideanSpace ℝ (Fin n), ‖g y‖ ≤ M :=
    Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hg_bdd y
  have hu_smooth : ContDiff ℝ ∞ (fun z ↦ heatRep g z t) :=
    TauCeti.contDiff_heatKernel_convolution ht hM'
  rw [partialDeriv_four_eq_iteratedFDeriv_four hu_smooth,
    iteratedFDeriv_heatRep_apply hg_meas hg_bdd ht 4 x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← partialDeriv_four_eq_iteratedFDeriv_four (TauCeti.contDiff_heatKernel t)]

/-! ## Explicit Spatial Partial Derivatives of the Heat Kernel -/

private theorem hasFDerivAt_coord {n : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private theorem proj_single {n : ℕ} (i j : Fin n) :
    EuclideanSpace.proj (𝕜 := ℝ) i (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
  simp [PiLp.proj_apply]

private theorem hasFDerivAt_fun_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) :
    HasFDerivAt (fun w ↦ f w * g w) (f z • g' + g z • f') z :=
  hf.mul hg

private theorem hasFDerivAt_fun_mul_const {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' z) (c : ℝ) :
    HasFDerivAt (fun w ↦ f w * c) (c • f') z :=
  hf.mul_const c

private theorem hasFDerivAt_coord_sq {n : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i ^ 2)
      (((2 : ℝ) * z.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
  have hmul := hasFDerivAt_fun_mul (hasFDerivAt_coord i z) (hasFDerivAt_coord i z)
  convert hmul using 1
  · ext w
    ring
  · ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

private theorem hasFDerivAt_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ)
      ((-(1 / (2 * t)) * TauCeti.heatKernel t z) • innerSL ℝ z) z := by
  have hfn : (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun w ↦ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * t)) := by
    ext w
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  rw [hfn]
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2)
      (2 • (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) z :=
    (hasFDerivAt_id z).norm_sq
  have harg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ -‖w‖ ^ 2 / (4 * t))
      ((-(1 / (2 * t))) • innerSL ℝ z) z := by
    have h1 := hasFDerivAt_fun_mul_const hnorm.neg (4 * t)⁻¹
    convert h1 using 1
    · ext w
      simp only [Pi.neg_apply]
      ring
    · ext v
      simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]
      field_simp [ht.ne']
      ring
  have hexp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖w‖ ^ 2 / (4 * t)))
      (Real.exp (-‖z‖ ^ 2 / (4 * t)) • ((-(1 / (2 * t))) • innerSL ℝ z)) z :=
    harg.exp
  convert hexp.const_mul ((4 * Real.pi * t) ^ (-(n : ℝ) / 2)) using 1
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem partialDeriv_mul_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    {P : EuclideanSpace ℝ (Fin n) → ℝ}
    {P' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hP : HasFDerivAt P P' z) (k : Fin n) :
    partialDeriv k (fun w ↦ P w * TauCeti.heatKernel t w) z =
      (P' (EuclideanSpace.single k 1) - P z * (z.ofLp k / (2 * t))) *
        TauCeti.heatKernel t z := by
  have hprod : HasFDerivAt (fun w ↦ P w * TauCeti.heatKernel t w)
      (P z • ((-(1 / (2 * t)) * TauCeti.heatKernel t z) • innerSL ℝ z) +
        TauCeti.heatKernel t z • P') z :=
    hasFDerivAt_fun_mul hP (hasFDerivAt_heatKernel ht z)
  rw [partialDeriv_apply, hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hinner : ⟪z, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = z.ofLp k := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [hinner]
  ring

private theorem partialDeriv_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (TauCeti.heatKernel t) z =
      -(z.ofLp i / (2 * t)) * TauCeti.heatKernel t z := by
  have h1 : (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun w ↦ (1 : ℝ) * TauCeti.heatKernel t w := by
    ext w
    ring
  rw [h1, partialDeriv_mul_heatKernel ht (hasFDerivAt_const (1 : ℝ) z) i]
  simp

private theorem partialDeriv_two_diag_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (partialDeriv i (TauCeti.heatKernel t)) z =
      (-1 / (2 * t) + z.ofLp i ^ 2 / (4 * t ^ 2)) * TauCeti.heatKernel t z := by
  have h1 : partialDeriv i (TauCeti.heatKernel t) =
      fun w ↦ -(w.ofLp i * (2 * t)⁻¹) * TauCeti.heatKernel t w := by
    ext w
    rw [partialDeriv_heatKernel ht i w]
    ring
  have hP : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ -(w.ofLp i * (2 * t)⁻¹))
      (-((2 * t)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i)) z :=
    (hasFDerivAt_fun_mul_const (hasFDerivAt_coord i z) (2 * t)⁻¹).neg
  rw [h1, partialDeriv_mul_heatKernel ht hP i]
  simp only [neg_apply, smul_apply, smul_eq_mul, proj_single, ↓reduceIte]
  field_simp [ht.ne']
  ring

private theorem partialDeriv_two_offdiag_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    {i j : Fin n} (hij : i ≠ j) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (partialDeriv i (TauCeti.heatKernel t)) z =
      (z.ofLp i * z.ofLp j / (4 * t ^ 2)) * TauCeti.heatKernel t z := by
  have h1 : partialDeriv i (TauCeti.heatKernel t) =
      fun w ↦ -(w.ofLp i * (2 * t)⁻¹) * TauCeti.heatKernel t w := by
    ext w
    rw [partialDeriv_heatKernel ht i w]
    ring
  have hP : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ -(w.ofLp i * (2 * t)⁻¹))
      (-((2 * t)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i)) z :=
    (hasFDerivAt_fun_mul_const (hasFDerivAt_coord i z) (2 * t)⁻¹).neg
  rw [h1, partialDeriv_mul_heatKernel ht hP j]
  simp only [neg_apply, smul_apply, smul_eq_mul, proj_single, hij, ↓reduceIte]
  field_simp [ht.ne']
  ring

private theorem partialDeriv_three_diag_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (partialDeriv i (partialDeriv i (TauCeti.heatKernel t))) z =
      (z.ofLp i * (6 * t - z.ofLp i ^ 2) / (8 * t ^ 3)) * TauCeti.heatKernel t z := by
  have h2 : partialDeriv i (partialDeriv i (TauCeti.heatKernel t)) =
      fun w ↦ (-1 / (2 * t) + w.ofLp i ^ 2 * (4 * t ^ 2)⁻¹) * TauCeti.heatKernel t w := by
    ext w
    rw [partialDeriv_two_diag_heatKernel ht i w]
    ring
  have hP : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦ -1 / (2 * t) + w.ofLp i ^ 2 * (4 * t ^ 2)⁻¹)
      ((4 * t ^ 2)⁻¹ • (((2 : ℝ) * z.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i)) z :=
    (hasFDerivAt_fun_mul_const (hasFDerivAt_coord_sq i z) (4 * t ^ 2)⁻¹).const_add (-1 / (2 * t))
  rw [h2, partialDeriv_mul_heatKernel ht hP i]
  simp only [smul_apply, smul_eq_mul, proj_single, ↓reduceIte]
  field_simp [ht.ne']
  ring

private theorem partialDeriv_four_diag_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i (TauCeti.heatKernel t)))) z =
      ((12 * t ^ 2 - 12 * t * z.ofLp i ^ 2 + z.ofLp i ^ 4) / (16 * t ^ 4)) *
        TauCeti.heatKernel t z := by
  have h3 : partialDeriv i (partialDeriv i (partialDeriv i (TauCeti.heatKernel t))) =
      fun w ↦ (w.ofLp i * (6 * t - w.ofLp i ^ 2) * (8 * t ^ 3)⁻¹) * TauCeti.heatKernel t w := by
    ext w
    rw [partialDeriv_three_diag_heatKernel ht i w]
    ring
  have hP : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i * (6 * t - w.ofLp i ^ 2) * (8 * t ^ 3)⁻¹)
      ((8 * t ^ 3)⁻¹ • ((6 * t - 3 * z.ofLp i ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) i)) z := by
    have hmul := hasFDerivAt_fun_mul (hasFDerivAt_coord i z)
      ((hasFDerivAt_coord_sq i z).const_sub (6 * t))
    convert hasFDerivAt_fun_mul_const hmul (8 * t ^ 3)⁻¹ using 2
    ext v
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  rw [h3, partialDeriv_mul_heatKernel ht hP i]
  simp only [smul_apply, smul_eq_mul, proj_single, ↓reduceIte]
  field_simp [ht.ne']
  ring

private theorem partialDeriv_three_mixed_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    {i j : Fin n} (hij : i ≠ j) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (partialDeriv j (partialDeriv i (TauCeti.heatKernel t))) z =
      (z.ofLp j * (2 * t - z.ofLp i ^ 2) / (8 * t ^ 3)) * TauCeti.heatKernel t z := by
  have h2 : partialDeriv j (partialDeriv i (TauCeti.heatKernel t)) =
      fun w ↦ (w.ofLp i * w.ofLp j * (4 * t ^ 2)⁻¹) * TauCeti.heatKernel t w := by
    ext w
    rw [partialDeriv_two_offdiag_heatKernel ht hij w]
    ring
  have hP : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i * w.ofLp j * (4 * t ^ 2)⁻¹)
      ((4 * t ^ 2)⁻¹ • (z.ofLp i • EuclideanSpace.proj (𝕜 := ℝ) j +
        z.ofLp j • EuclideanSpace.proj (𝕜 := ℝ) i)) z :=
    hasFDerivAt_fun_mul_const
      (hasFDerivAt_fun_mul (hasFDerivAt_coord i z) (hasFDerivAt_coord j z)) (4 * t ^ 2)⁻¹
  rw [h2, partialDeriv_mul_heatKernel ht hP i]
  simp only [smul_apply, add_apply, smul_eq_mul, proj_single, hij.symm, ↓reduceIte]
  field_simp [ht.ne']
  ring

private theorem partialDeriv_four_offdiag_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    {i j : Fin n} (hij : i ≠ j) (z : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (partialDeriv i (partialDeriv j (partialDeriv i (TauCeti.heatKernel t)))) z =
      (((z.ofLp i ^ 2 - 2 * t) * (z.ofLp j ^ 2 - 2 * t)) / (16 * t ^ 4)) *
        TauCeti.heatKernel t z := by
  have h3 : partialDeriv i (partialDeriv j (partialDeriv i (TauCeti.heatKernel t))) =
      fun w ↦ (w.ofLp j * (2 * t - w.ofLp i ^ 2) * (8 * t ^ 3)⁻¹) * TauCeti.heatKernel t w := by
    ext w
    rw [partialDeriv_three_mixed_heatKernel ht hij w]
    ring
  have hP : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp j * (2 * t - w.ofLp i ^ 2) * (8 * t ^ 3)⁻¹)
      ((8 * t ^ 3)⁻¹ • ((2 * t - z.ofLp i ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) j +
        (-(2 * z.ofLp i * z.ofLp j)) • EuclideanSpace.proj (𝕜 := ℝ) i)) z := by
    have hmul := hasFDerivAt_fun_mul (hasFDerivAt_coord j z)
      ((hasFDerivAt_coord_sq i z).const_sub (2 * t))
    convert hasFDerivAt_fun_mul_const hmul (8 * t ^ 3)⁻¹ using 2
    ext v
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  rw [h3, partialDeriv_mul_heatKernel ht hP j]
  simp only [smul_apply, add_apply, smul_eq_mul, proj_single, hij, ↓reduceIte]
  field_simp [ht.ne']
  ring

private theorem partialDeriv_two_comm_of_contDiff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 3 f) (i j : Fin n) :
    partialDeriv j (partialDeriv i f) = partialDeriv i (partialDeriv j f) := by
  ext z
  have hf2 : ContDiffAt ℝ 2 f z := (hf.of_le (by decide)).contDiffAt
  have hsymm : fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    (hf2.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hf_inf : ContDiff ℝ 2 f := hf.of_le (by decide)
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) z :=
    (hf_inf.differentiable_iteratedFDeriv (m := 1) (by decide)).differentiableAt
  have h1 : partialDeriv j (partialDeriv i f) z =
      fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    have heq : partialDeriv j (partialDeriv i f) z =
        iteratedFDeriv ℝ 2 f z ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] := by
      rw [hdiff.iteratedFDeriv_succ_apply_left', Matrix.cons_val_zero]
      have htail : (fun y ↦ iteratedFDeriv ℝ 1 f y
          (Fin.tail ![EuclideanSpace.single j 1, EuclideanSpace.single i 1])) =
          partialDeriv i f := by
        ext y
        rw [iteratedFDeriv_one_apply]
        rfl
      rw [htail, partialDeriv_apply]
    rw [heq, iteratedFDeriv_two_apply]
    rfl
  have h2 : partialDeriv i (partialDeriv j f) z =
      fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have heq : partialDeriv i (partialDeriv j f) z =
        iteratedFDeriv ℝ 2 f z ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      rw [hdiff.iteratedFDeriv_succ_apply_left', Matrix.cons_val_zero]
      have htail : (fun y ↦ iteratedFDeriv ℝ 1 f y
          (Fin.tail ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])) =
          partialDeriv j f := by
        ext y
        rw [iteratedFDeriv_one_apply]
        rfl
      rw [htail, partialDeriv_apply]
    rw [heq, iteratedFDeriv_two_apply]
    rfl
  rw [h1, h2, hsymm]

/-! ## Derivatives of the Heat Equation Representation Formula -/

/-- First-order logarithmic spatial derivative of the heat representation formula. -/
theorem heatRep_deriv_div {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (fun z ↦ heatRep g z t) x / heatRep g x t =
      ∫ y : EuclideanSpace ℝ (Fin n),
        -((x.ofLp i - y.ofLp i) / (2 * t)) * heatWeight g x t y := by
  rw [partialDeriv_heatRep_eq_integral hg_meas hg_bdd ht i x, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [partialDeriv_heatKernel ht i (x - y), heatWeight_apply]
  simp only [PiLp.sub_apply]
  ring

/-- Second-order diagonal spatial derivative of the heat representation formula divided by `u`. -/
theorem heatRep_deriv2_diag_div {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (-1 / (2 * t) + (x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
  rw [partialDeriv_two_heatRep_eq_integral hg_meas hg_bdd ht i i x, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [partialDeriv_two_diag_heatKernel ht i (x - y), heatWeight_apply]
  simp only [PiLp.sub_apply]
  ring

/-- Second-order mixed spatial derivative of the heat representation formula divided by `u`. -/
theorem heatRep_deriv2_offdiag_div {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) {i j : Fin n} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) * heatWeight g x t y := by
  rw [partialDeriv_two_heatRep_eq_integral hg_meas hg_bdd ht i j x, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [partialDeriv_two_offdiag_heatKernel ht hij (x - y), heatWeight_apply]
  simp only [PiLp.sub_apply]
  ring

/-- Third-order diagonal spatial derivative of the heat representation formula divided by `u`. -/
theorem heatRep_deriv3_diag_div {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (partialDeriv i (partialDeriv i (fun z ↦ heatRep g z t))) x /
        heatRep g x t =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((x.ofLp i - y.ofLp i) * (6 * t - (x.ofLp i - y.ofLp i) ^ 2) / (8 * t ^ 3)) *
          heatWeight g x t y := by
  rw [partialDeriv_three_heatRep_eq_integral hg_meas hg_bdd ht i i i x, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [partialDeriv_three_diag_heatKernel ht i (x - y), heatWeight_apply]
  simp only [PiLp.sub_apply]
  ring

/-- Fourth-order diagonal spatial derivative of the heat representation formula divided by `u`. -/
theorem heatRep_deriv4_diag_div {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
        (fun z ↦ heatRep g z t)))) x / heatRep g x t =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((12 * t ^ 2 - 12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4) /
          (16 * t ^ 4)) * heatWeight g x t y := by
  rw [partialDeriv_four_heatRep_eq_integral hg_meas hg_bdd ht i i i i x, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [partialDeriv_four_diag_heatKernel ht i (x - y), heatWeight_apply]
  simp only [PiLp.sub_apply]
  ring

/-- Fourth-order mixed spatial derivative `u_{x_i x_i x_j x_j} / u` of the heat representation
formula. -/
theorem heatRep_deriv4_offdiag_div {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) {i j : Fin n} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
        (fun z ↦ heatRep g z t)))) x / heatRep g x t =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
          (16 * t ^ 4)) * heatWeight g x t y := by
  have hM' : ∀ᵐ y : EuclideanSpace ℝ (Fin n), ‖g y‖ ≤ M :=
    Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hg_bdd y
  have hu_smooth : ContDiff ℝ ∞ (fun z ↦ heatRep g z t) :=
    TauCeti.contDiff_heatKernel_convolution ht hM'
  have hu_deriv_smooth : ContDiff ℝ 3 (partialDeriv i (fun z ↦ heatRep g z t)) := by
    have hfd : ContDiff ℝ 3 (fderiv ℝ (fun z ↦ heatRep g z t)) :=
      hu_smooth.fderiv_right (m := 3) (by decide)
    exact hfd.clm_apply contDiff_const
  have hcomm : partialDeriv j (partialDeriv i (partialDeriv i (fun z ↦ heatRep g z t))) =
      partialDeriv i (partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t))) :=
    partialDeriv_two_comm_of_contDiff hu_deriv_smooth i j
  rw [hcomm, partialDeriv_four_heatRep_eq_integral hg_meas hg_bdd ht i j i j x, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [partialDeriv_four_offdiag_heatKernel ht hij (x - y), heatWeight_apply]
  simp only [PiLp.sub_apply]
  ring

/-- Splitting off the `3 / (4 t²)` constant term from `u_{x_i x_i x_i x_i} / u`. -/
theorem heatRep_deriv4_diag_div_eq_add {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv i (partialDeriv i (partialDeriv i (partialDeriv i
        (fun z ↦ heatRep g z t)))) x / heatRep g x t =
      (∫ y : EuclideanSpace ℝ (Fin n),
        ((-12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4) / (16 * t ^ 4)) *
          heatWeight g x t y) + 3 / (4 * t ^ 2) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  rw [heatRep_deriv4_diag_div hg_meas hM ht i x]
  have hint_w : Integrable (heatWeight g x t) := integrable_heatWeight hg_meas hM ht x
  have hint_2 : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y :=
    integrable_coord_pow_mul_heatWeight hg_meas hM ht x i 2
  have hint_4 : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (x.ofLp i - y.ofLp i) ^ 4 * heatWeight g x t y :=
    integrable_coord_pow_mul_heatWeight hg_meas hM ht x i 4
  have hint_rest : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((-12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4) / (16 * t ^ 4)) *
        heatWeight g x t y := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((-12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4) / (16 * t ^ 4)) *
          heatWeight g x t y) =
        fun y ↦ (-12 * t / (16 * t ^ 4)) * ((x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) +
          (1 / (16 * t ^ 4)) * ((x.ofLp i - y.ofLp i) ^ 4 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact (hint_2.const_mul _).add (hint_4.const_mul _)
  have hsplit : (fun y : EuclideanSpace ℝ (Fin n) ↦
      ((12 * t ^ 2 - 12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4) /
        (16 * t ^ 4)) * heatWeight g x t y) =
      fun y ↦
        ((-12 * t * (x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp i - y.ofLp i) ^ 4) / (16 * t ^ 4)) *
          heatWeight g x t y + (3 / (4 * t ^ 2)) * heatWeight g x t y := by
    ext y
    field_simp [ht.ne']
    ring
  rw [hsplit, integral_add hint_rest (hint_w.const_mul _), integral_const_mul,
    integral_heatWeight_eq_one hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x, mul_one]

/-- Upper bound for `u_{x_i x_i x_j x_j} / u` (`i ≠ j`) used in the fourth-order Li–Yau
inequality. -/
theorem heatRep_deriv4_offdiag_div_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) {i j : Fin n} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j (partialDeriv j (partialDeriv i (partialDeriv i
        (fun z ↦ heatRep g z t)))) x / heatRep g x t ≤
      (∫ y : EuclideanSpace ℝ (Fin n),
        ((x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 / (16 * t ^ 4)) *
          heatWeight g x t y) + 1 / (4 * t ^ 2) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  rw [heatRep_deriv4_offdiag_div hg_meas hM ht hij x]
  have hint_w : Integrable (heatWeight g x t) := integrable_heatWeight hg_meas hM ht x
  have hint_2i : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y :=
    integrable_coord_pow_mul_heatWeight hg_meas hM ht x i 2
  have hint_2j : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (x.ofLp j - y.ofLp j) ^ 2 * heatWeight g x t y :=
    integrable_coord_pow_mul_heatWeight hg_meas hM ht x j 2
  have hint_4 : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 * heatWeight g x t y := by
    have hdom : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖‖x - y‖ ^ (4 : ℝ) * heatWeight g x t y‖ :=
      (integrable_mul_heatWeight_of_norm_rpow hg_meas hM ht x (by norm_num)).norm
    have hmeas : AEStronglyMeasurable fun y : EuclideanSpace ℝ (Fin n) ↦
        (x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 * heatWeight g x t y := by
      have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp i - y.ofLp i) ^ 2 :=
        (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).pow 2
      have hc2 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp j - y.ofLp j) ^ 2 :=
        (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).pow 2
      exact ((hc1.mul hc2).aestronglyMeasurable).mul hint_w.aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
    have hci : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
    have hcj : |x.ofLp j - y.ofLp j| ≤ ‖x - y‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) j
    have hpow4 : (‖x - y‖ ^ 4 : ℝ) = ‖x - y‖ ^ (4 : ℝ) := by norm_num
    have hrhs : |‖x - y‖ ^ (4 : ℝ)| = ‖x - y‖ ^ (4 : ℝ) :=
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    calc |x.ofLp i - y.ofLp i| ^ 2 * |x.ofLp j - y.ofLp j| ^ 2 * |heatWeight g x t y|
        ≤ ‖x - y‖ ^ 2 * ‖x - y‖ ^ 2 * |heatWeight g x t y| := by
          gcongr
      _ = ‖x - y‖ ^ 4 * |heatWeight g x t y| := by ring
      _ = ‖x - y‖ ^ (4 : ℝ) * |heatWeight g x t y| := by rw [hpow4]
      _ = |‖x - y‖ ^ (4 : ℝ)| * |heatWeight g x t y| := by rw [hrhs]
  have hint_lhs : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
        (16 * t ^ 4)) * heatWeight g x t y := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
          (16 * t ^ 4)) * heatWeight g x t y) =
        fun y ↦
          (1 / (16 * t ^ 4)) *
              ((x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 * heatWeight g x t y) -
            (2 * t / (16 * t ^ 4)) * ((x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) -
            (2 * t / (16 * t ^ 4)) * ((x.ofLp j - y.ofLp j) ^ 2 * heatWeight g x t y) +
            (4 * t ^ 2 / (16 * t ^ 4)) * heatWeight g x t y := by
      ext y
      ring
    rw [heq]
    exact (((hint_4.const_mul _).sub (hint_2i.const_mul _)).sub (hint_2j.const_mul _)).add
      (hint_w.const_mul _)
  have hint_rhs : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 / (16 * t ^ 4)) *
          heatWeight g x t y + (1 / (4 * t ^ 2)) * heatWeight g x t y := by
    have h1 : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
        ((x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 / (16 * t ^ 4)) *
          heatWeight g x t y := by
      convert hint_4.const_mul (1 / (16 * t ^ 4)) using 1
      ext y
      ring
    exact h1.add (hint_w.const_mul _)
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin n),
      (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
        (16 * t ^ 4)) * heatWeight g x t y ≤
      ((x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 / (16 * t ^ 4)) *
          heatWeight g x t y + (1 / (4 * t ^ 2)) * heatWeight g x t y := by
    intro y
    have hw : 0 ≤ heatWeight g x t y :=
      heatWeight_nonneg hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x y
    have hdiff : ((x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 / (16 * t ^ 4) +
        1 / (4 * t ^ 2)) -
        ((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
          (16 * t ^ 4) =
        ((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 3) := by
      field_simp [ht.ne']
      ring
    have hnonneg : 0 ≤ ((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 3) :=
      div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
    nlinarith
  have h1 : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 / (16 * t ^ 4)) *
        heatWeight g x t y := by
    convert hint_4.const_mul (1 / (16 * t ^ 4)) using 1
    ext y
    ring
  calc ∫ y : EuclideanSpace ℝ (Fin n),
        (((x.ofLp i - y.ofLp i) ^ 2 - 2 * t) * ((x.ofLp j - y.ofLp j) ^ 2 - 2 * t) /
          (16 * t ^ 4)) * heatWeight g x t y
      ≤ ∫ y : EuclideanSpace ℝ (Fin n),
          (((x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 / (16 * t ^ 4)) *
            heatWeight g x t y + (1 / (4 * t ^ 2)) * heatWeight g x t y) :=
        integral_mono hint_lhs hint_rhs hpoint
    _ = (∫ y : EuclideanSpace ℝ (Fin n),
          ((x.ofLp i - y.ofLp i) ^ 2 * (x.ofLp j - y.ofLp j) ^ 2 / (16 * t ^ 4)) *
            heatWeight g x t y) + 1 / (4 * t ^ 2) := by
        rw [integral_add h1 (hint_w.const_mul _), integral_const_mul,
          integral_heatWeight_eq_one hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x, mul_one]

end Papers.arxiv_2312_16181
