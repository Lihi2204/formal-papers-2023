/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Cauchy Principal-Value Hilbert Transform and Hardy Projection

This module formalizes the symmetric Cauchy principal-value Hilbert transform (Eq. (1)) and
Hardy projection operator $P^+ = \frac{1}{2}(1 - i H)$ (Eq. (17)) from Jinbing Chen and
Dmitry E. Pelinovsky, *Bright and dark breathers of the Benjamin–Ono equation on the traveling
periodic background* (`arXiv:2312.10268v1`), together with complex-analytic Hardy boundary-value
formulas on the closed upper and lower half-planes.

## Main declarations

- `Papers.arxiv_2312_10268.hilbertTrunc`: symmetric truncated principal-value integral
  $\frac{1}{\pi} \int_0^R \frac{f(x + t) - f(x - t)}{t}\,dt$.
- `Papers.arxiv_2312_10268.HasHilbertPVAt`, `Papers.arxiv_2312_10268.HasHilbertPV`,
  `Papers.arxiv_2312_10268.hilbertPV`: pointwise and global convergence of the principal-value
  Hilbert transform $H(f)(x) = \frac{1}{\pi}\,\mathrm{p.v.}\int_{-\infty}^{\infty}
  \frac{f(y)\,dy}{y - x}$ (Eq. (1)).
- `Papers.arxiv_2312_10268.projPlus`: Hardy projection $P^+ = \frac{1}{2}(1 - i H)$ (Eq. (17)).
- `Papers.arxiv_2312_10268.hasHilbertPV_of_upperHalfPlane` and
  `Papers.arxiv_2312_10268.hasHilbertPV_of_lowerHalfPlane`: principal-value Hilbert transform
  formulas for functions extending holomorphically to the closed upper or lower half-plane with
  uniform $O(1/(1 + |y|))$ decay toward a boundary constant at infinity.

## Source correspondence

- `BObreathersRev.tex`, lines 107–111 (Eq. (1)), lines 333–339
  (Eq. (17)).
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology MeasureTheory Complex
open scoped ComplexConjugate

/-- The truncated symmetric Cauchy principal-value Hilbert transform of `f : ℝ → E` at point
`x : ℝ` and outer radius `R : ℝ`:
`π⁻¹ • ∫ t in (0 : ℝ)..R, t⁻¹ • (f (x + t) - f (x - t))`. -/
@[expose] noncomputable def hilbertTrunc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x R : ℝ) : E :=
  Real.pi⁻¹ • ∫ t in (0 : ℝ)..R, t⁻¹ • (f (x + t) - f (x - t))

theorem hilbertTrunc_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x R : ℝ) :
    hilbertTrunc f x R = Real.pi⁻¹ • ∫ t in (0 : ℝ)..R, t⁻¹ • (f (x + t) - f (x - t)) :=
  rfl

@[simp]
theorem hilbertTrunc_real (f : ℝ → ℝ) (x R : ℝ) :
    hilbertTrunc f x R = Real.pi⁻¹ * ∫ t in (0 : ℝ)..R, (f (x + t) - f (x - t)) / t := by
  simp only [hilbertTrunc_def, smul_eq_mul, div_eq_inv_mul]

@[simp]
theorem hilbertTrunc_complex (f : ℝ → ℂ) (x R : ℝ) :
    hilbertTrunc f x R =
      (Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..R, (f (x + t) - f (x - t)) / (t : ℂ) := by
  simp only [hilbertTrunc_def, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- Pointwise convergence of the symmetric Cauchy principal-value Hilbert transform of `f` at `x`
to the value `v` as `R → +∞`, together with interval integrability of the symmetric difference
quotient `t ↦ t⁻¹ • (f (x + t) - f (x - t))` on `[0, R]` for every `R > 0`. -/
def HasHilbertPVAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) (v : E) : Prop :=
  (∀ R : ℝ, 0 < R →
    IntervalIntegrable (fun t : ℝ ↦ t⁻¹ • (f (x + t) - f (x - t))) volume 0 R) ∧
  Tendsto (hilbertTrunc f x) atTop (𝓝 v)

theorem hasHilbertPVAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) (v : E) :
    HasHilbertPVAt f x v ↔
      (∀ R : ℝ, 0 < R →
        IntervalIntegrable (fun t : ℝ ↦ t⁻¹ • (f (x + t) - f (x - t))) volume 0 R) ∧
      Tendsto (hilbertTrunc f x) atTop (𝓝 v) :=
  Iff.rfl

theorem HasHilbertPVAt.intervalIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} {v : E} (h : HasHilbertPVAt f x v) {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (fun t : ℝ ↦ t⁻¹ • (f (x + t) - f (x - t))) volume 0 R :=
  h.1 R hR

theorem HasHilbertPVAt.tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} {v : E} (h : HasHilbertPVAt f x v) :
    Tendsto (hilbertTrunc f x) atTop (𝓝 v) :=
  h.2

example : ∀ v : ℝ, ¬ HasHilbertPVAt (fun y : ℝ ↦ if 0 < y then (1 : ℝ) else 0) 0 v := by
  intro v hv
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 := by
    refine (hv.intervalIntegrable (R := 1) zero_lt_one).congr fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hpos : 0 < t := ht.1
    have hneg : ¬ t < 0 := not_lt_of_gt ht.1
    simp [hpos, hneg]
  rw [intervalIntegrable_inv_iff] at h1
  rcases h1 with h01 | h0
  · exact zero_ne_one h01
  · exact h0 left_mem_uIcc

/-- Global pointwise convergence of the symmetric Cauchy principal-value Hilbert transform
`H(f)(x) = (1/π) p.v. ∫_{-∞}^∞ f(y)/(y - x) dy` on `ℝ` to `Hf`. -/
def HasHilbertPV {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f Hf : ℝ → E) : Prop :=
  ∀ x : ℝ, HasHilbertPVAt f x (Hf x)

theorem hasHilbertPV_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f Hf : ℝ → E) :
    HasHilbertPV f Hf ↔ ∀ x : ℝ, HasHilbertPVAt f x (Hf x) :=
  Iff.rfl

/-- The symmetric Cauchy principal-value Hilbert transform `H(f)(x)`.
All theorems in this formalization pair `hilbertPV` with `HasHilbertPV` so that convergence of the
principal-value limit is always proved. -/
@[expose] noncomputable def hilbertPV {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) : E :=
  limUnder atTop (hilbertTrunc f x)

theorem hilbertPV_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) :
    hilbertPV f x = limUnder atTop (hilbertTrunc f x) :=
  rfl

/-- The Hardy projection operator `P^+ = (1/2)(1 - i H)` acting on `f : ℝ → ℂ`. -/
@[expose] noncomputable def projPlus (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * (f x - I * hilbertPV f x)

theorem projPlus_def (f : ℝ → ℂ) (x : ℝ) :
    projPlus f x = (2 : ℂ)⁻¹ * (f x - I * hilbertPV f x) :=
  rfl

theorem HasHilbertPVAt.hilbertPV_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} {v : E} (h : HasHilbertPVAt f x v) :
    hilbertPV f x = v :=
  h.tendsto.limUnder_eq

theorem HasHilbertPV.hilbertPV_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f Hf : ℝ → E} (h : HasHilbertPV f Hf) (x : ℝ) :
    hilbertPV f x = Hf x :=
  (h x).hilbertPV_eq

theorem HasHilbertPV.hilbertPV_eq_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f Hf : ℝ → E} (h : HasHilbertPV f Hf) :
    hilbertPV f = Hf :=
  funext h.hilbertPV_eq

theorem HasHilbertPV.projPlus_eq {f Hf : ℝ → ℂ} (h : HasHilbertPV f Hf) (x : ℝ) :
    projPlus f x = (2 : ℂ)⁻¹ * (f x - I * Hf x) := by
  rw [projPlus_def, h.hilbertPV_eq]

theorem hasHilbertPV_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    HasHilbertPV (fun _ : ℝ ↦ c) (fun _ : ℝ ↦ 0) := by
  intro x
  rw [hasHilbertPVAt_def]
  refine ⟨fun R _ ↦ ?_, ?_⟩
  · simp only [sub_self, smul_zero, intervalIntegrable_const]
  · have hEq : hilbertTrunc (fun _ : ℝ ↦ c) x = fun _ : ℝ ↦ 0 := by
      ext R
      rw [hilbertTrunc_def]
      simp only [sub_self, smul_zero, intervalIntegral.integral_zero]
    rw [hEq]
    exact tendsto_const_nhds

theorem HasHilbertPVAt.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} {v : E} (hf : HasHilbertPVAt f x v) :
    HasHilbertPVAt (fun y ↦ -f y) x (-v) := by
  rw [hasHilbertPVAt_def]
  have hInt : (fun t : ℝ ↦ t⁻¹ • (-f (x + t) - -f (x - t))) =
      fun t : ℝ ↦ -(t⁻¹ • (f (x + t) - f (x - t))) := by
    ext t
    have hsub : -f (x + t) - -f (x - t) = -(f (x + t) - f (x - t)) := by abel
    rw [hsub, smul_neg]
  refine ⟨fun R hR ↦ ?_, ?_⟩
  · rw [hInt]
    exact (hf.intervalIntegrable hR).neg
  · have hEq : hilbertTrunc (fun y ↦ -f y) x = fun R : ℝ ↦ -hilbertTrunc f x R := by
      ext R
      rw [hilbertTrunc_def, hilbertTrunc_def, hInt, intervalIntegral.integral_neg, smul_neg]
    rw [hEq]
    exact hf.tendsto.neg

theorem HasHilbertPV.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f Hf : ℝ → E} (hf : HasHilbertPV f Hf) :
    HasHilbertPV (fun y ↦ -f y) (fun y ↦ -Hf y) :=
  fun x ↦ (hf x).neg

theorem HasHilbertPVAt.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} {v : E} (c : ℝ) (hf : HasHilbertPVAt f x v) :
    HasHilbertPVAt (fun y ↦ c • f y) x (c • v) := by
  rw [hasHilbertPVAt_def]
  have hInt : (fun t : ℝ ↦ t⁻¹ • (c • f (x + t) - c • f (x - t))) =
      fun t : ℝ ↦ c • (t⁻¹ • (f (x + t) - f (x - t))) := by
    ext t; rw [← smul_sub, smul_comm]
  refine ⟨fun R hR ↦ ?_, ?_⟩
  · rw [hInt]
    exact (hf.intervalIntegrable hR).smul c
  · have hEq : hilbertTrunc (fun y ↦ c • f y) x = fun R : ℝ ↦ c • hilbertTrunc f x R := by
      ext R
      rw [hilbertTrunc_def, hilbertTrunc_def, hInt, intervalIntegral.integral_smul, smul_comm]
    rw [hEq]
    exact hf.tendsto.const_smul c

theorem HasHilbertPV.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f Hf : ℝ → E} (c : ℝ) (hf : HasHilbertPV f Hf) :
    HasHilbertPV (fun y ↦ c • f y) (fun y ↦ c • Hf y) :=
  fun x ↦ (hf x).const_smul c

theorem HasHilbertPVAt.const_mul {f : ℝ → ℂ} {x : ℝ} {v : ℂ} (c : ℂ)
    (hf : HasHilbertPVAt f x v) :
    HasHilbertPVAt (fun y ↦ c * f y) x (c * v) := by
  rw [hasHilbertPVAt_def]
  refine ⟨fun R hR ↦ ?_, ?_⟩
  · have hInt : (fun t : ℝ ↦ t⁻¹ • (c * f (x + t) - c * f (x - t))) =
        fun t : ℝ ↦ c * (t⁻¹ • (f (x + t) - f (x - t))) := by
      ext t
      simp only [Complex.real_smul]
      ring
    rw [hInt]
    exact (hf.intervalIntegrable hR).const_mul c
  · have hEq : hilbertTrunc (fun y ↦ c * f y) x =
        fun R : ℝ ↦ c * hilbertTrunc f x R := by
      ext R
      simp only [hilbertTrunc_complex]
      have hInt : (fun t : ℝ ↦ (c * f (x + t) - c * f (x - t)) / (t : ℂ)) =
          fun t : ℝ ↦ c * ((f (x + t) - f (x - t)) / (t : ℂ)) := by
        ext t; ring
      rw [hInt, intervalIntegral.integral_const_mul]
      ring
    rw [hEq]
    exact hf.tendsto.const_mul c

theorem HasHilbertPV.const_mul {f Hf : ℝ → ℂ} (c : ℂ) (hf : HasHilbertPV f Hf) :
    HasHilbertPV (fun y ↦ c * f y) (fun y ↦ c * Hf y) :=
  fun x ↦ (hf x).const_mul c

theorem HasHilbertPV.shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f Hf : ℝ → E} (hf : HasHilbertPV f Hf) (a : ℝ) :
    HasHilbertPV (fun y ↦ f (y - a)) (fun y ↦ Hf (y - a)) := by
  intro x
  rw [hasHilbertPVAt_def]
  have hInt : (fun t : ℝ ↦ t⁻¹ • (f (x + t - a) - f (x - t - a))) =
      fun t : ℝ ↦ t⁻¹ • (f (x - a + t) - f (x - a - t)) := by
    ext t
    have h1 : x + t - a = x - a + t := by ring
    have h2 : x - t - a = x - a - t := by ring
    rw [h1, h2]
  refine ⟨fun R hR ↦ ?_, ?_⟩
  · rw [hInt]
    exact (hf (x - a)).intervalIntegrable hR
  · have hEq : hilbertTrunc (fun y ↦ f (y - a)) x = hilbertTrunc f (x - a) := by
      ext R
      rw [hilbertTrunc_def, hilbertTrunc_def, hInt]
    rw [hEq]
    exact (hf (x - a)).tendsto

theorem HasHilbertPVAt.ofReal {f : ℝ → ℝ} {x : ℝ} {v : ℝ} (hf : HasHilbertPVAt f x v) :
    HasHilbertPVAt (fun y ↦ (f y : ℂ)) x (v : ℂ) := by
  rw [hasHilbertPVAt_def]
  have hInt : (fun t : ℝ ↦ t⁻¹ • ((f (x + t) : ℂ) - (f (x - t) : ℂ))) =
      fun t : ℝ ↦ Complex.ofRealLI (t⁻¹ • (f (x + t) - f (x - t))) := by
    ext t; simp
  refine ⟨fun R hR ↦ ?_, ?_⟩
  · rw [hInt]
    have hR' := hf.intervalIntegrable hR
    exact ⟨Complex.ofRealLI.toContinuousLinearMap.integrableOn_comp hR'.1,
      Complex.ofRealLI.toContinuousLinearMap.integrableOn_comp hR'.2⟩
  · have hEq : hilbertTrunc (fun y ↦ (f y : ℂ)) x =
        fun R : ℝ ↦ (hilbertTrunc (E := ℝ) f x R : ℂ) := by
      ext R
      change hilbertTrunc (fun y ↦ (f y : ℂ)) x R =
        Complex.ofRealLI (hilbertTrunc (E := ℝ) f x R)
      rw [hilbertTrunc_def, hilbertTrunc_def, Complex.ofRealLI.map_smul]
      congr 1
      rw [hInt, Complex.ofRealLI.intervalIntegral_comp_comm]
    rw [hEq]
    exact (Complex.continuous_ofReal.tendsto v).comp hf.tendsto

theorem HasHilbertPV.ofReal {f Hf : ℝ → ℝ} (hf : HasHilbertPV f Hf) :
    HasHilbertPV (fun y ↦ (f y : ℂ)) (fun y ↦ (Hf y : ℂ)) :=
  fun x ↦ (hf x).ofReal

/-- If `f : ℝ → ℂ` is real-valued (`∀ y, (f y).im = 0`), then `HasHilbertPVAt f x v` implies
`HasHilbertPVAt (fun y ↦ (f y).re) x v.re`. -/
theorem HasHilbertPVAt.re_of_im_eq_zero {f : ℝ → ℂ} {x : ℝ} {v : ℂ}
    (him : ∀ y : ℝ, (f y).im = 0) (hf : HasHilbertPVAt f x v) :
    HasHilbertPVAt (fun y ↦ (f y).re) x v.re := by
  rw [hasHilbertPVAt_def]
  have hcoe : ∀ y : ℝ, ((f y).re : ℂ) = f y := fun y ↦ Complex.ext rfl (him y).symm
  have hInt : (fun t : ℝ ↦ t⁻¹ • ((f (x + t)).re - (f (x - t)).re)) =
      fun t : ℝ ↦ Complex.reCLM (t⁻¹ • (f (x + t) - f (x - t))) := by
    ext t; simp
  refine ⟨fun R hR ↦ ?_, ?_⟩
  · rw [hInt]
    have hR' := hf.intervalIntegrable hR
    exact ⟨Complex.reCLM.integrableOn_comp hR'.1, Complex.reCLM.integrableOn_comp hR'.2⟩
  · have hEq : hilbertTrunc (fun y ↦ (f y).re) x =
        fun R : ℝ ↦ (hilbertTrunc f x R).re := by
      ext R
      have h1 : (hilbertTrunc (E := ℝ) (fun y ↦ (f y).re) x R : ℂ) = hilbertTrunc f x R := by
        change Complex.ofRealLI (hilbertTrunc (E := ℝ) (fun y ↦ (f y).re) x R) = hilbertTrunc f x R
        rw [hilbertTrunc_def, hilbertTrunc_def, Complex.ofRealLI.map_smul,
          ← Complex.ofRealLI.intervalIntegral_comp_comm]
        congr 1; apply intervalIntegral.integral_congr; intro t _
        simp [hcoe]
      exact congrArg Complex.re h1
    rw [hEq]
    exact (Complex.continuous_re.tendsto v).comp hf.tendsto

theorem HasHilbertPV.re_of_im_eq_zero {f Hf : ℝ → ℂ}
    (him : ∀ y : ℝ, (f y).im = 0) (hf : HasHilbertPV f Hf) :
    HasHilbertPV (fun y ↦ (f y).re) (fun y ↦ (Hf y).re) :=
  fun x ↦ (hf x).re_of_im_eq_zero him

/-- If `f` is continuous on `ℝ` and differentiable at `x`, then `t ↦ t⁻¹ • (f (x + t) - f (x - t))`
is interval-integrable on `[0, R]` for every `R : ℝ`. -/
theorem intervalIntegrable_hilbertKernel {f : ℝ → ℂ} {x : ℝ}
    (hcont : Continuous f) (hdiff : DifferentiableAt ℝ f x) (R : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (t : ℂ)⁻¹ * (f (x + t) - f (x - t))) volume 0 R := by
  let g₁ : ℝ → ℂ := dslope (fun t : ℝ ↦ f (x + t)) 0
  let g₂ : ℝ → ℂ := dslope (fun t : ℝ ↦ f (x - t)) 0
  have hg₁ : Continuous g₁ := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [continuousAt_dslope_same]
      have h0 : DifferentiableAt ℝ f (x + 0) := by simpa using hdiff
      exact DifferentiableAt.comp (0 : ℝ) h0 (differentiableAt_id.const_add x)
    · rw [continuousAt_dslope_of_ne ht]
      exact (hcont.comp (continuous_const.add continuous_id)).continuousAt
  have hg₂ : Continuous g₂ := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [continuousAt_dslope_same]
      have h0 : DifferentiableAt ℝ f (x - 0) := by simpa using hdiff
      exact DifferentiableAt.comp (0 : ℝ) h0
        ((differentiableAt_const x).sub differentiableAt_id)
    · rw [continuousAt_dslope_of_ne ht]
      exact (hcont.comp (continuous_const.sub continuous_id)).continuousAt
  have hInt : IntervalIntegrable (fun t : ℝ ↦ g₁ t - g₂ t) volume 0 R :=
    (hg₁.sub hg₂).intervalIntegrable 0 R
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  refine hInt.congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hae] with t ht
  simp only [g₁, g₂, dslope_of_ne _ ht, slope_def_module, sub_zero, add_zero]
  rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_inv]
  ring

theorem HasHilbertPVAt.re {f : ℝ → ℂ} {x : ℝ} {v : ℂ}
    (hf_cont : Continuous f) (hf_diff : DifferentiableAt ℝ f x)
    (hf : HasHilbertPVAt f x v) :
    HasHilbertPVAt (fun y ↦ (f y).re) x v.re := by
  rw [hasHilbertPVAt_def]
  have hInt : (fun t : ℝ ↦ t⁻¹ • ((f (x + t)).re - (f (x - t)).re)) =
      fun t : ℝ ↦ Complex.reCLM (t⁻¹ • (f (x + t) - f (x - t))) := by
    ext t; simp
  have hIntble : ∀ R : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ t⁻¹ • (f (x + t) - f (x - t))) volume 0 R := by
    intro R
    simpa only [Complex.real_smul, Complex.ofReal_inv] using
      intervalIntegrable_hilbertKernel hf_cont hf_diff R
  refine ⟨fun R _ ↦ ?_, ?_⟩
  · rw [hInt]
    exact ⟨Complex.reCLM.integrableOn_comp (hIntble R).1,
      Complex.reCLM.integrableOn_comp (hIntble R).2⟩
  · have hEq : hilbertTrunc (fun y ↦ (f y).re) x =
        fun R : ℝ ↦ (hilbertTrunc f x R).re := by
      ext R
      change hilbertTrunc (fun y ↦ (f y).re) x R = Complex.reCLM (hilbertTrunc f x R)
      rw [hilbertTrunc_def, hilbertTrunc_def, Complex.reCLM.map_smul]
      congr 1
      rw [hInt, Complex.reCLM.intervalIntegral_comp_comm (hIntble R)]
    rw [hEq]
    exact (Complex.continuous_re.tendsto v).comp hf.tendsto

theorem HasHilbertPV.re {f Hf : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_diff : Differentiable ℝ f) (hf : HasHilbertPV f Hf) :
    HasHilbertPV (fun y ↦ (f y).re) (fun y ↦ (Hf y).re) :=
  fun x ↦ (hf x).re hf_cont (hf_diff x)

theorem HasHilbertPVAt.im {f : ℝ → ℂ} {x : ℝ} {v : ℂ}
    (hf_cont : Continuous f) (hf_diff : DifferentiableAt ℝ f x)
    (hf : HasHilbertPVAt f x v) :
    HasHilbertPVAt (fun y ↦ (f y).im) x v.im := by
  rw [hasHilbertPVAt_def]
  have hInt : (fun t : ℝ ↦ t⁻¹ • ((f (x + t)).im - (f (x - t)).im)) =
      fun t : ℝ ↦ Complex.imCLM (t⁻¹ • (f (x + t) - f (x - t))) := by
    ext t; simp
  have hIntble : ∀ R : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ t⁻¹ • (f (x + t) - f (x - t))) volume 0 R := by
    intro R
    simpa only [Complex.real_smul, Complex.ofReal_inv] using
      intervalIntegrable_hilbertKernel hf_cont hf_diff R
  refine ⟨fun R _ ↦ ?_, ?_⟩
  · rw [hInt]
    exact ⟨Complex.imCLM.integrableOn_comp (hIntble R).1,
      Complex.imCLM.integrableOn_comp (hIntble R).2⟩
  · have hEq : hilbertTrunc (fun y ↦ (f y).im) x =
        fun R : ℝ ↦ (hilbertTrunc f x R).im := by
      ext R
      change hilbertTrunc (fun y ↦ (f y).im) x R = Complex.imCLM (hilbertTrunc f x R)
      rw [hilbertTrunc_def, hilbertTrunc_def, Complex.imCLM.map_smul]
      congr 1
      rw [hInt, Complex.imCLM.intervalIntegral_comp_comm (hIntble R)]
    rw [hEq]
    exact (Complex.continuous_im.tendsto v).comp hf.tendsto

theorem HasHilbertPV.im {f Hf : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_diff : Differentiable ℝ f) (hf : HasHilbertPV f Hf) :
    HasHilbertPV (fun y ↦ (f y).im) (fun y ↦ (Hf y).im) :=
  fun x ↦ (hf x).im hf_cont (hf_diff x)

theorem HasHilbertPVAt.add {f g : ℝ → ℂ} {x : ℝ} {vf vg : ℂ}
    (hf_cont : Continuous f) (hf_diff : DifferentiableAt ℝ f x)
    (hg_cont : Continuous g) (hg_diff : DifferentiableAt ℝ g x)
    (hf : HasHilbertPVAt f x vf) (hg : HasHilbertPVAt g x vg) :
    HasHilbertPVAt (fun y ↦ f y + g y) x (vf + vg) := by
  rw [hasHilbertPVAt_def]
  have hInt : (fun t : ℝ ↦ (t : ℂ)⁻¹ * (f (x + t) + g (x + t) - (f (x - t) + g (x - t)))) =
      fun t : ℝ ↦ (t : ℂ)⁻¹ * (f (x + t) - f (x - t)) +
        (t : ℂ)⁻¹ * (g (x + t) - g (x - t)) := by
    ext t; ring
  refine ⟨fun R _ ↦ ?_, ?_⟩
  · have hInt' : (fun t : ℝ ↦ t⁻¹ • (f (x + t) + g (x + t) - (f (x - t) + g (x - t)))) =
        fun t : ℝ ↦ (t : ℂ)⁻¹ * (f (x + t) - f (x - t)) +
          (t : ℂ)⁻¹ * (g (x + t) - g (x - t)) := by
      ext t
      simp only [Complex.real_smul, Complex.ofReal_inv]
      ring
    rw [hInt']
    exact (intervalIntegrable_hilbertKernel hf_cont hf_diff R).add
      (intervalIntegrable_hilbertKernel hg_cont hg_diff R)
  · have hEq : hilbertTrunc (fun y ↦ f y + g y) x =
        fun R : ℝ ↦ hilbertTrunc f x R + hilbertTrunc g x R := by
      ext R
      simp only [hilbertTrunc_complex, div_eq_inv_mul]
      rw [hInt, intervalIntegral.integral_add
        (intervalIntegrable_hilbertKernel hf_cont hf_diff R)
        (intervalIntegrable_hilbertKernel hg_cont hg_diff R), mul_add]
    rw [hEq]
    exact hf.tendsto.add hg.tendsto

theorem HasHilbertPV.add {f Hf g Hg : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_diff : Differentiable ℝ f)
    (hg_cont : Continuous g) (hg_diff : Differentiable ℝ g)
    (hf : HasHilbertPV f Hf) (hg : HasHilbertPV g Hg) :
    HasHilbertPV (fun y ↦ f y + g y) (fun y ↦ Hf y + Hg y) :=
  fun x ↦ (hf x).add hf_cont (hf_diff x) hg_cont (hg_diff x) (hg x)

theorem HasHilbertPVAt.sub {f g : ℝ → ℂ} {x : ℝ} {vf vg : ℂ}
    (hf_cont : Continuous f) (hf_diff : DifferentiableAt ℝ f x)
    (hg_cont : Continuous g) (hg_diff : DifferentiableAt ℝ g x)
    (hf : HasHilbertPVAt f x vf) (hg : HasHilbertPVAt g x vg) :
    HasHilbertPVAt (fun y ↦ f y - g y) x (vf - vg) := by
  have hneg_cont : Continuous (fun y ↦ -g y) := hg_cont.neg
  have hneg_diff : DifferentiableAt ℝ (fun y ↦ -g y) x := hg_diff.neg
  simpa only [sub_eq_add_neg] using
    hf.add hf_cont hf_diff hneg_cont hneg_diff hg.neg

theorem HasHilbertPV.sub {f Hf g Hg : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_diff : Differentiable ℝ f)
    (hg_cont : Continuous g) (hg_diff : Differentiable ℝ g)
    (hf : HasHilbertPV f Hf) (hg : HasHilbertPV g Hg) :
    HasHilbertPV (fun y ↦ f y - g y) (fun y ↦ Hf y - Hg y) :=
  fun x ↦ (hf x).sub hf_cont (hf_diff x) hg_cont (hg_diff x) (hg x)

private theorem neg_I_mul_mem_slitPlane_of_im_nonneg {w : ℂ} (hw : w ≠ 0) (him : 0 ≤ w.im) :
    -I * w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hre : (-I * w).re = w.im := by simp
  have him' : (-I * w).im = -w.re := by simp
  rw [hre, him']
  rcases lt_or_eq_of_le him with hlt | heq
  · exact Or.inl hlt
  · right
    intro hre0
    apply hw
    exact Complex.ext (neg_eq_zero.mp hre0) heq.symm

private theorem hasDerivAt_clog_neg_I_mul {w : ℂ} (hw : w ≠ 0) (him : 0 ≤ w.im) :
    HasDerivAt (fun z : ℂ ↦ Complex.log (-I * z)) w⁻¹ w := by
  have h1 : HasDerivAt (fun z : ℂ ↦ -I * z) (-I) w := by
    simpa using (hasDerivAt_id w).const_mul (-I)
  have h2 := h1.clog (neg_I_mul_mem_slitPlane_of_im_nonneg hw him)
  have h3 : -I / (-I * w) = w⁻¹ := by
    have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
    rw [div_mul_eq_div_div, div_self hI, one_div]
  rwa [h3] at h2

private theorem rect_upper_edges_inv_integral {R : ℝ} (hR : 0 < R) :
    (∫ t in (-R)..R, ((t : ℂ) + (R : ℂ) * I)⁻¹) -
      I * (∫ y in (0 : ℝ)..R, ((R : ℂ) + (y : ℂ) * I)⁻¹) +
      I * (∫ y in (0 : ℝ)..R, (-(R : ℂ) + (y : ℂ) * I)⁻¹) = -(Real.pi : ℂ) * I := by
  have hTop : (∫ t in (-R)..R, ((t : ℂ) + (R : ℂ) * I)⁻¹) =
      Complex.log (-I * ((R : ℂ) + (R : ℂ) * I)) -
        Complex.log (-I * ((-R : ℝ) + (R : ℂ) * I)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Complex.log (-I * ((t : ℂ) + (R : ℂ) * I)))
      (f' := fun t : ℝ ↦ ((t : ℂ) + (R : ℂ) * I)⁻¹) ?_ ?_
    · intro t _
      have hw : ((t : ℂ) + (R : ℂ) * I) ≠ 0 := by
        intro h0
        have : ((t : ℂ) + (R : ℂ) * I).im = 0 := by rw [h0, zero_im]
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero] at this
        linarith
      have him : 0 ≤ ((t : ℂ) + (R : ℂ) * I).im := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero]
        linarith
      have h_inner : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (R : ℂ) * I) 1 t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_id t)).add_const ((R : ℂ) * I)
      rw [← mul_one (((t : ℂ) + (R : ℂ) * I)⁻¹)]
      exact (hasDerivAt_clog_neg_I_mul hw him).comp t h_inner
    · refine ContinuousOn.intervalIntegrable ?_
      intro t _
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.inv₀ (by fun_prop) ?_
      intro h0
      have : ((t : ℂ) + (R : ℂ) * I).im = 0 := by rw [h0, zero_im]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero] at this
      linarith
  have hRight : I * (∫ y in (0 : ℝ)..R, ((R : ℂ) + (y : ℂ) * I)⁻¹) =
      Complex.log (-I * ((R : ℂ) + (R : ℂ) * I)) -
        Complex.log (-I * ((R : ℂ) + ((0 : ℝ) : ℂ) * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ Complex.log (-I * ((R : ℂ) + (y : ℂ) * I)))
      (f' := fun y : ℝ ↦ I * ((R : ℂ) + (y : ℂ) * I)⁻¹) ?_ ?_
    · intro y hy
      rw [uIcc_of_le hR.le] at hy
      have hw : ((R : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro h0
        have : ((R : ℂ) + (y : ℂ) * I).re = 0 := by rw [h0, zero_re]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero] at this
        linarith
      have him : 0 ≤ ((R : ℂ) + (y : ℂ) * I).im := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero]
        linarith [hy.1]
      have h_inner : HasDerivAt (fun s : ℝ ↦ (R : ℂ) + (s : ℂ) * I) I y := by
        simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
          (hasDerivAt_id y)).mul_const I).const_add (R : ℂ)
      rw [mul_comm I]
      exact (hasDerivAt_clog_neg_I_mul hw him).comp y h_inner
    · refine ContinuousOn.intervalIntegrable ?_
      intro y _
      refine ContinuousAt.continuousWithinAt ?_
      refine continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) ?_)
      intro h0
      have : ((R : ℂ) + (y : ℂ) * I).re = 0 := by rw [h0, zero_re]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at this
      linarith
  have hLeft : I * (∫ y in (0 : ℝ)..R, (-(R : ℂ) + (y : ℂ) * I)⁻¹) =
      Complex.log (-I * (-(R : ℂ) + (R : ℂ) * I)) -
        Complex.log (-I * (-(R : ℂ) + ((0 : ℝ) : ℂ) * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ Complex.log (-I * (-(R : ℂ) + (y : ℂ) * I)))
      (f' := fun y : ℝ ↦ I * (-(R : ℂ) + (y : ℂ) * I)⁻¹) ?_ ?_
    · intro y hy
      rw [uIcc_of_le hR.le] at hy
      have hw : (-(R : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro h0
        have : (-(R : ℂ) + (y : ℂ) * I).re = 0 := by rw [h0, zero_re]
        simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero] at this
        linarith
      have him : 0 ≤ (-(R : ℂ) + (y : ℂ) * I).im := by
        simp only [add_im, neg_im, ofReal_im, neg_zero, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero]
        linarith [hy.1]
      have h_inner : HasDerivAt (fun s : ℝ ↦ -(R : ℂ) + (s : ℂ) * I) I y := by
        simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
          (hasDerivAt_id y)).mul_const I).const_add (-(R : ℂ))
      rw [mul_comm I]
      exact (hasDerivAt_clog_neg_I_mul hw him).comp y h_inner
    · refine ContinuousOn.intervalIntegrable ?_
      intro y _
      refine ContinuousAt.continuousWithinAt ?_
      refine continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) ?_)
      intro h0
      have : (-(R : ℂ) + (y : ℂ) * I).re = 0 := by rw [h0, zero_re]
      simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at this
      linarith
  rw [hTop, hRight, hLeft]
  simp only [ofReal_neg, ofReal_zero, zero_mul, add_zero, mul_neg, neg_mul, neg_neg]
  have hlog1 : Complex.log (-(I * (R : ℂ))) = (Real.log R : ℂ) - (Real.pi : ℂ) / 2 * I := by
    rw [mul_comm I (R : ℂ), ← mul_neg, Complex.log_ofReal_mul hR (by simp),
      Complex.log_neg_I]
    ring
  have hlog2 : Complex.log (I * (R : ℂ)) = (Real.log R : ℂ) + (Real.pi : ℂ) / 2 * I := by
    rw [mul_comm I (R : ℂ), Complex.log_ofReal_mul hR I_ne_zero, Complex.log_I]
  rw [hlog1, hlog2]
  ring

/-- **Upper Half-Plane Hardy Principal-Value Theorem**:
If `G : ℂ → ℂ` is complex differentiable at every point of the closed upper half-plane
`{z ∈ ℂ | 0 ≤ z.im}` and approaches `c_inf : ℂ` uniformly in `u = z.re` at rate
`‖G (u + y * I) - c_inf‖ ≤ C / (1 + y)` for `y ≥ 0`, then the symmetric Cauchy principal-value
Hilbert transform of `x ↦ G x` converges at every `x : ℝ` to `I * (G x - c_inf)`. -/
theorem hasHilbertPV_of_upperHalfPlane {G : ℂ → ℂ} {c_inf : ℂ} {C : ℝ}
    (hDiff : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ G z)
    (hC : 0 ≤ C)
    (hDecay : ∀ u y : ℝ, 0 ≤ y → ‖G ((u : ℂ) + (y : ℂ) * I) - c_inf‖ ≤ C / (1 + y)) :
    HasHilbertPV (fun x : ℝ ↦ G x) (fun x : ℝ ↦ I * (G x - c_inf)) := by
  intro x
  rw [hasHilbertPVAt_def]
  have hG_diff : ∀ u : ℝ, DifferentiableAt ℝ (fun y : ℝ ↦ G y) u := fun u ↦
    ((hDiff (u : ℂ) (by simp)).restrictScalars ℝ).comp u Complex.ofRealCLM.differentiableAt
  have hG_cont : Continuous (fun y : ℝ ↦ G y) := Differentiable.continuous hG_diff
  have hIntble : ∀ R : ℝ, 0 < R →
      IntervalIntegrable (fun t : ℝ ↦ t⁻¹ • (G (x + t : ℝ) - G (x - t : ℝ))) volume 0 R := by
    intro R _
    simpa only [Complex.real_smul, Complex.ofReal_inv] using
      intervalIntegrable_hilbertKernel hG_cont (hG_diff x) R
  refine ⟨hIntble, ?_⟩
  let f : ℂ → ℂ := fun w ↦ G ((x : ℂ) + w)
  let K : ℂ → ℂ := dslope f 0
  let E : ℂ → ℂ := fun w ↦ w⁻¹ * (f w - c_inf)
  have hf_diff : ∀ w : ℂ, 0 ≤ w.im → DifferentiableAt ℂ f w := by
    intro w hw
    have hxim : 0 ≤ ((x : ℂ) + w).im := by simp [hw]
    exact (hDiff ((x : ℂ) + w) hxim).comp w (differentiableAt_id.const_add (x : ℂ))
  have hK_cont : ∀ w : ℂ, 0 ≤ w.im → ContinuousAt K w := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hne
    · exact continuousAt_dslope_same.mpr (hf_diff 0 le_rfl)
    · exact ((differentiableAt_dslope_of_ne hne).mpr (hf_diff w hw)).continuousAt
  have hE_cont : ∀ w : ℂ, 0 ≤ w.im → w ≠ 0 → ContinuousAt E w := by
    intro w hw hne
    exact (continuousAt_inv₀ hne).mul ((hf_diff w hw).continuousAt.sub continuousAt_const)
  have h_line_horiz : ∀ c : ℂ, Continuous (fun t : ℝ ↦ (t : ℂ) + c) := by fun_prop
  have h_line_vert : ∀ c : ℂ, Continuous (fun y : ℝ ↦ c + (y : ℂ) * I) := by fun_prop
  have hBound : ∀ R : ℝ, 1 ≤ R →
      ‖hilbertTrunc (fun u : ℝ ↦ G u) x R - I * (G x - c_inf)‖ ≤
        Real.pi⁻¹ * (6 * C / Real.sqrt R) := by
    intro R hR1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hz_re : (-(R : ℂ)).re = -R := by simp
    have hz_im : (-(R : ℂ)).im = 0 := by simp
    have hw_re : ((R : ℂ) + (R : ℂ) * I).re = R := by simp
    have hw_im : ((R : ℂ) + (R : ℂ) * I).im = R := by simp
    have hRect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      K (-(R : ℂ)) ((R : ℂ) + (R : ℂ) * I) ?_ ?_
    swap
    · rw [hz_re, hz_im, hw_re, hw_im]
      intro w hw
      refine (hK_cont w ?_).continuousWithinAt
      have him : w.im ∈ uIcc 0 R := hw.2
      rw [uIcc_of_le hR.le] at him
      exact him.1
    swap
    · rw [hz_re, hz_im, hw_re, hw_im]
      intro w hw
      refine DifferentiableAt.differentiableWithinAt ?_
      have him : w.im ∈ Ioo (min 0 R) (max 0 R) := hw.2
      rw [min_eq_left hR.le, max_eq_right hR.le] at him
      have hne : w ≠ 0 := by
        intro h0
        have : w.im = 0 := by rw [h0, zero_im]
        linarith [him.1]
      exact (differentiableAt_dslope_of_ne hne).mpr (hf_diff w him.1.le)
    rw [hz_re, hz_im, hw_re, hw_im] at hRect
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_neg] at hRect
    have hK_int : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ K (t : ℂ)) volume a b := by
      intro a b
      refine ContinuousOn.intervalIntegrable fun t _ ↦ ?_
      exact ((hK_cont (t : ℂ) (by simp)).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have hK_neg_int : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ K (-(t : ℂ))) volume a b := by
      intro a b
      refine ContinuousOn.intervalIntegrable fun t _ ↦ ?_
      have hc : Continuous (fun s : ℝ ↦ -(s : ℂ)) := by fun_prop
      exact (ContinuousAt.comp (g := K) (f := fun s : ℝ ↦ -(s : ℂ))
        (hK_cont (-(t : ℂ)) (by simp)) hc.continuousAt).continuousWithinAt
    have hBot : (∫ t in (-R)..R, K (t : ℂ)) =
        ∫ t in (0 : ℝ)..R, (G ((x + t : ℝ) : ℂ) - G ((x - t : ℝ) : ℂ)) / (t : ℂ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hK_int (-R) 0) (hK_int 0 R)]
      have hneg := intervalIntegral.integral_comp_neg (fun t : ℝ ↦ K (t : ℂ)) (a := 0) (b := R)
      simp only [neg_zero, ofReal_neg] at hneg
      rw [← hneg, ← intervalIntegral.integral_add (hK_neg_int 0 R) (hK_int 0 R)]
      have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
      refine intervalIntegral.integral_congr_ae (hae.mono fun t ht _ ↦ ?_)
      have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
      have hntC : -(t : ℂ) ≠ 0 := neg_ne_zero.mpr htC
      simp only [K, f, dslope_of_ne _ htC, dslope_of_ne _ hntC, slope_def_field, sub_zero,
        add_zero, ofReal_add, ofReal_sub, ← sub_eq_add_neg]
      rw [div_neg]
      ring
    let c₀ : ℂ := G (x : ℂ) - c_inf
    have hK_split : ∀ w : ℂ, w ≠ 0 → K w = E w - c₀ * w⁻¹ := by
      intro w hw
      simp only [K, E, f, c₀, dslope_of_ne _ hw, slope_def_field, sub_zero, add_zero]
      ring
    have hTop_split : (∫ t in (-R)..R, K ((t : ℂ) + (R : ℂ) * I)) =
        (∫ t in (-R)..R, E ((t : ℂ) + (R : ℂ) * I)) -
          c₀ * ∫ t in (-R)..R, ((t : ℂ) + (R : ℂ) * I)⁻¹ := by
      have hne : ∀ t : ℝ, ((t : ℂ) + (R : ℂ) * I) ≠ 0 := by
        intro t h0
        have : ((t : ℂ) + (R : ℂ) * I).im = 0 := by rw [h0, zero_im]
        simp at this; linarith
      have him : ∀ t : ℝ, 0 ≤ ((t : ℂ) + (R : ℂ) * I).im := by
        intro t; simp [hR.le]
      have hEq : (fun t : ℝ ↦ K ((t : ℂ) + (R : ℂ) * I)) =
          fun t : ℝ ↦ E ((t : ℂ) + (R : ℂ) * I) - c₀ * ((t : ℂ) + (R : ℂ) * I)⁻¹ := by
        ext t; exact hK_split _ (hne t)
      rw [hEq, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
      · refine ContinuousOn.intervalIntegrable fun t _ ↦ ?_
        exact (ContinuousAt.comp (g := E) (f := fun t : ℝ ↦ (t : ℂ) + (R : ℂ) * I)
          (hE_cont _ (him t) (hne t))
          (h_line_horiz ((R : ℂ) * I)).continuousAt).continuousWithinAt
      · refine ContinuousOn.intervalIntegrable fun t _ ↦ ?_
        exact (continuousAt_const.mul
          (ContinuousAt.comp (g := Inv.inv) (f := fun t : ℝ ↦ (t : ℂ) + (R : ℂ) * I)
            (continuousAt_inv₀ (hne t))
            (h_line_horiz ((R : ℂ) * I)).continuousAt)).continuousWithinAt
    have hRight_split : (∫ y in (0 : ℝ)..R, K ((R : ℂ) + (y : ℂ) * I)) =
        (∫ y in (0 : ℝ)..R, E ((R : ℂ) + (y : ℂ) * I)) -
          c₀ * ∫ y in (0 : ℝ)..R, ((R : ℂ) + (y : ℂ) * I)⁻¹ := by
      have hne : ∀ y : ℝ, ((R : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro y h0
        have : ((R : ℂ) + (y : ℂ) * I).re = 0 := by rw [h0, zero_re]
        simp at this; linarith
      refine (intervalIntegral.integral_congr fun y _ ↦ hK_split _ (hne y)).trans ?_
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
      · refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
        rw [uIcc_of_le hR.le] at hy
        exact (ContinuousAt.comp (g := E) (f := fun y : ℝ ↦ (R : ℂ) + (y : ℂ) * I)
          (hE_cont _ (by simp [hy.1]) (hne y))
          (h_line_vert (R : ℂ)).continuousAt).continuousWithinAt
      · refine ContinuousOn.intervalIntegrable fun y _ ↦ ?_
        exact (continuousAt_const.mul
          (ContinuousAt.comp (g := Inv.inv) (f := fun y : ℝ ↦ (R : ℂ) + (y : ℂ) * I)
            (continuousAt_inv₀ (hne y))
            (h_line_vert (R : ℂ)).continuousAt)).continuousWithinAt
    have hLeft_split : (∫ y in (0 : ℝ)..R, K (-(R : ℂ) + (y : ℂ) * I)) =
        (∫ y in (0 : ℝ)..R, E (-(R : ℂ) + (y : ℂ) * I)) -
          c₀ * ∫ y in (0 : ℝ)..R, (-(R : ℂ) + (y : ℂ) * I)⁻¹ := by
      have hne : ∀ y : ℝ, (-(R : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro y h0
        have : (-(R : ℂ) + (y : ℂ) * I).re = 0 := by rw [h0, zero_re]
        simp at this; linarith
      refine (intervalIntegral.integral_congr fun y _ ↦ hK_split _ (hne y)).trans ?_
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
      · refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
        rw [uIcc_of_le hR.le] at hy
        exact (ContinuousAt.comp (g := E) (f := fun y : ℝ ↦ -(R : ℂ) + (y : ℂ) * I)
          (hE_cont _ (by simp [hy.1]) (hne y))
          (h_line_vert (-(R : ℂ))).continuousAt).continuousWithinAt
      · refine ContinuousOn.intervalIntegrable fun y _ ↦ ?_
        exact (continuousAt_const.mul
          (ContinuousAt.comp (g := Inv.inv) (f := fun y : ℝ ↦ -(R : ℂ) + (y : ℂ) * I)
            (continuousAt_inv₀ (hne y))
            (h_line_vert (-(R : ℂ))).continuousAt)).continuousWithinAt
    have hId : hilbertTrunc (fun u : ℝ ↦ G u) x R - I * (G x - c_inf) =
        (Real.pi : ℂ)⁻¹ * ((∫ t in (-R)..R, E ((t : ℂ) + (R : ℂ) * I)) -
          I * (∫ y in (0 : ℝ)..R, E ((R : ℂ) + (y : ℂ) * I)) +
          I * (∫ y in (0 : ℝ)..R, E (-(R : ℂ) + (y : ℂ) * I))) := by
      rw [hilbertTrunc_complex]
      have hInv := rect_upper_edges_inv_integral hR
      have hPi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [hBot, hTop_split, hRight_split, hLeft_split] at hRect
      have hAlg : (∫ t in (0 : ℝ)..R, (G ((x + t : ℝ) : ℂ) - G ((x - t : ℝ) : ℂ)) / (t : ℂ)) =
          c₀ * ((Real.pi : ℂ) * I) +
            ((∫ t in (-R)..R, E ((t : ℂ) + (R : ℂ) * I)) -
              I * (∫ y in (0 : ℝ)..R, E ((R : ℂ) + (y : ℂ) * I)) +
              I * (∫ y in (0 : ℝ)..R, E (-(R : ℂ) + (y : ℂ) * I))) := by
        linear_combination hRect - c₀ * hInv
      rw [hAlg]
      dsimp only [c₀]
      linear_combination (G (x : ℂ) - c_inf) * I * inv_mul_cancel₀ hPi
    have hNorm_ge_im : ∀ z : ℂ, |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm
    have hNorm_ge_re : ∀ z : ℂ, |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm
    have hTop_norm : ‖∫ t in (-R)..R, E ((t : ℂ) + (R : ℂ) * I)‖ ≤
        2 * C / Real.sqrt R := by
      have h1 : ‖∫ t in (-R)..R, E ((t : ℂ) + (R : ℂ) * I)‖ ≤
          (R⁻¹ * (C / (1 + R))) * |R - (-R)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
        dsimp only [E, f]
        rw [norm_mul, norm_inv]
        have h_add : (x : ℂ) + ((t : ℂ) + (R : ℂ) * I) = ((x + t : ℝ) : ℂ) + (R : ℂ) * I := by
          push_cast; ring
        rw [h_add]
        have h_im : R ≤ ‖(t : ℂ) + (R : ℂ) * I‖ := by
          have := hNorm_ge_im ((t : ℂ) + (R : ℂ) * I)
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add] at this
          rwa [abs_of_pos hR] at this
        have h_dec := hDecay (x + t) R hR.le
        gcongr
      have h2 : (R⁻¹ * (C / (1 + R))) * |R - (-R)| = 2 * C / (1 + R) := by
        rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
        field_simp
      rw [h2] at h1
      refine h1.trans ?_
      have hsqrt : Real.sqrt R ≤ 1 + R := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hR) hsqrt
    have hVert_norm : ∀ x₀ : ℝ, |x₀| = R →
        ‖∫ y in (0 : ℝ)..R, E ((x₀ : ℂ) + (y : ℂ) * I)‖ ≤ 2 * C / Real.sqrt R := by
      intro x₀ hx₀
      have hne : ∀ y : ℝ, ((x₀ : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro y h0
        have : |((x₀ : ℂ) + (y : ℂ) * I).re| = 0 := by rw [h0, zero_re, abs_zero]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, hx₀] at this
        linarith
      have hInt_ab : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
          IntervalIntegrable (fun y : ℝ ↦ E ((x₀ : ℂ) + (y : ℂ) * I)) volume a b := by
        intro a b ha hab
        refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
        rw [uIcc_of_le hab] at hy
        exact (ContinuousAt.comp (g := E) (f := fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * I)
          (hE_cont _ (by simp [le_trans ha hy.1]) (hne y))
          (h_line_vert (x₀ : ℂ)).continuousAt).continuousWithinAt
      have hsqrt_le : Real.sqrt R ≤ R := by
        rw [Real.sqrt_le_left hR.le]
        nlinarith
      have hsqrt_nonneg : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hInt_ab 0 (Real.sqrt R) le_rfl hsqrt_nonneg)
        (hInt_ab (Real.sqrt R) R hsqrt_nonneg hsqrt_le)]
      have hE_bound : ∀ y : ℝ, 0 ≤ y →
          ‖E ((x₀ : ℂ) + (y : ℂ) * I)‖ ≤ R⁻¹ * (C / (1 + y)) := by
        intro y hy
        dsimp only [E, f]
        rw [norm_mul, norm_inv]
        have h_add : (x : ℂ) + ((x₀ : ℂ) + (y : ℂ) * I) =
            ((x + x₀ : ℝ) : ℂ) + (y : ℂ) * I := by
          push_cast; ring
        rw [h_add]
        have h_re : R ≤ ‖(x₀ : ℂ) + (y : ℂ) * I‖ := by
          have := hNorm_ge_re ((x₀ : ℂ) + (y : ℂ) * I)
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, hx₀] at this
          exact this
        have h_dec := hDecay (x + x₀) y hy
        gcongr
      have hPart1 : ‖∫ y in (0 : ℝ)..Real.sqrt R, E ((x₀ : ℂ) + (y : ℂ) * I)‖ ≤
          C / Real.sqrt R := by
        have h1 : ‖∫ y in (0 : ℝ)..Real.sqrt R, E ((x₀ : ℂ) + (y : ℂ) * I)‖ ≤
            (R⁻¹ * C) * |Real.sqrt R - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
          rw [uIoc_of_le hsqrt_nonneg] at hy
          refine (hE_bound y hy.1.le).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR.le)
          exact div_le_self hC (by linarith [hy.1.le])
        rw [sub_zero, abs_of_nonneg hsqrt_nonneg] at h1
        refine h1.trans (le_of_eq ?_)
        have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR.le
        have hsq_pos : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
        rw [eq_div_iff hsq_pos]
        calc R⁻¹ * C * Real.sqrt R * Real.sqrt R
            = R⁻¹ * (Real.sqrt R * Real.sqrt R) * C := by ring
          _ = R⁻¹ * R * C := by rw [hsq]
          _ = C := by rw [inv_mul_cancel₀ hR.ne', one_mul]
      have hPart2 : ‖∫ y in Real.sqrt R..R, E ((x₀ : ℂ) + (y : ℂ) * I)‖ ≤
          C / Real.sqrt R := by
        have h1 : ‖∫ y in Real.sqrt R..R, E ((x₀ : ℂ) + (y : ℂ) * I)‖ ≤
            (R⁻¹ * (C / Real.sqrt R)) * |R - Real.sqrt R| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
          rw [uIoc_of_le hsqrt_le] at hy
          refine (hE_bound y (le_trans hsqrt_nonneg hy.1.le)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR.le)
          exact div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr hR) (by linarith [hy.1.le])
        rw [abs_of_nonneg (sub_nonneg.mpr hsqrt_le)] at h1
        refine h1.trans ?_
        calc (R⁻¹ * (C / Real.sqrt R)) * (R - Real.sqrt R)
            ≤ (R⁻¹ * (C / Real.sqrt R)) * R := by
              gcongr
              linarith
          _ = (R⁻¹ * R) * (C / Real.sqrt R) := by ring
          _ = C / Real.sqrt R := by rw [inv_mul_cancel₀ hR.ne', one_mul]
      calc ‖(∫ y in (0 : ℝ)..Real.sqrt R, E ((x₀ : ℂ) + (y : ℂ) * I)) +
              ∫ y in Real.sqrt R..R, E ((x₀ : ℂ) + (y : ℂ) * I)‖
          ≤ ‖∫ y in (0 : ℝ)..Real.sqrt R, E ((x₀ : ℂ) + (y : ℂ) * I)‖ +
              ‖∫ y in Real.sqrt R..R, E ((x₀ : ℂ) + (y : ℂ) * I)‖ := norm_add_le _ _
        _ ≤ C / Real.sqrt R + C / Real.sqrt R := add_le_add hPart1 hPart2
        _ = 2 * C / Real.sqrt R := by ring
    have hRight_norm : ‖∫ y in (0 : ℝ)..R, E ((R : ℂ) + (y : ℂ) * I)‖ ≤
        2 * C / Real.sqrt R := hVert_norm R (abs_of_pos hR)
    have hLeft_norm : ‖∫ y in (0 : ℝ)..R, E (-(R : ℂ) + (y : ℂ) * I)‖ ≤
        2 * C / Real.sqrt R := by
      simpa only [ofReal_neg] using hVert_norm (-R) (by rw [abs_neg, abs_of_pos hR])
    rw [hId, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
    calc ‖(∫ t in (-R)..R, E ((t : ℂ) + (R : ℂ) * I)) -
            I * (∫ y in (0 : ℝ)..R, E ((R : ℂ) + (y : ℂ) * I)) +
            I * (∫ y in (0 : ℝ)..R, E (-(R : ℂ) + (y : ℂ) * I))‖
        ≤ ‖(∫ t in (-R)..R, E ((t : ℂ) + (R : ℂ) * I)) -
            I * (∫ y in (0 : ℝ)..R, E ((R : ℂ) + (y : ℂ) * I))‖ +
            ‖I * (∫ y in (0 : ℝ)..R, E (-(R : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
      _ ≤ (‖∫ t in (-R)..R, E ((t : ℂ) + (R : ℂ) * I)‖ +
            ‖I * (∫ y in (0 : ℝ)..R, E ((R : ℂ) + (y : ℂ) * I))‖) +
            ‖I * (∫ y in (0 : ℝ)..R, E (-(R : ℂ) + (y : ℂ) * I))‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖∫ t in (-R)..R, E ((t : ℂ) + (R : ℂ) * I)‖ +
            ‖∫ y in (0 : ℝ)..R, E ((R : ℂ) + (y : ℂ) * I)‖ +
            ‖∫ y in (0 : ℝ)..R, E (-(R : ℂ) + (y : ℂ) * I)‖ := by
          simp
      _ ≤ 2 * C / Real.sqrt R + 2 * C / Real.sqrt R + 2 * C / Real.sqrt R :=
          add_le_add (add_le_add hTop_norm hRight_norm) hLeft_norm
      _ = 6 * C / Real.sqrt R := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (1 : ℝ)).mono hBound) ?_
  have hLim : Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * (6 * C / Real.sqrt R)) atTop
      (𝓝 (Real.pi⁻¹ * 0)) := by
    refine tendsto_const_nhds.mul ?_
    exact tendsto_const_nhds.div_atTop
      (Tendsto.comp Real.tendsto_sqrt_atTop tendsto_id)
  simpa using hLim

/-- Corollary of `hasHilbertPV_of_upperHalfPlane`: if `G : ℂ → ℂ` satisfies the upper half-plane
Hardy hypotheses with limit `c_inf`, then `P^+(G)(x) = G(x) - (1/2) c_inf`. -/
theorem projPlus_eq_of_upperHalfPlane {G : ℂ → ℂ} {c_inf : ℂ} {C : ℝ}
    (hDiff : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ G z)
    (hC : 0 ≤ C)
    (hDecay : ∀ u y : ℝ, 0 ≤ y → ‖G ((u : ℂ) + (y : ℂ) * I) - c_inf‖ ≤ C / (1 + y))
    (x : ℝ) :
    projPlus (fun u : ℝ ↦ G u) x = G x - (2 : ℂ)⁻¹ * c_inf := by
  rw [(hasHilbertPV_of_upperHalfPlane hDiff hC hDecay).projPlus_eq x]
  have hI : I * I = (-1 : ℂ) := I_mul_I
  linear_combination -(2 : ℂ)⁻¹ * (G (x : ℂ) - c_inf) * hI

/-- **Lower Half-Plane Hardy Principal-Value Theorem**:
If `G : ℂ → ℂ` is complex differentiable at every point of the closed lower half-plane
`{z ∈ ℂ | z.im ≤ 0}` and approaches `c_minf : ℂ` uniformly in `u = z.re` at rate
`‖G (u - y * I) - c_minf‖ ≤ C / (1 + y)` for `y ≥ 0`, then the symmetric Cauchy principal-value
Hilbert transform of `x ↦ G x` converges at every `x : ℝ` to `-I * (G x - c_minf)`. -/
theorem hasHilbertPV_of_lowerHalfPlane {G : ℂ → ℂ} {c_minf : ℂ} {C : ℝ}
    (hDiff : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ G z)
    (hC : 0 ≤ C)
    (hDecay : ∀ u y : ℝ, 0 ≤ y → ‖G ((u : ℂ) - (y : ℂ) * I) - c_minf‖ ≤ C / (1 + y)) :
    HasHilbertPV (fun x : ℝ ↦ G x) (fun x : ℝ ↦ -I * (G x - c_minf)) := by
  let G_conj : ℂ → ℂ := conj ∘ G ∘ conj
  have hDiff_conj : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ G_conj z := by
    intro z hz
    rw [differentiableAt_conj_conj_iff]
    refine hDiff (conj z) ?_
    simp [hz]
  have hDecay_conj : ∀ u y : ℝ, 0 ≤ y →
      ‖G_conj ((u : ℂ) + (y : ℂ) * I) - conj c_minf‖ ≤ C / (1 + y) := by
    intro u y hy
    dsimp only [G_conj, Function.comp_apply]
    have h_arg : conj ((u : ℂ) + (y : ℂ) * I) = (u : ℂ) - (y : ℂ) * I := by
      simp [sub_eq_add_neg]
    rw [h_arg, ← map_sub, Complex.norm_conj]
    exact hDecay u y hy
  have hUpper := hasHilbertPV_of_upperHalfPlane hDiff_conj hC hDecay_conj
  have hG_diff : ∀ u : ℝ, DifferentiableAt ℝ (fun y : ℝ ↦ G y) u := fun u ↦
    ((hDiff (u : ℂ) (by simp)).restrictScalars ℝ).comp u Complex.ofRealCLM.differentiableAt
  have hG_cont : Continuous (fun y : ℝ ↦ G y) := Differentiable.continuous hG_diff
  intro x
  rw [hasHilbertPVAt_def]
  have hIntble : ∀ R : ℝ, 0 < R →
      IntervalIntegrable (fun t : ℝ ↦ t⁻¹ • (G (x + t : ℝ) - G (x - t : ℝ))) volume 0 R := by
    intro R _
    simpa only [Complex.real_smul, Complex.ofReal_inv] using
      intervalIntegrable_hilbertKernel hG_cont (hG_diff x) R
  refine ⟨hIntble, ?_⟩
  let L : ℂ →ₗᵢ[ℝ] ℂ := Complex.conjLIE.toLinearIsometry
  have hTrunc_eq : hilbertTrunc (fun u : ℝ ↦ G u) x =
      fun R : ℝ ↦ conj (hilbertTrunc (fun u : ℝ ↦ G_conj u) x R) := by
    ext R
    change hilbertTrunc (fun u : ℝ ↦ G u) x R =
      L (hilbertTrunc (fun u : ℝ ↦ G_conj u) x R)
    rw [hilbertTrunc_def, hilbertTrunc_def, L.map_smul]
    congr 1
    have hInt : (fun t : ℝ ↦ t⁻¹ • (G (x + t : ℝ) - G (x - t : ℝ))) =
        fun t : ℝ ↦ L (t⁻¹ • (G_conj (x + t : ℝ) - G_conj (x - t : ℝ))) := by
      ext t
      dsimp only [L, G_conj, Function.comp_apply]
      simp
    rw [hInt, L.intervalIntegral_comp_comm]
  rw [hTrunc_eq]
  have hTarget : -I * (G x - c_minf) = conj (I * (G_conj x - conj c_minf)) := by
    dsimp only [G_conj, Function.comp_apply]
    simp
  change Tendsto (fun R : ℝ ↦ conj (hilbertTrunc (fun u : ℝ ↦ G_conj u) x R))
    atTop (𝓝 (-I * (G x - c_minf)))
  rw [hTarget]
  exact (Complex.continuous_conj.tendsto _).comp (hUpper x).tendsto

private lemma exp_neg_mul_le_div {C k y : ℝ} (hC : 0 ≤ C) (hk : 0 < k) (hy : 0 ≤ y) :
    C * Real.exp (-k * y) ≤ C * max 1 k⁻¹ / (1 + y) := by
  let M : ℝ := max 1 k⁻¹
  have h_exp : 1 + k * y ≤ Real.exp (k * y) := by
    linarith [Real.add_one_le_exp (k * y)]
  have h_inv : Real.exp (-k * y) ≤ (1 + k * y)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ (by positivity) h_exp
  have h_ky : 1 + y ≤ M * (1 + k * y) := by
    have h1 : 1 ≤ M := le_max_left 1 k⁻¹
    have h2 : 1 ≤ M * k := by
      calc 1 = k⁻¹ * k := (inv_mul_cancel₀ hk.ne').symm
        _ ≤ M * k := mul_le_mul_of_nonneg_right (le_max_right 1 k⁻¹) hk.le
    nlinarith
  calc C * Real.exp (-k * y)
      ≤ C * (1 + k * y)⁻¹ := mul_le_mul_of_nonneg_left h_inv hC
    _ ≤ C * (M / (1 + y)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
    _ = C * M / (1 + y) := by ring

/-- Exponential-decay specialization of `hasHilbertPV_of_upperHalfPlane`: if
`‖G (u + y * I) - c_inf‖ ≤ C * Real.exp (-k * y)` for `y ≥ 0` with `k > 0`, then
`HasHilbertPV (fun x : ℝ ↦ G x) (fun x : ℝ ↦ I * (G x - c_inf))`. -/
theorem hasHilbertPV_of_upperHalfPlane_exp_decay {G : ℂ → ℂ} {c_inf : ℂ} {C k : ℝ}
    (hDiff : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ G z)
    (hC : 0 ≤ C) (hk : 0 < k)
    (hDecay : ∀ u y : ℝ, 0 ≤ y →
      ‖G ((u : ℂ) + (y : ℂ) * I) - c_inf‖ ≤ C * Real.exp (-k * y)) :
    HasHilbertPV (fun x : ℝ ↦ G x) (fun x : ℝ ↦ I * (G x - c_inf)) := by
  let M : ℝ := max 1 k⁻¹
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  exact hasHilbertPV_of_upperHalfPlane hDiff (mul_nonneg hC hM_pos.le) fun u y hy ↦
    (hDecay u y hy).trans (exp_neg_mul_le_div hC hk hy)

/-- Exponential-decay specialization of `hasHilbertPV_of_lowerHalfPlane`: if
`‖G (u - y * I) - c_minf‖ ≤ C * Real.exp (-k * y)` for `y ≥ 0` with `k > 0`, then
`HasHilbertPV (fun x : ℝ ↦ G x) (fun x : ℝ ↦ -I * (G x - c_minf))`. -/
theorem hasHilbertPV_of_lowerHalfPlane_exp_decay {G : ℂ → ℂ} {c_minf : ℂ} {C k : ℝ}
    (hDiff : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ G z)
    (hC : 0 ≤ C) (hk : 0 < k)
    (hDecay : ∀ u y : ℝ, 0 ≤ y →
      ‖G ((u : ℂ) - (y : ℂ) * I) - c_minf‖ ≤ C * Real.exp (-k * y)) :
    HasHilbertPV (fun x : ℝ ↦ G x) (fun x : ℝ ↦ -I * (G x - c_minf)) := by
  let M : ℝ := max 1 k⁻¹
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  exact hasHilbertPV_of_lowerHalfPlane hDiff (mul_nonneg hC hM_pos.le) fun u y hy ↦
    (hDecay u y hy).trans (exp_neg_mul_le_div hC hk hy)

/-- Principal-value Hilbert transform of a positive-frequency Fourier mode `x ↦ exp(i ω x)`
(`ω > 0`): `H(x ↦ exp(i ω x))(y) = i exp(i ω y)`. -/
theorem hasHilbertPV_exp_I_mul_pos {ω : ℝ} (hω : 0 < ω) :
    HasHilbertPV (fun x : ℝ ↦ Complex.exp (I * (ω : ℂ) * (x : ℂ)))
      (fun x : ℝ ↦ I * Complex.exp (I * (ω : ℂ) * (x : ℂ))) := by
  have h1 := hasHilbertPV_of_upperHalfPlane_exp_decay
    (G := fun z : ℂ ↦ Complex.exp (I * (ω : ℂ) * z)) (c_inf := 0) (C := 1) (k := ω)
    (fun z _ ↦ ((differentiableAt_id).const_mul (I * (ω : ℂ))).cexp)
    zero_le_one hω (fun u y _ ↦ by
      rw [sub_zero, Complex.norm_exp, one_mul]
      have hre : (I * (ω : ℂ) * ((u : ℂ) + (y : ℂ) * I)).re = -ω * y := by
        simp [mul_re]
      rw [hre])
  simpa only [sub_zero] using h1

/-- Principal-value Hilbert transform of a negative-frequency Fourier mode `x ↦ exp(i ω x)`
(`ω < 0`): `H(x ↦ exp(i ω x))(y) = -i exp(i ω y)`. -/
theorem hasHilbertPV_exp_I_mul_neg {ω : ℝ} (hω : ω < 0) :
    HasHilbertPV (fun x : ℝ ↦ Complex.exp (I * (ω : ℂ) * (x : ℂ)))
      (fun x : ℝ ↦ -I * Complex.exp (I * (ω : ℂ) * (x : ℂ))) := by
  have h1 := hasHilbertPV_of_lowerHalfPlane_exp_decay
    (G := fun z : ℂ ↦ Complex.exp (I * (ω : ℂ) * z)) (c_minf := 0) (C := 1) (k := -ω)
    (fun z _ ↦ ((differentiableAt_id).const_mul (I * (ω : ℂ))).cexp)
    zero_le_one (neg_pos.mpr hω) (fun u y _ ↦ by
      rw [sub_zero, Complex.norm_exp, one_mul]
      have hre : (I * (ω : ℂ) * ((u : ℂ) - (y : ℂ) * I)).re = -(-ω) * y := by
        simp [mul_re, sub_re]
      rw [hre])
  simpa only [sub_zero] using h1

/-- Equivalence between the symmetric punctured integral
`π⁻¹ * (∫ y in (x - R)..(x - ε), f y / (y - x) + ∫ y in (x + ε)..(x + R), f y / (y - x))`
and `hilbertTrunc f x R` in the principal-value limit `ε → 0⁺` for any `R > 0` and any continuous
`f : ℝ → ℂ` differentiable at `x`. -/
theorem tendsto_punctured_hilbertTrunc {f : ℝ → ℂ} {x R : ℝ} (hR : 0 < R)
    (hf_cont : Continuous f) (hf_diff : DifferentiableAt ℝ f x) :
    Tendsto
      (fun ε : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ((∫ y in (x - R)..(x - ε), f y / ((y - x : ℝ) : ℂ)) +
          ∫ y in (x + ε)..(x + R), f y / ((y - x : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (hilbertTrunc f x R)) := by
  let g₁ : ℝ → ℂ := dslope (fun t : ℝ ↦ f (x + t)) 0
  let g₂ : ℝ → ℂ := dslope (fun t : ℝ ↦ f (x - t)) 0
  let K : ℝ → ℂ := fun t ↦ g₁ t - g₂ t
  have hg₁ : Continuous g₁ := by
    rw [continuous_iff_continuousAt]; intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [continuousAt_dslope_same]
      exact DifferentiableAt.comp (0 : ℝ) (by simpa using hf_diff)
        (differentiableAt_id.const_add x)
    · rw [continuousAt_dslope_of_ne ht]
      exact (hf_cont.comp (continuous_const.add continuous_id)).continuousAt
  have hg₂ : Continuous g₂ := by
    rw [continuous_iff_continuousAt]; intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [continuousAt_dslope_same]
      exact DifferentiableAt.comp (0 : ℝ) (by simpa using hf_diff)
        ((differentiableAt_const x).sub differentiableAt_id)
    · rw [continuousAt_dslope_of_ne ht]
      exact (hf_cont.comp (continuous_const.sub continuous_id)).continuousAt
  have hK_cont : Continuous K := hg₁.sub hg₂
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  have hK_ae : ∀ a b : ℝ,
      (∫ t in a..b, (f (x + t) - f (x - t)) / (t : ℂ)) = ∫ t in a..b, K t := by
    intro a b
    refine intervalIntegral.integral_congr_ae (hae.mono fun t ht _ ↦ ?_)
    simp only [K, g₁, g₂, dslope_of_ne _ ht, slope_def_module, sub_zero, add_zero]
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_inv]
    ring
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (Real.pi : ℂ)⁻¹ *
        ((∫ y in (x - R)..(x - ε), f y / ((y - x : ℝ) : ℂ)) +
          ∫ y in (x + ε)..(x + R), f y / ((y - x : ℝ) : ℂ)) =
        (Real.pi : ℂ)⁻¹ * ((∫ t in (0 : ℝ)..R, K t) - ∫ t in (0 : ℝ)..ε, K t) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with ε ⟨hε, hεR⟩
    congr 1
    have hL : (∫ y in (x - R)..(x - ε), f y / ((y - x : ℝ) : ℂ)) =
        ∫ t in ε..R, -(f (x - t) / (t : ℂ)) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun y : ℝ ↦ f y / ((y - x : ℝ) : ℂ)) x (a := ε) (b := R)
      rw [← h1]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hsub : x - t - x = -t := by ring
      rw [hsub, Complex.ofReal_neg, div_neg]
    have hR' : (∫ y in (x + ε)..(x + R), f y / ((y - x : ℝ) : ℂ)) =
        ∫ t in ε..R, f (x + t) / (t : ℂ) := by
      have h1 := intervalIntegral.integral_comp_add_left
        (fun y : ℝ ↦ f y / ((y - x : ℝ) : ℂ)) x (a := ε) (b := R)
      rw [← h1]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hsub : x + t - x = t := by ring
      rw [hsub]
    have ht_ne : ∀ t ∈ uIcc ε R, (t : ℂ) ≠ 0 := by
      intro t ht; rw [uIcc_of_le hεR.le] at ht
      exact ofReal_ne_zero.mpr (lt_of_lt_of_le hε ht.1).ne'
    have hIntL : IntervalIntegrable (fun t : ℝ ↦ -(f (x - t) / (t : ℂ))) volume ε R :=
      ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt
        (((hf_cont.comp (continuous_const.sub continuous_id)).continuousAt.div
          Complex.continuous_ofReal.continuousAt (ht_ne t ht)).neg)
    have hIntR : IntervalIntegrable (fun t : ℝ ↦ f (x + t) / (t : ℂ)) volume ε R :=
      ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt
        ((hf_cont.comp (continuous_const.add continuous_id)).continuousAt.div
          Complex.continuous_ofReal.continuousAt (ht_ne t ht))
    rw [hL, hR', ← intervalIntegral.integral_add hIntL hIntR]
    have hsum : (∫ t in ε..R, -(f (x - t) / (t : ℂ)) + f (x + t) / (t : ℂ)) =
        ∫ t in ε..R, (f (x + t) - f (x - t)) / (t : ℂ) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsum, hK_ae ε R, ← intervalIntegral.integral_add_adjacent_intervals
      (hK_cont.intervalIntegrable 0 ε) (hK_cont.intervalIntegrable ε R)]
    ring
  rw [tendsto_congr' heq, hilbertTrunc_complex, hK_ae 0 R]
  have hprim : Continuous (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, K t) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hK_cont.intervalIntegrable a b) 0
  have h0 : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, K t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hprim.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)

/-- Real-valued counterpart of `tendsto_punctured_hilbertTrunc`. -/
theorem tendsto_punctured_hilbertTrunc_real {f : ℝ → ℝ} {x R : ℝ} (hR : 0 < R)
    (hf_cont : Continuous f) (hf_diff : DifferentiableAt ℝ f x) :
    Tendsto
      (fun ε : ℝ ↦ Real.pi⁻¹ *
        ((∫ y in (x - R)..(x - ε), f y / (y - x)) +
          ∫ y in (x + ε)..(x + R), f y / (y - x)))
      (𝓝[>] 0) (𝓝 (hilbertTrunc f x R)) := by
  have hC := tendsto_punctured_hilbertTrunc (f := fun y ↦ (f y : ℂ)) (x := x) hR
    (Complex.continuous_ofReal.comp hf_cont)
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf_diff.hasDerivAt).differentiableAt
  have htrunc : (hilbertTrunc (fun y : ℝ ↦ (f y : ℂ)) x R).re = hilbertTrunc f x R := by
    have hEq : hilbertTrunc (fun y : ℝ ↦ (f y : ℂ)) x R =
        Complex.ofRealLI (hilbertTrunc f x R) := by
      rw [hilbertTrunc_def, hilbertTrunc_def, Complex.ofRealLI.map_smul]
      congr 1
      have hInt : (fun t : ℝ ↦ t⁻¹ • ((f (x + t) : ℂ) - (f (x - t) : ℂ))) =
          fun t : ℝ ↦ Complex.ofRealLI (t⁻¹ • (f (x + t) - f (x - t))) := by
        ext t; simp
      rw [hInt, Complex.ofRealLI.intervalIntegral_comp_comm]
    rw [hEq]
    rfl
  have hre := (Complex.continuous_re.tendsto _).comp hC
  rw [← htrunc]
  refine hre.congr' (Eventually.of_forall fun ε ↦ ?_)
  dsimp only [Function.comp_apply]
  have hcast : ∀ a b : ℝ,
      ∫ y in a..b, (f y : ℂ) / ((y - x : ℝ) : ℂ) =
        Complex.ofRealLI (∫ y in a..b, f y / (y - x)) := by
    intro a b
    rw [← Complex.ofRealLI.intervalIntegral_comp_comm]
    exact intervalIntegral.integral_congr fun y _ ↦ by simp
  rw [hcast, hcast]
  simp

end Papers.arxiv_2312_10268

end
