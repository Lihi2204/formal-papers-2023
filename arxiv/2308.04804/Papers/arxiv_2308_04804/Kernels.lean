

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevgeniia Yevgenieva, Alexander Zuyev,
   Peter Benner, Andreas Seidel-Morgenstern, "Periodic optimal control of a plug flow reactor
   model with an isoperimetric constraint", arXiv:2308.04804v1, https://arxiv.org/abs/2308.04804v1,
   DOI: https://doi.org/10.1007/s10957-024-02439-w. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Cost Kernels, Convexity Calculus, and Periodic Integrals for Plug Flow Reactor Control

Shared characteristic solutions, outlet concentration kernels `\Phi` and `\Psi`, derivative and
concavity/convexity inequalities, periodic integral invariance, Weierstrass trigonometric
integration, and periodic extension measurability helpers for `arXiv:2308.04804`.

## Main declarations

* **Characteristic solution and cost kernels**:
  `PlugFlowReactor.pfrSol1`, `PlugFlowReactor.phiFn`, `PlugFlowReactor.psiFn`,
  `PlugFlowReactor.secantLine`, `PlugFlowReactor.NonExtinct`,
  `PlugFlowReactor.nonExtinct_lt_one_iff_rpow_lt`.
* **Kernel calculus, convexity, and secant bounds**:
  `PlugFlowReactor.phiFn_base_pos`, `PlugFlowReactor.phiFn_pos`, `PlugFlowReactor.psiFn_pos`,
  `PlugFlowReactor.hasDerivAt_phiFn`, `PlugFlowReactor.hasDerivAt_psiFn`,
  `PlugFlowReactor.hasDerivAt_deriv_phiFn`, `PlugFlowReactor.deriv_phiFn_pos`,
  `PlugFlowReactor.continuousOn_phiFn`, `PlugFlowReactor.continuousOn_psiFn`,
  `PlugFlowReactor.strictMonoOn_phiFn`, `PlugFlowReactor.strictConcaveOn_phiFn`,
  `PlugFlowReactor.strictConvexOn_phiFn`, `PlugFlowReactor.strictMonoOn_psiFn`,
  `PlugFlowReactor.strictConcaveOn_psiFn`, `PlugFlowReactor.antitoneOn_deriv_phiFn`,
  `PlugFlowReactor.antitoneOn_deriv_psiFn`, `PlugFlowReactor.sub_le_deriv_mul_sub_of_concaveOn`,
  `PlugFlowReactor.sub_lt_deriv_mul_sub_of_strictConcaveOn`,
  `PlugFlowReactor.deriv_mul_sub_le_sub_of_convexOn`,
  `PlugFlowReactor.deriv_mul_sub_lt_sub_of_strictConvexOn`,
  `PlugFlowReactor.secantLine_le_of_concaveOn`, `PlugFlowReactor.secantLine_lt_of_strictConcaveOn`.
* **Periodic integral shifts, Weierstrass integral, and periodic extensions**:
  `PlugFlowReactor.intervalIntegral_periodic_sub`, `PlugFlowReactor.setIntegral_Ico_periodic_sub`,
  `PlugFlowReactor.intervalIntegral_inv_add_mul_sin_two_pi`,
  `PlugFlowReactor.measurable_periodicWrap`,
  `PlugFlowReactor.aestronglyMeasurable_periodicExtend_Ico`.

## Source correspondence

Supports Sections `\ref{PFR}`, `\ref{PFR2}`, and `\ref{case_study}` of
`main.tex` (`arXiv:2308.04804`):
- `\eqref{solution1}`, `\eqref{solution11}`, `\eqref{cost1*}`, `\eqref{cost2*}`:
  `pfrSol1`, `phiFn`, `psiFn`.
- `\eqref{Phi'}`, `\eqref{Phi''}`: `hasDerivAt_phiFn`, `hasDerivAt_psiFn`,
  `hasDerivAt_deriv_phiFn`, `strictMonoOn_phiFn`, `strictConcaveOn_phiFn`, `strictConvexOn_phiFn`,
  `strictMonoOn_psiFn`, `strictConcaveOn_psiFn`.
- Sinusoidal cost integral in Section `\ref{case_study}`:
  `intervalIntegral_inv_add_mul_sin_two_pi`.

-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2308_04804.PlugFlowReactor

/-! ### 1. Characteristic Solutions, Cost Kernels, and Non-Extinction Guard -/

section CoreDefinitions

/-- Closed-form method-of-characteristics solution `C_A(x, t)` of the constant-velocity isothermal
plug flow reactor model, for reaction order `n`,
kinetic constant `k`, constant flow rate `v`, and inlet concentration `c₀`. -/
noncomputable def pfrSol1 (v k n : ℝ) (c₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if n = 1 then
    c₀ (t - x / v) * Real.exp (-(k / v) * x)
  else
    (c₀ (t - x / v) ^ (-(n - 1)) + k * (n - 1) / v * x) ^ (-((n - 1)⁻¹))

lemma pfrSol1_def (v k n : ℝ) (c₀ : ℝ → ℝ) (x t : ℝ) :
    pfrSol1 v k n c₀ x t =
      if n = 1 then c₀ (t - x / v) * Real.exp (-(k / v) * x)
      else (c₀ (t - x / v) ^ (-(n - 1)) + k * (n - 1) / v * x) ^ (-((n - 1)⁻¹)) := rfl

@[simp, grind =]
lemma pfrSol1_apply (v k n : ℝ) (c₀ : ℝ → ℝ) (x t : ℝ) :
    pfrSol1 v k n c₀ x t =
      if n = 1 then c₀ (t - x / v) * Real.exp (-(k / v) * x)
      else (c₀ (t - x / v) ^ (-(n - 1)) + k * (n - 1) / v * x) ^ (-((n - 1)⁻¹)) := rfl

lemma pfrSol1_one (v k : ℝ) (c₀ : ℝ → ℝ) (x t : ℝ) :
    pfrSol1 v k 1 c₀ x t = c₀ (t - x / v) * Real.exp (-(k / v) * x) := by
  simp [pfrSol1_apply]

lemma pfrSol1_ne_one (v k : ℝ) {n : ℝ} (hn : n ≠ 1) (c₀ : ℝ → ℝ) (x t : ℝ) :
    pfrSol1 v k n c₀ x t =
      (c₀ (t - x / v) ^ (-(n - 1)) + k * (n - 1) / v * x) ^ (-((n - 1)⁻¹)) := by
  simp [pfrSol1_apply, hn]

/-- Outlet concentration cost kernel `\Phi(\xi) = (\xi^{-(n-1)} + k L (n-1)/v)^{-1/(n-1)}` for
the constant-velocity plug flow reactor (`n ≠ 1`). -/
noncomputable def phiFn (L v k n ξ : ℝ) : ℝ :=
  (ξ ^ (-(n - 1)) + k * L * (n - 1) / v) ^ (-((n - 1)⁻¹))

lemma phiFn_def (L v k n ξ : ℝ) :
    phiFn L v k n ξ = (ξ ^ (-(n - 1)) + k * L * (n - 1) / v) ^ (-((n - 1)⁻¹)) := rfl

@[simp, grind =]
lemma phiFn_apply (L v k n ξ : ℝ) :
    phiFn L v k n ξ = (ξ ^ (-(n - 1)) + k * L * (n - 1) / v) ^ (-((n - 1)⁻¹)) := rfl

/-- Residence-time outlet concentration kernel `\Psi(\xi) = (\xi^{-(n-1)} + k(n-1)\tau)^{-1/(n-1)}`
for the time-varying flow-rate reactor with constant residence time `\tau`. -/
noncomputable def psiFn (τ k n ξ : ℝ) : ℝ :=
  (ξ ^ (-(n - 1)) + k * (n - 1) * τ) ^ (-((n - 1)⁻¹))

lemma psiFn_def (τ k n ξ : ℝ) :
    psiFn τ k n ξ = (ξ ^ (-(n - 1)) + k * (n - 1) * τ) ^ (-((n - 1)⁻¹)) := rfl

@[simp, grind =]
lemma psiFn_apply (τ k n ξ : ℝ) :
    psiFn τ k n ξ = (ξ ^ (-(n - 1)) + k * (n - 1) * τ) ^ (-((n - 1)⁻¹)) := rfl

lemma phiFn_eq_psiFn (L v k n ξ : ℝ) :
    phiFn L v k n ξ = psiFn (L / v) k n ξ := by
  simp only [phiFn_apply, psiFn_apply]
  congr 2
  ring

lemma psiFn_eq_phiFn (τ k n ξ : ℝ) :
    psiFn τ k n ξ = phiFn τ 1 k n ξ := by
  simp [phiFn_apply, psiFn_apply, mul_comm, mul_assoc]

/-- Affine secant interpolant of `f` through `(a, f a)` and `(b, f b)`. -/
noncomputable def secantLine (f : ℝ → ℝ) (a b ξ : ℝ) : ℝ :=
  f a + (f b - f a) / (b - a) * (ξ - a)

lemma secantLine_def (f : ℝ → ℝ) (a b ξ : ℝ) :
    secantLine f a b ξ = f a + (f b - f a) / (b - a) * (ξ - a) := rfl

@[simp, grind =]
lemma secantLine_apply (f : ℝ → ℝ) (a b ξ : ℝ) :
    secantLine f a b ξ = f a + (f b - f a) / (b - a) * (ξ - a) := rfl

lemma secantLine_left (f : ℝ → ℝ) (a b : ℝ) : secantLine f a b a = f a := by
  simp [secantLine_apply]

lemma secantLine_right (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    secantLine f a b b = f b := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  simp only [secantLine_apply]
  field_simp [hba]
  ring

/-- Non-extinction condition ensuring the characteristic power base in `\Phi(\xi)` stays
strictly positive throughout `[0, L]`: either `n > 1`, or `k L (1 - n) / v < cMin ^ (1 - n)`. -/
def NonExtinct (L v k n cMin : ℝ) : Prop :=
  1 < n ∨ k * L * (1 - n) / v < cMin ^ (1 - n)

lemma nonExtinct_def (L v k n cMin : ℝ) :
    NonExtinct L v k n cMin ↔ 1 < n ∨ k * L * (1 - n) / v < cMin ^ (1 - n) := Iff.rfl

@[simp, grind =]
lemma nonExtinct_iff (L v k n cMin : ℝ) :
    NonExtinct L v k n cMin ↔ 1 < n ∨ k * L * (1 - n) / v < cMin ^ (1 - n) := Iff.rfl

lemma nonExtinct_of_one_lt {L v k n cMin : ℝ} (hn : 1 < n) : NonExtinct L v k n cMin :=
  Or.inl hn

/-- For `n < 1` and `L, v, k, cMin > 0`, `NonExtinct L v k n cMin` agrees with the exact
threshold `cMin > (v / (k L (1 - n))) ^ (-(1 - n)⁻¹)`. -/
theorem nonExtinct_lt_one_iff_rpow_lt {L v k n cMin : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hn1 : n < 1) (hcMin : 0 < cMin) :
    NonExtinct L v k n cMin ↔ (v / (k * L * (1 - n))) ^ (-((1 - n)⁻¹)) < cMin := by
  have h1n : 0 < 1 - n := sub_pos.2 hn1
  have hnot : ¬ (1 < n) := not_lt.2 hn1.le
  rw [nonExtinct_iff, or_iff_right hnot]
  have hpos_val : 0 < k * L * (1 - n) / v := by positivity
  have heq : (v / (k * L * (1 - n))) ^ (-((1 - n)⁻¹)) =
      (k * L * (1 - n) / v) ^ ((1 - n)⁻¹) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [heq]
  constructor
  · intro h
    calc (k * L * (1 - n) / v) ^ ((1 - n)⁻¹)
        < (cMin ^ (1 - n)) ^ ((1 - n)⁻¹) := Real.rpow_lt_rpow hpos_val.le h (by positivity)
      _ = cMin := by
          rw [← Real.rpow_mul hcMin.le, mul_inv_cancel₀ h1n.ne', Real.rpow_one]
  · intro h
    have hpow := Real.rpow_lt_rpow (by positivity) h h1n
    rw [← Real.rpow_mul hpos_val.le, inv_mul_cancel₀ h1n.ne', Real.rpow_one] at hpow
    exact hpow

end CoreDefinitions

/-! ### 2. Calculus, Positivity, Monotonicity, Concavity, and Secant Bounds for `Φ` and `Ψ` -/

section KernelCalculus

private lemma phiBase_pos {L x v k n ξ cMin : ℝ}
    (hx0 : 0 ≤ x) (hxL : x ≤ L) (hv : 0 < v) (hk : 0 < k)
    (hξ : cMin ≤ ξ) (hcMin : 0 < cMin) (hnne : n ≠ 1) (hne : NonExtinct L v k n cMin) :
    0 < ξ ^ (-(n - 1)) + k * x * (n - 1) / v := by
  have hξ_pos : 0 < ξ := hcMin.trans_le hξ
  rcases hnne.lt_or_gt with hn_lt | hn_gt
  · have h1n : 0 < 1 - n := sub_pos.2 hn_lt
    have hnot : ¬ (1 < n) := not_lt.2 hn_lt.le
    rw [nonExtinct_iff, or_iff_right hnot] at hne
    have hrpow : cMin ^ (1 - n) ≤ ξ ^ (1 - n) := Real.rpow_le_rpow hcMin.le hξ h1n.le
    have hkx : k * x * (1 - n) / v ≤ k * L * (1 - n) / v := by
      have hmul : k * x * (1 - n) ≤ k * L * (1 - n) := by
        nlinarith [mul_pos hk h1n]
      exact div_le_div_of_nonneg_right hmul hv.le
    have hexp : -(n - 1) = 1 - n := by ring
    rw [hexp]
    have hrew : k * x * (n - 1) / v = -(k * x * (1 - n) / v) := by ring
    linarith
  · have hn1 : 0 < n - 1 := sub_pos.2 hn_gt
    have h1 : 0 < ξ ^ (-(n - 1)) := Real.rpow_pos_of_pos hξ_pos _
    have h2 : 0 ≤ k * x * (n - 1) / v := by positivity
    linarith

/-- Positivity of the base expression `\xi^{-(n-1)} + k L (n - 1) / v` inside `\Phi(\xi)`. -/
lemma phiFn_base_pos {L v k n ξ cMin : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hcMin : 0 < cMin) (hξ : cMin ≤ ξ)
    (hnne : n ≠ 1) (hne : NonExtinct L v k n cMin) :
    0 < ξ ^ (-(n - 1)) + k * L * (n - 1) / v :=
  phiBase_pos hL.le le_rfl hv hk hξ hcMin hnne hne

/-- Strict positivity of `\Phi(\xi)` on `[cMin, \infty)` under non-extinction. -/
theorem phiFn_pos {L v k n ξ cMin : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hcMin : 0 < cMin) (hξ : cMin ≤ ξ)
    (hnne : n ≠ 1) (hne : NonExtinct L v k n cMin) :
    0 < phiFn L v k n ξ := by
  rw [phiFn_apply]
  exact Real.rpow_pos_of_pos (phiFn_base_pos hL hv hk hcMin hξ hnne hne) _

private lemma one_add_alpha_rpow_pos {L v k n ξ cMin : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hcMin : 0 < cMin) (hξ : cMin ≤ ξ)
    (hnne : n ≠ 1) (hne : NonExtinct L v k n cMin) :
    0 < 1 + k * L * (n - 1) / v * ξ ^ (n - 1) := by
  have hξ_pos : 0 < ξ := hcMin.trans_le hξ
  have hbase := phiFn_base_pos hL hv hk hcMin hξ hnne hne
  have hexp : ξ ^ (n - 1) * (ξ ^ (-(n - 1)) + k * L * (n - 1) / v) =
      1 + k * L * (n - 1) / v * ξ ^ (n - 1) := by
    have hmul : ξ ^ (n - 1) * ξ ^ (-(n - 1)) = 1 := by
      rw [← Real.rpow_add hξ_pos, add_neg_cancel, Real.rpow_zero]
    linarith [mul_add (ξ ^ (n - 1)) (ξ ^ (-(n - 1))) (k * L * (n - 1) / v)]
  rw [← hexp]
  exact mul_pos (Real.rpow_pos_of_pos hξ_pos _) hbase

/-- First derivative formula for `\Phi(\xi)`:
`\Phi'(\xi) = (1 + (k L (n - 1) / v) \xi^{n - 1})^{-n / (n - 1)}`. -/
theorem hasDerivAt_phiFn {L v k n ξ cMin : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hcMin : 0 < cMin) (hξ : cMin ≤ ξ)
    (hnne : n ≠ 1) (hne : NonExtinct L v k n cMin) :
    HasDerivAt (phiFn L v k n)
      ((1 + k * L * (n - 1) / v * ξ ^ (n - 1)) ^ (-(n / (n - 1)))) ξ := by
  have hξ_pos : 0 < ξ := hcMin.trans_le hξ
  have hbase_pos := phiFn_base_pos hL hv hk hcMin hξ hnne hne
  have hn1 : n - 1 ≠ 0 := sub_ne_zero.2 hnne
  let α : ℝ := k * L * (n - 1) / v
  have hg : HasDerivAt (fun x ↦ x ^ (-(n - 1)) + α) (-(n - 1) * ξ ^ (-(n - 1) - 1)) ξ := by
    simpa using (Real.hasDerivAt_rpow_const (p := -(n - 1)) (Or.inl hξ_pos.ne')).add_const α
  have hcomp : HasDerivAt (fun x ↦ (x ^ (-(n - 1)) + α) ^ (-((n - 1)⁻¹)))
      (-((n - 1)⁻¹) * (ξ ^ (-(n - 1)) + α) ^ (-((n - 1)⁻¹) - 1) *
        (-(n - 1) * ξ ^ (-(n - 1) - 1))) ξ := by
    have h := (hg.hasFDerivAt.rpow_const (p := -((n - 1)⁻¹)) (Or.inl hbase_pos.ne')).hasDerivAt
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using h
  have hfun : (fun x ↦ (x ^ (-(n - 1)) + α) ^ (-((n - 1)⁻¹))) = phiFn L v k n := by
    ext x
    simp [phiFn_apply, α]
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  have hexp_base : -((n - 1)⁻¹) - 1 = -(n / (n - 1)) := by field_simp [hn1]; ring
  have hexp_xi : -(n - 1) - 1 = (n - 1) * -(n / (n - 1)) := by field_simp [hn1]; ring
  have hderiv_simp :
      -((n - 1)⁻¹) * (ξ ^ (-(n - 1)) + α) ^ (-((n - 1)⁻¹) - 1) *
        (-(n - 1) * ξ ^ (-(n - 1) - 1)) =
      (ξ ^ (n - 1)) ^ (-(n / (n - 1))) *
        (ξ ^ (-(n - 1)) + α) ^ (-(n / (n - 1))) := by
    rw [hexp_base, hexp_xi, Real.rpow_mul hξ_pos.le]
    have hcancel : -((n - 1)⁻¹) * -(n - 1) = 1 := by field_simp [hn1]
    calc -((n - 1)⁻¹) * (ξ ^ (-(n - 1)) + α) ^ (-(n / (n - 1))) *
          (-(n - 1) * (ξ ^ (n - 1)) ^ (-(n / (n - 1))))
        = (-((n - 1)⁻¹) * -(n - 1)) * (ξ ^ (n - 1)) ^ (-(n / (n - 1))) *
            (ξ ^ (-(n - 1)) + α) ^ (-(n / (n - 1))) := by ring
      _ = (ξ ^ (n - 1)) ^ (-(n / (n - 1))) *
            (ξ ^ (-(n - 1)) + α) ^ (-(n / (n - 1))) := by rw [hcancel, one_mul]
  rw [hderiv_simp, ← Real.mul_rpow (Real.rpow_nonneg hξ_pos.le _) hbase_pos.le]
  have hinner : ξ ^ (n - 1) * (ξ ^ (-(n - 1)) + α) = 1 + α * ξ ^ (n - 1) := by
    have hmul : ξ ^ (n - 1) * ξ ^ (-(n - 1)) = 1 := by
      rw [← Real.rpow_add hξ_pos, add_neg_cancel, Real.rpow_zero]
    linarith [mul_add (ξ ^ (n - 1)) (ξ ^ (-(n - 1))) α]
  rw [hinner]

/-- First derivative formula for `\Psi(\xi)` via `\Psi(\xi) = \Phi(\tau, 1, k, n, \xi)`. -/
theorem hasDerivAt_psiFn {τ k n ξ cMin : ℝ}
    (hτ : 0 < τ) (hk : 0 < k) (hcMin : 0 < cMin) (hξ : cMin ≤ ξ)
    (hnne : n ≠ 1) (hne : NonExtinct τ 1 k n cMin) :
    HasDerivAt (psiFn τ k n)
      ((1 + k * τ * (n - 1) * ξ ^ (n - 1)) ^ (-(n / (n - 1)))) ξ := by
  have heq : psiFn τ k n = phiFn τ 1 k n := funext (psiFn_eq_phiFn τ k n)
  rw [heq]
  simpa using hasDerivAt_phiFn hτ zero_lt_one hk hcMin hξ hnne hne

/-- Second derivative formula for `\Phi'(\xi)`:
`\Phi''(\xi) = -(k L (n - 1) n / v) (1 + (k L (n - 1)/v) \xi^{n - 1})^{-(2n-1)/(n-1)} \xi^{n-2}`.
-/
theorem hasDerivAt_deriv_phiFn {L v k n ξ cMin : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hcMin : 0 < cMin) (hξ : cMin < ξ)
    (hnne : n ≠ 1) (hne : NonExtinct L v k n cMin) :
    HasDerivAt (deriv (phiFn L v k n))
      (-(k * L * (n - 1) * n / v) *
        (1 + k * L * (n - 1) / v * ξ ^ (n - 1)) ^ (-((2 * n - 1) / (n - 1))) *
        ξ ^ (n - 2)) ξ := by
  have hξ_pos : 0 < ξ := hcMin.trans hξ
  have hn1 : n - 1 ≠ 0 := sub_ne_zero.2 hnne
  let α : ℝ := k * L * (n - 1) / v
  let g : ℝ → ℝ := fun x ↦ (1 + α * x ^ (n - 1)) ^ (-(n / (n - 1)))
  have hcongr : deriv (phiFn L v k n) =ᶠ[𝓝 ξ] g := by
    filter_upwards [Ici_mem_nhds hξ] with x hx
    exact (hasDerivAt_phiFn hL hv hk hcMin hx hnne hne).deriv
  have hh_pos : 0 < 1 + α * ξ ^ (n - 1) :=
    one_add_alpha_rpow_pos hL hv hk hcMin hξ.le hnne hne
  have hh : HasDerivAt (fun x ↦ 1 + α * x ^ (n - 1)) (α * ((n - 1) * ξ ^ (n - 1 - 1))) ξ := by
    have hr := Real.hasDerivAt_rpow_const (p := n - 1) (Or.inl hξ_pos.ne')
    simpa using (hr.const_mul α).const_add 1
  have hg : HasDerivAt g
      (-(n / (n - 1)) * (1 + α * ξ ^ (n - 1)) ^ (-(n / (n - 1)) - 1) *
        (α * ((n - 1) * ξ ^ (n - 1 - 1)))) ξ := by
    have h := (hh.hasFDerivAt.rpow_const (p := -(n / (n - 1))) (Or.inl hh_pos.ne')).hasDerivAt
    simpa [g, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using h
  refine (hg.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hexp1 : -(n / (n - 1)) - 1 = -((2 * n - 1) / (n - 1)) := by field_simp [hn1]; ring
  have hexp2 : n - 1 - 1 = n - 2 := by ring
  rw [hexp1, hexp2]
  dsimp [α]
  field_simp [hn1, hv.ne']

/-- Positivity of `deriv (phiFn L v k n) \xi` on `[cMin, \infty)` under non-extinction. -/
theorem deriv_phiFn_pos {L v k n ξ cMin : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hcMin : 0 < cMin) (hξ : cMin ≤ ξ)
    (hnne : n ≠ 1) (hne : NonExtinct L v k n cMin) :
    0 < deriv (phiFn L v k n) ξ := by
  rw [(hasDerivAt_phiFn hL hv hk hcMin hξ hnne hne).deriv]
  exact Real.rpow_pos_of_pos (one_add_alpha_rpow_pos hL hv hk hcMin hξ hnne hne) _

/-- Continuity of `phiFn L v k n` on `[cMin, \infty)` under non-extinction. -/
theorem continuousOn_phiFn {L v k n cMin : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hcMin : 0 < cMin)
    (hnne : n ≠ 1) (hne : NonExtinct L v k n cMin) :
    ContinuousOn (phiFn L v k n) (Ici cMin) :=
  fun _ hξ ↦ (hasDerivAt_phiFn hL hv hk hcMin hξ hnne hne).continuousAt.continuousWithinAt

/-- Continuity of `psiFn \tau k n` on `[cMin, \infty)` under non-extinction. -/
theorem continuousOn_psiFn {τ k n cMin : ℝ}
    (hτ : 0 < τ) (hk : 0 < k) (hcMin : 0 < cMin)
    (hnne : n ≠ 1) (hne : NonExtinct τ 1 k n cMin) :
    ContinuousOn (psiFn τ k n) (Ici cMin) := by
  have heq : psiFn τ k n = phiFn τ 1 k n := funext (psiFn_eq_phiFn τ k n)
  rw [heq]
  exact continuousOn_phiFn hτ zero_lt_one hk hcMin hnne hne

/-- Strict monotonicity of `\Phi` on `[cMin, \infty)` under non-extinction. -/
theorem strictMonoOn_phiFn {L v k n cMin : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hcMin : 0 < cMin)
    (hnne : n ≠ 1) (hne : NonExtinct L v k n cMin) :
    StrictMonoOn (phiFn L v k n) (Ici cMin) :=
  strictMonoOn_of_deriv_pos (convex_Ici cMin)
    (continuousOn_phiFn hL hv hk hcMin hnne hne) fun ξ hξ ↦ by
      rw [interior_Ici] at hξ
      exact deriv_phiFn_pos hL hv hk hcMin hξ.le hnne hne

/-- Strict concavity of `\Phi` on `(0, \infty)` when `n > 1`. -/
theorem strictConcaveOn_phiFn {L v k n : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hn : 1 < n) :
    StrictConcaveOn ℝ (Ioi 0) (phiFn L v k n) := by
  have hcMin : ∀ ξ ∈ Ioi (0 : ℝ), ∃ cMin > 0, cMin < ξ := fun ξ hξ ↦
    ⟨ξ / 2, by linarith [mem_Ioi.1 hξ], by linarith [mem_Ioi.1 hξ]⟩
  have hcont : ContinuousOn (phiFn L v k n) (Ioi 0) := fun ξ hξ ↦ by
    obtain ⟨c, hc0, hcx⟩ := hcMin ξ hξ
    exact (hasDerivAt_phiFn hL hv hk hc0 hcx.le hn.ne'
      (nonExtinct_of_one_lt hn)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (deriv (phiFn L v k n)) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun ξ hξ ↦ ?_) fun ξ hξ ↦ ?_
    · obtain ⟨c, hc0, hcx⟩ := hcMin ξ hξ
      exact (hasDerivAt_deriv_phiFn hL hv hk hc0 hcx hn.ne'
        (nonExtinct_of_one_lt hn)).continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hξ
      obtain ⟨c, hc0, hcx⟩ := hcMin ξ hξ
      rw [(hasDerivAt_deriv_phiFn hL hv hk hc0 hcx hn.ne'
        (nonExtinct_of_one_lt hn)).deriv]
      have hcoef : 0 < k * L * (n - 1) * n / v := by
        have hn1 : 0 < n - 1 := sub_pos.2 hn
        have hn0 : 0 < n := zero_lt_one.trans hn
        positivity
      have hpow1 : 0 < (1 + k * L * (n - 1) / v * ξ ^ (n - 1)) ^ (-((2 * n - 1) / (n - 1))) :=
        Real.rpow_pos_of_pos
          (one_add_alpha_rpow_pos hL hv hk hc0 hcx.le hn.ne' (nonExtinct_of_one_lt hn)) _
      have hpow2 : 0 < ξ ^ (n - 2) := Real.rpow_pos_of_pos hξ _
      nlinarith [mul_pos hcoef (mul_pos hpow1 hpow2)]
  exact StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) hcont (by rwa [interior_Ioi])

/-- Strict convexity of `\Phi` on `[cMin, \infty)` when `0 < n < 1` and `NonExtinct L v k n cMin`.
-/
theorem strictConvexOn_phiFn {L v k n cMin : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hn0 : 0 < n) (hn1 : n < 1)
    (hcMin : 0 < cMin) (hne : NonExtinct L v k n cMin) :
    StrictConvexOn ℝ (Ici cMin) (phiFn L v k n) := by
  have hcont := continuousOn_phiFn hL hv hk hcMin hn1.ne hne
  have hmono : StrictMonoOn (deriv (phiFn L v k n)) (Ioi cMin) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi cMin) (fun ξ hξ ↦ ?_) fun ξ hξ ↦ ?_
    · exact (hasDerivAt_deriv_phiFn hL hv hk hcMin hξ hn1.ne hne).continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hξ
      rw [(hasDerivAt_deriv_phiFn hL hv hk hcMin hξ hn1.ne hne).deriv]
      have hξ_pos : 0 < ξ := hcMin.trans hξ
      have hneg : k * L * (n - 1) * n / v < 0 := by
        have h1 : n - 1 < 0 := sub_neg.2 hn1
        have h2 : k * L * (n - 1) * n < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hk hL) h1) hn0
        exact div_neg_of_neg_of_pos h2 hv
      have hpow1 : 0 < (1 + k * L * (n - 1) / v * ξ ^ (n - 1)) ^ (-((2 * n - 1) / (n - 1))) :=
        Real.rpow_pos_of_pos (one_add_alpha_rpow_pos hL hv hk hcMin hξ.le hn1.ne hne) _
      have hpow2 : 0 < ξ ^ (n - 2) := Real.rpow_pos_of_pos hξ_pos _
      nlinarith [mul_neg_of_neg_of_pos hneg (mul_pos hpow1 hpow2)]
  exact StrictMonoOn.strictConvexOn_of_deriv (convex_Ici cMin) hcont (by rwa [interior_Ici])

/-- Strict monotonicity of `\Psi` on `[cMin, \infty)` under non-extinction. -/
theorem strictMonoOn_psiFn {τ k n cMin : ℝ}
    (hτ : 0 < τ) (hk : 0 < k) (hcMin : 0 < cMin) (hnne : n ≠ 1) (hne : NonExtinct τ 1 k n cMin) :
    StrictMonoOn (psiFn τ k n) (Ici cMin) := by
  have heq : psiFn τ k n = phiFn τ 1 k n := funext (psiFn_eq_phiFn τ k n)
  rw [heq]
  exact strictMonoOn_phiFn hτ zero_lt_one hk hcMin hnne hne

/-- Strict concavity of `\Psi` on `(0, \infty)` when `n > 1`. -/
theorem strictConcaveOn_psiFn {τ k n : ℝ}
    (hτ : 0 < τ) (hk : 0 < k) (hn : 1 < n) :
    StrictConcaveOn ℝ (Ioi 0) (psiFn τ k n) := by
  have heq : psiFn τ k n = phiFn τ 1 k n := funext (psiFn_eq_phiFn τ k n)
  rw [heq]
  exact strictConcaveOn_phiFn hτ zero_lt_one hk hn

/-- Antitonicity of `deriv (phiFn L v k n)` on `(0, \infty)` when `n > 1`. -/
theorem antitoneOn_deriv_phiFn {L v k n : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hn : 1 < n) :
    AntitoneOn (deriv (phiFn L v k n)) (Ioi 0) :=
  (strictConcaveOn_phiFn hL hv hk hn).concaveOn.antitoneOn_deriv (fun _ hx ↦
    (hasDerivAt_phiFn hL hv hk hx le_rfl hn.ne' (nonExtinct_of_one_lt hn)).differentiableAt)

/-- Antitonicity of `deriv (psiFn \tau k n)` on `(0, \infty)` when `n > 1`. -/
theorem antitoneOn_deriv_psiFn {τ k n : ℝ}
    (hτ : 0 < τ) (hk : 0 < k) (hn : 1 < n) :
    AntitoneOn (deriv (psiFn τ k n)) (Ioi 0) := by
  have heq : psiFn τ k n = phiFn τ 1 k n := funext (psiFn_eq_phiFn τ k n)
  rw [heq]
  exact antitoneOn_deriv_phiFn hτ zero_lt_one hk hn

/-- Strict positivity of `\Psi(\xi)` on `[cMin, \infty)` under non-extinction. -/
theorem psiFn_pos {τ k n ξ cMin : ℝ}
    (hτ : 0 < τ) (hk : 0 < k) (hcMin : 0 < cMin) (hξ : cMin ≤ ξ)
    (hnne : n ≠ 1) (hne : NonExtinct τ 1 k n cMin) :
    0 < psiFn τ k n ξ := by
  rw [psiFn_eq_phiFn]
  exact phiFn_pos hτ zero_lt_one hk hcMin hξ hnne hne

/-- Concavity tangent inequality on a convex set `s`: for `x, y ∈ s` with `f` differentiable
at `y`, `f x - f y ≤ deriv f y * (x - y)`. -/
theorem sub_le_deriv_mul_sub_of_concaveOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ s f) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hdiff : DifferentiableAt ℝ f y) :
    f x - f y ≤ deriv f y * (x - y) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hs := hf.deriv_le_slope hx hy hxy hdiff
    rw [slope_def_field] at hs
    have hsub : 0 < y - x := sub_pos.2 hxy
    have hmul := mul_le_mul_of_nonneg_right hs hsub.le
    rw [div_mul_cancel₀ _ hsub.ne'] at hmul
    linarith
  · simp
  · have hs := hf.slope_le_deriv hy hx hyx hdiff
    rw [slope_def_field] at hs
    have hsub : 0 < x - y := sub_pos.2 hyx
    have hmul := mul_le_mul_of_nonneg_right hs hsub.le
    rw [div_mul_cancel₀ _ hsub.ne'] at hmul
    exact hmul

/-- Strict concavity tangent inequality: for `x, y ∈ s` with `x ≠ y` and `f` differentiable at
`y`, `f x - f y < deriv f y * (x - y)`. -/
theorem sub_lt_deriv_mul_sub_of_strictConcaveOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ s f) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxy_ne : x ≠ y) (hdiff : DifferentiableAt ℝ f y) :
    f x - f y < deriv f y * (x - y) := by
  rcases hxy_ne.lt_or_gt with hxy | hyx
  · have hs := hf.deriv_lt_slope hx hy hxy hdiff
    rw [slope_def_field] at hs
    have hsub : 0 < y - x := sub_pos.2 hxy
    have hmul := mul_lt_mul_of_pos_right hs hsub
    rw [div_mul_cancel₀ _ hsub.ne'] at hmul
    linarith
  · have hs := hf.slope_lt_deriv hy hx hyx hdiff
    rw [slope_def_field] at hs
    have hsub : 0 < x - y := sub_pos.2 hyx
    have hmul := mul_lt_mul_of_pos_right hs hsub
    rw [div_mul_cancel₀ _ hsub.ne'] at hmul
    exact hmul

/-- Convexity tangent inequality on a convex set `s`: for `x, y ∈ s` with `f` differentiable
at `y`, `deriv f y * (x - y) ≤ f x - f y`. -/
theorem deriv_mul_sub_le_sub_of_convexOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ s f) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hdiff : DifferentiableAt ℝ f y) :
    deriv f y * (x - y) ≤ f x - f y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hs := hf.slope_le_deriv hx hy hxy hdiff
    rw [slope_def_field] at hs
    have hsub : 0 < y - x := sub_pos.2 hxy
    have hmul := mul_le_mul_of_nonneg_right hs hsub.le
    rw [div_mul_cancel₀ _ hsub.ne'] at hmul
    linarith
  · simp
  · have hs := hf.deriv_le_slope hy hx hyx hdiff
    rw [slope_def_field] at hs
    have hsub : 0 < x - y := sub_pos.2 hyx
    have hmul := mul_le_mul_of_nonneg_right hs hsub.le
    rw [div_mul_cancel₀ _ hsub.ne'] at hmul
    exact hmul

/-- Strict convexity tangent inequality: for `x, y ∈ s` with `x ≠ y` and `f` differentiable at
`y`, `deriv f y * (x - y) < f x - f y`. -/
theorem deriv_mul_sub_lt_sub_of_strictConvexOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxy_ne : x ≠ y) (hdiff : DifferentiableAt ℝ f y) :
    deriv f y * (x - y) < f x - f y := by
  rcases hxy_ne.lt_or_gt with hxy | hyx
  · have hs := hf.slope_lt_deriv hx hy hxy hdiff
    rw [slope_def_field] at hs
    have hsub : 0 < y - x := sub_pos.2 hxy
    have hmul := mul_lt_mul_of_pos_right hs hsub
    rw [div_mul_cancel₀ _ hsub.ne'] at hmul
    linarith
  · have hs := hf.deriv_lt_slope hy hx hyx hdiff
    rw [slope_def_field] at hs
    have hsub : 0 < x - y := sub_pos.2 hyx
    have hmul := mul_lt_mul_of_pos_right hs hsub
    rw [div_mul_cancel₀ _ hsub.ne'] at hmul
    exact hmul

/-- Secant line lower bound for a concave function on `[a, b]`. -/
theorem secantLine_le_of_concaveOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ s f) {a b ξ : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a < b) (hξa : a ≤ ξ) (hξb : ξ ≤ b) :
    secantLine f a b ξ ≤ f ξ := by
  have hba : 0 < b - a := sub_pos.2 hab
  let t₀ : ℝ := (b - ξ) / (b - a)
  let t₁ : ℝ := (ξ - a) / (b - a)
  have ht₀ : 0 ≤ t₀ := div_nonneg (sub_nonneg.2 hξb) hba.le
  have ht₁ : 0 ≤ t₁ := div_nonneg (sub_nonneg.2 hξa) hba.le
  have hsum : t₀ + t₁ = 1 := by
    simp only [t₀, t₁]
    field_simp [hba.ne']
    ring
  have hpt : t₀ • a + t₁ • b = ξ := by
    simp only [smul_eq_mul, t₀, t₁]
    field_simp [hba.ne']
    ring
  have hconc := hf.2 ha hb ht₀ ht₁ hsum
  rw [hpt, smul_eq_mul, smul_eq_mul] at hconc
  refine le_trans ?_ hconc
  simp only [secantLine_apply, t₀, t₁]
  field_simp [hba.ne']
  ring_nf
  rfl

/-- Strict secant line lower bound for a strictly concave function on `(a, b)`. -/
theorem secantLine_lt_of_strictConcaveOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ s f) {a b ξ : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a < b) (hξa : a < ξ) (hξb : ξ < b) :
    secantLine f a b ξ < f ξ := by
  have hba : 0 < b - a := sub_pos.2 hab
  let t₀ : ℝ := (b - ξ) / (b - a)
  let t₁ : ℝ := (ξ - a) / (b - a)
  have ht₀ : 0 < t₀ := div_pos (sub_pos.2 hξb) hba
  have ht₁ : 0 < t₁ := div_pos (sub_pos.2 hξa) hba
  have hsum : t₀ + t₁ = 1 := by
    simp only [t₀, t₁]
    field_simp [hba.ne']
    ring
  have hpt : t₀ • a + t₁ • b = ξ := by
    simp only [smul_eq_mul, t₀, t₁]
    field_simp [hba.ne']
    ring
  have hconc := hf.2 ha hb hab.ne ht₀ ht₁ hsum
  rw [hpt, smul_eq_mul, smul_eq_mul] at hconc
  refine lt_of_eq_of_lt ?_ hconc
  simp only [secantLine_apply, t₀, t₁]
  field_simp [hba.ne']
  ring

end KernelCalculus

/-! ### 3. Periodic Integral Shifts, Weierstrass Integral, and Periodic Extensions -/

section PeriodicAndTrigIntegrals

/-- Translating a `τ`-periodic function leaves its integral over any full period `[a, a + τ]`
invariant. -/
theorem intervalIntegral_periodic_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {τ : ℝ} (hper : Function.Periodic f τ) (a s : ℝ) :
    ∫ t in a..a + τ, f (t - s) = ∫ t in a..a + τ, f t := by
  rw [intervalIntegral.integral_comp_sub_right f s]
  simpa [add_sub_right_comm] using hper.intervalIntegral_add_eq (a - s) a

/-- Translating a `τ`-periodic function leaves its set integral over `[0, τ)` invariant. -/
theorem setIntegral_Ico_periodic_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {τ : ℝ} (hτ : 0 ≤ τ) (hper : Function.Periodic f τ) (s : ℝ) :
    ∫ t in Ico 0 τ, f (t - s) = ∫ t in Ico 0 τ, f t := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ]
  simpa using intervalIntegral_periodic_sub hper 0 s

/-- Exact Weierstrass trigonometric integral over a full period: for `|b| < a`,
`∫ θ in 0..(2 * π), (a + b * sin θ)⁻¹ = 2 * π / √(a^2 - b^2)`. -/
theorem intervalIntegral_inv_add_mul_sin_two_pi {a b : ℝ} (hb : |b| < a) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (a + b * Real.sin θ)⁻¹ =
      2 * Real.pi / Real.sqrt (a ^ 2 - b ^ 2) := by
  have ha : 0 < a := (abs_nonneg b).trans_lt hb
  have hab_sq : 0 < a ^ 2 - b ^ 2 := by
    have hbm : |b| ^ 2 < a ^ 2 := sq_lt_sq' (by linarith [abs_nonneg b]) hb
    rw [sq_abs] at hbm
    linarith
  let r : ℝ := Real.sqrt (a ^ 2 - b ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 hab_sq
  have hr_sq : r ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hab_sq.le
  have hcos_pos : ∀ θ : ℝ, 0 < a + b * Real.cos θ := fun θ ↦ by
    have hle : |b * Real.cos θ| ≤ |b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one θ)
    linarith [(abs_lt.1 (hle.trans_lt hb)).1]
  have hcos_neg : ∀ θ : ℝ, 0 < a - b * Real.cos θ := fun θ ↦ by
    have hle : |b * Real.cos θ| ≤ |b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one θ)
    linarith [(abs_lt.1 (hle.trans_lt hb)).2]
  have hsymm_denom : ∀ θ : ℝ, 0 < a ^ 2 - b ^ 2 * Real.cos θ ^ 2 := fun θ ↦ by
    have hprod : a ^ 2 - b ^ 2 * Real.cos θ ^ 2 =
        (a + b * Real.cos θ) * (a - b * Real.cos θ) := by ring
    rw [hprod]
    exact mul_pos (hcos_pos θ) (hcos_neg θ)
  let g : ℝ → ℝ := fun θ ↦ (a + b * Real.cos θ)⁻¹
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp only [g, Real.cos_add_two_pi]
  have hg_even : ∀ θ : ℝ, g (-θ) = g θ := fun θ ↦ by simp only [g, Real.cos_neg]
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul Real.continuous_cos)).inv₀ fun θ ↦
      (hcos_pos θ).ne'
  have hsin_eq : (fun θ ↦ (a + b * Real.sin θ)⁻¹) = fun θ ↦ g (θ - Real.pi / 2) := by
    ext θ
    simp only [g, Real.cos_sub_pi_div_two]
  have hshift1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (a + b * Real.sin θ)⁻¹ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    rw [hsin_eq]
    simpa using intervalIntegral_periodic_sub hg_per 0 (Real.pi / 2)
  have hshift2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∫ θ in (-Real.pi)..Real.pi, g θ := by
    simpa [zero_add, neg_add_eq_sub, two_mul] using hg_per.intervalIntegral_add_eq 0 (-Real.pi)
  have heven_int : ∫ θ in (-Real.pi)..Real.pi, g θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have hsplit : (∫ θ in (-Real.pi)..0, g θ) + (∫ θ in (0 : ℝ)..Real.pi, g θ) =
        ∫ θ in (-Real.pi)..Real.pi, g θ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-Real.pi) 0)
        (hg_cont.intervalIntegrable (μ := volume) 0 Real.pi)
    have hneg : ∫ θ in (-Real.pi)..0, g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
      have hcomp := intervalIntegral.integral_comp_neg g (a := -Real.pi) (b := 0)
      have heq : (fun x ↦ g (-x)) = g := funext hg_even
      simpa [heq, neg_zero, neg_neg] using hcomp
    rw [← hsplit, hneg, two_mul]
  have hfold_half : ∫ θ in (0 : ℝ)..Real.pi, g θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (2 * a) / (a ^ 2 - b ^ 2 * Real.cos θ ^ 2) := by
    have hsplit : (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) +
        (∫ θ in (Real.pi / 2)..Real.pi, g θ) = ∫ θ in (0 : ℝ)..Real.pi, g θ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
        (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
    have hsub : ∫ θ in (Real.pi / 2)..Real.pi, g θ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (a - b * Real.cos θ)⁻¹ := by
      have hcomp := intervalIntegral.integral_comp_sub_left g Real.pi
        (a := 0) (b := Real.pi / 2)
      have h1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      have h2 : Real.pi - 0 = Real.pi := sub_zero _
      rw [h1, h2] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [g, Real.cos_pi_sub]
      congr 1
      ring
    have hcont_neg : Continuous (fun θ ↦ (a - b * Real.cos θ)⁻¹) :=
      (continuous_const.sub (continuous_const.mul Real.continuous_cos)).inv₀ fun θ ↦
        (hcos_neg θ).ne'
    rw [← hsplit, hsub, ← intervalIntegral.integral_add
      (hg_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hcont_neg.intervalIntegrable (μ := volume) 0 (Real.pi / 2))]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [g]
    have hp := (hcos_pos θ).ne'
    have hn := (hcos_neg θ).ne'
    have hd := (hsymm_denom θ).ne'
    field_simp [hp, hn, hd]
    ring
  let F : ℝ → ℝ := fun θ ↦ (2 / r) * Real.arctan (a / r * Real.tan θ)
  have hF_deriv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((2 * a) / (a ^ 2 - b ^ 2 * Real.cos θ ^ 2)) θ := by
    intro θ hθ
    have hθ_mem : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨(neg_lt_zero.2 Real.pi_div_two_pos).trans hθ.1, hθ.2⟩
    have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ_mem).ne'
    have htan := (Real.hasDerivAt_tan hcos_ne).const_mul (a / r)
    have harc := ((Real.hasDerivAt_arctan (a / r * Real.tan θ)).comp θ htan).const_mul (2 / r)
    refine harc.congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    have hd := (hsymm_denom θ).ne'
    have h1u : 1 + (a / r * (Real.sin θ / Real.cos θ)) ^ 2 ≠ 0 := by positivity
    have htrig_id : r ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2 =
        a ^ 2 - b ^ 2 * Real.cos θ ^ 2 := by
      rw [hr_sq]
      linear_combination a ^ 2 * (Real.sin_sq_add_cos_sq θ)
    have hdenom_pos : r ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2 ≠ 0 := by
      rw [htrig_id]
      exact hd
    calc 2 / r * (1 / (1 + (a / r * (Real.sin θ / Real.cos θ)) ^ 2) *
            (a / r * (1 / Real.cos θ ^ 2)))
        = 2 * a / (r ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2) := by
          field_simp [hr.ne', hcos_ne, h1u, hdenom_pos]
      _ = 2 * a / (a ^ 2 - b ^ 2 * Real.cos θ ^ 2) := by rw [htrig_id]
  have hcont_integrand :
      Continuous (fun θ ↦ (2 * a) / (a ^ 2 - b ^ 2 * Real.cos θ ^ 2)) :=
    continuous_const.div (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2)))
      fun θ ↦ (hsymm_denom θ).ne'
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have ht : ContinuousAt F 0 :=
      continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
        (continuousAt_const.mul (Real.continuousAt_tan.2 (by simp))))
    have hF0 : F 0 = 0 := by simp [F]
    simpa [hF0] using ht.tendsto.mono_left nhdsWithin_le_nhds
  have hF_top : Tendsto F (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / r)) := by
    have har_pos : 0 < a / r := div_pos ha hr
    have hmul_top : Tendsto (fun θ ↦ a / r * Real.tan θ) (𝓝[<] (Real.pi / 2)) atTop :=
      Real.tendsto_tan_pi_div_two.const_mul_atTop har_pos
    have harctan : Tendsto (fun θ ↦ Real.arctan (a / r * Real.tan θ))
        (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul_top
    simpa [F, div_mul_div_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using harctan.const_mul (2 / r)
  have hhalf_eval : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (2 * a) / (a ^ 2 - b ^ 2 * Real.cos θ ^ 2) = Real.pi / r := by
    simpa [sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      Real.pi_div_two_pos hF_deriv
      (hcont_integrand.intervalIntegrable 0 (Real.pi / 2)) hF_zero hF_top
  rw [hshift1, hshift2, heven_int, hfold_half, hhalf_eval]
  ring

namespace PeriodicExtension

/-- Wrap `x` into `[a, a + P)` by subtracting an integer multiple of `P`. -/
noncomputable def periodicWrap (a P x : ℝ) : ℝ :=
  x - (⌊(x - a) / P⌋ : ℝ) * P

lemma periodicWrap_apply (a P x : ℝ) :
    periodicWrap a P x = x - (⌊(x - a) / P⌋ : ℝ) * P := rfl

lemma periodicWrap_mem_Ico (a : ℝ) {P : ℝ} (hP : 0 < P) (x : ℝ) :
    periodicWrap a P x ∈ Ico a (a + P) := by
  rw [periodicWrap_apply, mem_Ico]
  have h1 : (⌊(x - a) / P⌋ : ℝ) ≤ (x - a) / P := Int.floor_le _
  have h2 : (x - a) / P < (⌊(x - a) / P⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' : (⌊(x - a) / P⌋ : ℝ) * P ≤ x - a := (le_div_iff₀ hP).1 h1
  have h2' : x - a < ((⌊(x - a) / P⌋ : ℝ) + 1) * P := (div_lt_iff₀ hP).1 h2
  constructor <;> linarith

/-- Extend `f` from `[a, a + P)` to `ℝ` by `P`-periodicity. -/
noncomputable def periodicExtend (a P : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (periodicWrap a P x)

lemma periodicExtend_apply (a P : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    periodicExtend a P f x = f (periodicWrap a P x) := rfl

lemma eqOn_periodicExtend_Ico {a P : ℝ} (hP : 0 < P) (f : ℝ → ℝ) :
    Set.EqOn (periodicExtend a P f) f (Ico a (a + P)) := by
  intro x hx
  rw [periodicExtend_apply, periodicWrap_apply]
  have h0 : 0 ≤ (x - a) / P := div_nonneg (sub_nonneg.2 hx.1) hP.le
  have h1 : (x - a) / P < 1 := (div_lt_one hP).2 (by linarith [hx.2])
  have hfl : ⌊(x - a) / P⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨h0, h1⟩
  simp [hfl]

lemma periodic_periodicExtend {a P : ℝ} (hP : P ≠ 0) (f : ℝ → ℝ) :
    Function.Periodic (periodicExtend a P f) P := by
  intro x
  simp only [periodicExtend_apply, periodicWrap_apply]
  congr 1
  have hdiv : (x + P - a) / P = (x - a) / P + 1 := by
    field_simp [hP]
    ring
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

end PeriodicExtension

/-- Borel measurability of the periodic wrap map `PeriodicExtension.periodicWrap a P`. -/
theorem measurable_periodicWrap (a P : ℝ) : Measurable (PeriodicExtension.periodicWrap a P) := by
  have hfl : Measurable (fun x : ℝ ↦ ((⌊(x - a) / P⌋ : ℝ))) :=
    measurable_from_top.comp (Int.measurable_floor.comp ((measurable_id.sub_const a).div_const P))
  have heq : PeriodicExtension.periodicWrap a P = fun x ↦ x - (⌊(x - a) / P⌋ : ℝ) * P :=
    funext (PeriodicExtension.periodicWrap_apply a P)
  rw [heq]
  exact measurable_id.sub (hfl.mul_const P)

/-- Extending an `a.e.` strongly measurable function from `[0, τ)` (`τ > 0`) by `τ`-periodicity
preserves `AEStronglyMeasurable` on `ℝ`. -/
theorem aestronglyMeasurable_periodicExtend_Ico {τ : ℝ} (hτ : 0 < τ) {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ico 0 τ))) :
    AEStronglyMeasurable (PeriodicExtension.periodicExtend 0 τ u) volume := by
  let g : ℝ → ℝ := hu.mk u
  have hg_meas : Measurable g := hu.stronglyMeasurable_mk.measurable
  have hcomp_meas : StronglyMeasurable (PeriodicExtension.periodicExtend 0 τ g) :=
    (hg_meas.comp (measurable_periodicWrap 0 τ)).stronglyMeasurable
  let N : Set ℝ := {t ∈ Ico 0 τ | u t ≠ g t}
  have hN_vol : volume N = 0 := by
    have hae : (volume.restrict (Ico 0 τ)) {t | u t ≠ g t} = 0 := ae_iff.1 hu.ae_eq_mk
    rwa [Measure.restrict_apply' measurableSet_Ico, inter_comm] at hae
  have hnull_pre : volume (PeriodicExtension.periodicWrap 0 τ ⁻¹' N) = 0 := by
    have hsub : PeriodicExtension.periodicWrap 0 τ ⁻¹' N ⊆
        ⋃ k : ℤ, (fun y ↦ y - (k : ℝ) * τ) ⁻¹' N := by
      intro x hx
      refine mem_iUnion.2 ⟨⌊(x - 0) / τ⌋, ?_⟩
      simpa [PeriodicExtension.periodicWrap_apply] using hx
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    have heq_sub : (fun y ↦ y - (k : ℝ) * τ) = fun y ↦ y + (-((k : ℝ) * τ)) := by
      ext y; ring
    rw [heq_sub, measure_preimage_add_right]
    exact hN_vol
  have hae_ext : PeriodicExtension.periodicExtend 0 τ u =ᵐ[volume]
      PeriodicExtension.periodicExtend 0 τ g := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull_pre
    exact ⟨by simpa using PeriodicExtension.periodicWrap_mem_Ico 0 hτ x, by
      simpa [PeriodicExtension.periodicExtend_apply] using hx⟩
  exact hcomp_meas.aestronglyMeasurable.congr hae_ext.symm

end PeriodicAndTrigIntegrals

end Papers.arxiv_2308_04804.PlugFlowReactor
