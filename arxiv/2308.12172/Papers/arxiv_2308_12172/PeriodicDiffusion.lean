module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Kozyreff, "Multiple-scale analysis of the simplest large-delay differential equation",
arXiv:2308.12172 (2023), https://arxiv.org/abs/2308.12172v1. Original paper copyright (c) 2023
Gregory Kozyreff, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2308_12172.TwoTimeExpansion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Diffusion Profiles and Multiple-Scale Ansatz (Sections 1 & 3)

This module defines the truncated two-time multiple-scale approximation `multiscaleApprox` from
eq. `\label{sol}` of Gregory Kozyreff,
*Multiple-scale analysis of the simplest large-delay differential equation*
(`arXiv:2308.12172`, `KozySIREV2023pourArxiv.tex`), establishes the
delay cancellation ratio `multiscaleFactor_delay_ratio`, packages `C^3` 1-periodic solutions of
`∂_z Y = (1/2) ∂_s² Y` in `PeriodicDiffusionSol`, and instantiates `PeriodicDiffusionSol` on all
real Fourier diffusion modes `exp(-2 n² π² z) cos(2 n π s)`.

## Main declarations

* `Papers.arxiv_2308_12172.multiscaleApprox`, `Papers.arxiv_2308_12172.multiscaleApprox_def`,
  `Papers.arxiv_2308_12172.hasDerivAt_multiscaleApprox`: the truncated multiple-scale
  approximation `r ^ s * exp(-(log r)² z / 2) * Y(s, z)` with `a₁ = -1`, `a₂ = 1 + log r` and its
  exact time derivative.
* `Papers.arxiv_2308_12172.multiscaleFactor_delay_ratio`: exact delay-shift ratio of the
  exponential prefactor `multiscaleFactor`.
* `Papers.arxiv_2308_12172.PeriodicDiffusionSol`,
  `Papers.arxiv_2308_12172.periodicDiffusionSol_fourierMode`: 1-periodic smooth solutions of
  `∂_z Y = (1/2) ∂_s² Y` on `ℝ × [-1, Z]` and concrete instantiation on every Fourier diffusion
  mode.

## Source correspondence

* `KozySIREV2023pourArxiv.tex`:
  - eqs. `\label{sol}` and `\label{intro:diffusion}` (lines 131–140):
    `multiscaleApprox`, `multiscaleFactor_delay_ratio`, `PeriodicDiffusionSol`,
    `periodicDiffusionSol_fourierMode`, `hasDerivAt_multiscaleApprox`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Real Set
open scoped Real

namespace Papers.arxiv_2308_12172

/-- Truncated multiple-scale approximation `y_approx(t) = r ^ s * exp(-(log r)² z / 2) * Y(s, z)`
from eq. `\label{sol}` evaluated at the strained fast coordinate
`s = strainedFastTime (-1) (1 + log r) T t` and slow diffusive time `z = slowTime T t`. -/
def multiscaleApprox (r T : ℝ) (Y : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  let s := strainedFastTime (-1) (1 + Real.log r) T t
  let z := slowTime T t
  multiscaleFactor r s z * Y s z

/-- Definitional unfolding of `multiscaleApprox`. -/
lemma multiscaleApprox_def (r T : ℝ) (Y : ℝ → ℝ → ℝ) (t : ℝ) :
    multiscaleApprox r T Y t =
      multiscaleFactor r (strainedFastTime (-1) (1 + Real.log r) T t) (slowTime T t) *
        Y (strainedFastTime (-1) (1 + Real.log r) T t) (slowTime T t) := rfl

/-- Exact algebraic cancellation identity underlying the two-time expansion at order `O(T⁻²)`:
for `L = log r`, `a₁ = -1`, `a₂ = 1 + L`, `δs = -(a₁ / T + a₂ / T²) = 1/T - (1+L)/T²`, and
`δz = -1 / T²`, the exact exponential factor ratio
`r ^ (s - 1 - δs) * exp(-L² (z - 1/T²) / 2) / (r ^ s * exp(-L² z / 2))` equals
`r⁻¹ * exp(-L * (1/T - (1+L)/T²) + L² / (2 T²))`.
Its Taylor expansion through `O(T⁻²)` combines with `Y(s - 1 - δs, z - 1/T²)` to cancel the
`O(1)`, `O(T⁻¹)`, and `O(T⁻²)` terms identically whenever `Y(s - 1, z) = Y(s, z)` and
`∂_z Y = (1/2) ∂_s² Y`. -/
theorem multiscaleFactor_delay_ratio {r : ℝ} (hr : 0 < r) (T s z : ℝ) :
    multiscaleFactor r (s - (1 - 1 / T + (1 + Real.log r) / T ^ 2)) (z - 1 / T ^ 2) =
      r⁻¹ * Real.exp (Real.log r / T - (Real.log r + (Real.log r) ^ 2 / 2) / T ^ 2) *
        multiscaleFactor r s z := by
  rw [multiscaleFactor_def, multiscaleFactor_def, Real.rpow_def_of_pos hr,
    Real.rpow_def_of_pos hr]
  have hrinv : r⁻¹ = Real.exp (-Real.log r) := by
    rw [Real.exp_neg, Real.exp_log hr]
  rw [hrinv, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Hypothesis bundle for a smooth 1-periodic solution `Y(s, z)` of `∂_z Y = (1/2) ∂_s² Y` on a
diffusive time slab `z ∈ [-1, Z]`, encoding `C^3` spatial and `C^2` time regularity and
uniform derivative bounds on `ℝ × [-1, Z]`. -/
structure PeriodicDiffusionSol (Z : ℝ) (Y Ys Yss Yz : ℝ → ℝ → ℝ) : Prop where
  periodic : ∀ s z : ℝ, Y (s - 1) z = Y s z
  periodic_s : ∀ s z : ℝ, Ys (s - 1) z = Ys s z
  periodic_ss : ∀ s z : ℝ, Yss (s - 1) z = Yss s z
  periodic_z : ∀ s z : ℝ, Yz (s - 1) z = Yz s z
  pde : ∀ s z : ℝ, Yz s z = (1 / 2) * Yss s z
  hasFDeriv_Y : ∀ s z : ℝ,
    HasFDerivAt (fun p : ℝ × ℝ ↦ Y p.1 p.2)
      (Ys s z • ContinuousLinearMap.fst ℝ ℝ ℝ + Yz s z • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, z)
  taylor_bound : ∃ M > 0, ∀ (s z ds dz : ℝ), z ∈ Icc (-1) Z → |ds| ≤ 1 → |dz| ≤ 1 →
    |Y s z| ≤ M ∧ |Ys s z| ≤ M ∧ |Yss s z| ≤ M ∧ |Yz s z| ≤ M ∧
    |Y (s + ds) (z + dz) - (Y s z + ds * Ys s z + dz * Yz s z + (ds ^ 2 / 2) * Yss s z)| ≤
      M * (|ds| ^ 3 + |ds| * |dz| + |dz| ^ 2)

/-- Instantiation of `PeriodicDiffusionSol` on every real Fourier diffusion mode
`Y(s, z) = exp(-2 n² π² z) * cos(2 n π s)`. -/
theorem periodicDiffusionSol_fourierMode (n : ℤ) (Z : ℝ) :
    let Λ : ℝ := 2 * n * π
    let Y : ℝ → ℝ → ℝ := fun s z ↦ Real.exp (-(Λ ^ 2 / 2) * z) * Real.cos (Λ * s)
    let Ys : ℝ → ℝ → ℝ := fun s z ↦ -Λ * Real.exp (-(Λ ^ 2 / 2) * z) * Real.sin (Λ * s)
    let Yss : ℝ → ℝ → ℝ := fun s z ↦ -(Λ ^ 2) * Real.exp (-(Λ ^ 2 / 2) * z) * Real.cos (Λ * s)
    let Yz : ℝ → ℝ → ℝ := fun s z ↦ -(Λ ^ 2 / 2) * Real.exp (-(Λ ^ 2 / 2) * z) * Real.cos (Λ * s)
    PeriodicDiffusionSol Z Y Ys Yss Yz := by
  intro Λ Y Ys Yss Yz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s z
    simp only [Y]
    congr 1
    have : Λ * (s - 1) = Λ * s - (n : ℝ) * (2 * π) := by simp only [Λ]; ring
    rw [this, Real.cos_sub_int_mul_two_pi]
  · intro s z
    simp only [Ys]
    congr 1
    have : Λ * (s - 1) = Λ * s - (n : ℝ) * (2 * π) := by simp only [Λ]; ring
    rw [this, Real.sin_sub_int_mul_two_pi]
  · intro s z
    simp only [Yss]
    congr 1
    have : Λ * (s - 1) = Λ * s - (n : ℝ) * (2 * π) := by simp only [Λ]; ring
    rw [this, Real.cos_sub_int_mul_two_pi]
  · intro s z
    simp only [Yz]
    congr 1
    have : Λ * (s - 1) = Λ * s - (n : ℝ) * (2 * π) := by simp only [Λ]; ring
    rw [this, Real.cos_sub_int_mul_two_pi]
  · intro s z
    simp only [Yz, Yss]
    ring
  · intro s z
    have hs : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos (Λ * p.1))
        ((-Λ * Real.sin (Λ * s)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, z) := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ Λ * p.1)
          (Λ • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, z) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul Λ
      have h2 := (Real.hasDerivAt_cos (Λ * s)).comp_hasFDerivAt (s, z) h1
      refine h2.congr_fderiv ?_
      ext
      · simp [mul_comm]
      · simp
    have hz : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.exp (-(Λ ^ 2 / 2) * p.2))
        ((-(Λ ^ 2 / 2) * Real.exp (-(Λ ^ 2 / 2) * z)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, z) := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -(Λ ^ 2 / 2) * p.2)
          ((-(Λ ^ 2 / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, z) :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul _
      have h2 := (Real.hasDerivAt_exp (-(Λ ^ 2 / 2) * z)).comp_hasFDerivAt (s, z) h1
      refine h2.congr_fderiv ?_
      ext
      · simp
      · simp [mul_comm]
    have hprod := hz.mul hs
    refine hprod.congr_fderiv ?_
    ext
    · simp [Ys, mul_comm, mul_left_comm, mul_assoc]
    · simp [Yz, mul_comm, mul_left_comm]
  · set k : ℝ := Λ ^ 2 / 2
    set B : ℝ := Real.exp (Λ ^ 2)
    set M : ℝ := max 1 (B * (1 + |Λ| + Λ ^ 2 + k +
      (2 * |Λ| ^ 3 + k * Real.exp k * (|Λ| + k) + k ^ 2 * Real.exp k)))
    refine ⟨M, by positivity, ?_⟩
    intro s z ds dz hz hds hdz
    have hk0 : 0 ≤ k := by positivity
    have hexp_bd : ∀ u : ℝ, u ∈ Icc (-2 : ℝ) (Z + 1) →
        Real.exp (-k * u) ≤ B := fun u hu ↦ by
      apply Real.exp_le_exp.mpr
      have hu2 : -2 ≤ u := hu.1
      have h2k : 2 * k = Λ ^ 2 := by simp only [k]; ring
      nlinarith
    have hzb : z ∈ Icc (-2 : ℝ) (Z + 1) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hzdz : z + dz ∈ Icc (-2 : ℝ) (Z + 1) :=
      ⟨by linarith [hz.1, (abs_le.mp hdz).1], by linarith [hz.2, (abs_le.mp hdz).2]⟩
    have hE : Real.exp (-k * z) ≤ B := hexp_bd z hzb
    have hEdz : Real.exp (-k * (z + dz)) ≤ B := hexp_bd (z + dz) hzdz
    have hEpos : 0 < Real.exp (-k * z) := Real.exp_pos _
    have hEdzpos : 0 < Real.exp (-k * (z + dz)) := Real.exp_pos _
    have hB_pos : 0 ≤ B := (Real.exp_pos _).le
    have hrest_nn : 0 ≤ |Λ| + Λ ^ 2 + k +
        (2 * |Λ| ^ 3 + k * Real.exp k * (|Λ| + k) + k ^ 2 * Real.exp k) := by positivity
    have hB_le_M : B ≤ M := by
      have h1 : 1 ≤ 1 + |Λ| + Λ ^ 2 + k +
          (2 * |Λ| ^ 3 + k * Real.exp k * (|Λ| + k) + k ^ 2 * Real.exp k) := by linarith
      calc B = B * 1 := (mul_one B).symm
        _ ≤ B * (1 + |Λ| + Λ ^ 2 + k +
            (2 * |Λ| ^ 3 + k * Real.exp k * (|Λ| + k) + k ^ 2 * Real.exp k)) :=
              mul_le_mul_of_nonneg_left h1 hB_pos
        _ ≤ M := le_max_right _ _
    have hY_bd : |Y s z| ≤ M := by
      rw [show Y s z = Real.exp (-k * z) * Real.cos (Λ * s) from rfl, abs_mul, abs_of_pos hEpos]
      exact (mul_le_of_le_one_right hEpos.le (Real.abs_cos_le_one _)).trans (hE.trans hB_le_M)
    have hYs_bd : |Ys s z| ≤ M := by
      rw [show Ys s z = -Λ * Real.exp (-k * z) * Real.sin (Λ * s) from rfl,
        abs_mul, abs_mul, abs_neg, abs_of_pos hEpos]
      have h1 : |Λ| * Real.exp (-k * z) * |Real.sin (Λ * s)| ≤ B * |Λ| := by
        calc |Λ| * Real.exp (-k * z) * |Real.sin (Λ * s)|
            ≤ |Λ| * Real.exp (-k * z) * 1 := by gcongr; exact Real.abs_sin_le_one _
          _ ≤ B * |Λ| := by rw [mul_one, mul_comm]; gcongr
      refine h1.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hB_pos) (le_max_right _ _))
      have hnn : 0 ≤ 1 + Λ ^ 2 + k +
          (2 * |Λ| ^ 3 + k * Real.exp k * (|Λ| + k) + k ^ 2 * Real.exp k) := by positivity
      linarith
    have hYss_bd : |Yss s z| ≤ M := by
      rw [show Yss s z = -(Λ ^ 2) * Real.exp (-k * z) * Real.cos (Λ * s) from rfl,
        abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg Λ), abs_of_pos hEpos]
      have h1 : Λ ^ 2 * Real.exp (-k * z) * |Real.cos (Λ * s)| ≤ B * Λ ^ 2 := by
        calc Λ ^ 2 * Real.exp (-k * z) * |Real.cos (Λ * s)|
            ≤ Λ ^ 2 * Real.exp (-k * z) * 1 := by gcongr; exact Real.abs_cos_le_one _
          _ ≤ B * Λ ^ 2 := by rw [mul_one, mul_comm]; gcongr
      refine h1.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hB_pos) (le_max_right _ _))
      have hnn : 0 ≤ 1 + |Λ| + k +
          (2 * |Λ| ^ 3 + k * Real.exp k * (|Λ| + k) + k ^ 2 * Real.exp k) := by positivity
      linarith
    have hYz_bd : |Yz s z| ≤ M := by
      rw [show Yz s z = -k * Real.exp (-k * z) * Real.cos (Λ * s) from rfl,
        abs_mul, abs_mul, abs_neg, abs_of_nonneg hk0, abs_of_pos hEpos]
      have h1 : k * Real.exp (-k * z) * |Real.cos (Λ * s)| ≤ B * k := by
        calc k * Real.exp (-k * z) * |Real.cos (Λ * s)|
            ≤ k * Real.exp (-k * z) * 1 := by gcongr; exact Real.abs_cos_le_one _
          _ ≤ B * k := by rw [mul_one, mul_comm]; gcongr
      refine h1.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hB_pos) (le_max_right _ _))
      have hnn : 0 ≤ 1 + |Λ| + Λ ^ 2 +
          (2 * |Λ| ^ 3 + k * Real.exp k * (|Λ| + k) + k ^ 2 * Real.exp k) := by positivity
      linarith
    have hseg_abs : ∀ (a u : ℝ), u ∈ segment ℝ (0 : ℝ) a → |u| ≤ |a| := fun a u hu ↦ by
      rw [segment_eq_image'] at hu
      rcases hu with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simpa [zero_add, smul_eq_mul, abs_mul, abs_of_nonneg ht0] using
        mul_le_of_le_one_left (abs_nonneg a) ht1
    have hcos_tay : |Real.cos (Λ * (s + ds)) -
        (Real.cos (Λ * s) - Λ * ds * Real.sin (Λ * s) - (Λ * ds) ^ 2 / 2 * Real.cos (Λ * s))| ≤
        2 * |Λ| ^ 3 * |ds| ^ 3 := by
      set θ : ℝ := Λ * ds
      have harg : Λ * (s + ds) = Λ * s + θ := by ring
      rw [harg, Real.cos_add]
      have hid : Real.cos (Λ * s) * Real.cos θ - Real.sin (Λ * s) * Real.sin θ -
          (Real.cos (Λ * s) - θ * Real.sin (Λ * s) - θ ^ 2 / 2 * Real.cos (Λ * s)) =
          Real.cos (Λ * s) * (Real.cos θ - (1 - θ ^ 2 / 2)) -
            Real.sin (Λ * s) * (Real.sin θ - θ) := by ring
      rw [hid]
      have hsin_err : |Real.sin θ - θ| ≤ |θ| ^ 3 / 2 := by
        have h1 : ∀ u : ℝ, |Real.cos u - 1| ≤ u ^ 2 / 2 := fun u ↦ by
          have hlo := Real.one_sub_sq_div_two_le_cos (x := u)
          have hhi := Real.cos_le_one u
          rw [abs_le]
          constructor <;> linarith
        have hdiff : Differentiable ℝ (fun u : ℝ ↦ Real.sin u - u) :=
          Real.differentiable_sin.sub differentiable_id
        have hd : ∀ u ∈ segment ℝ (0 : ℝ) θ,
            ‖deriv (fun t : ℝ ↦ Real.sin t - t) u‖ ≤ θ ^ 2 / 2 := fun u hu ↦ by
          have hu_abs := hseg_abs θ u hu
          have hderiv : deriv (fun t : ℝ ↦ Real.sin t - t) u = Real.cos u - 1 :=
            ((Real.hasDerivAt_sin u).sub (hasDerivAt_id u)).deriv
          rw [hderiv, Real.norm_eq_abs]
          calc |Real.cos u - 1| ≤ u ^ 2 / 2 := h1 u
            _ ≤ θ ^ 2 / 2 := by
                have : u ^ 2 ≤ θ ^ 2 := by
                  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
                linarith
        have hmvt := (convex_segment (0 : ℝ) θ).norm_image_sub_le_of_norm_deriv_le
          (fun u _ ↦ hdiff u) hd (left_mem_segment ℝ 0 θ) (right_mem_segment ℝ 0 θ)
        simp only [Real.sin_zero, sub_zero, Real.norm_eq_abs] at hmvt
        calc |Real.sin θ - θ| ≤ θ ^ 2 / 2 * |θ| := hmvt
          _ = |θ| ^ 3 / 2 := by rw [← sq_abs θ]; ring
      have hcos_err : |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ |θ| ^ 3 := by
        have h1 : ∀ v : ℝ, |Real.cos v - 1| ≤ |v| := fun v ↦ by
          by_cases hv2 : |v| ≤ 2
          · have hlo := Real.one_sub_sq_div_two_le_cos (x := v)
            have hhi := Real.cos_le_one v
            have hv_sq : |Real.cos v - 1| ≤ v ^ 2 / 2 := by
              rw [abs_le]
              constructor <;> linarith
            calc |Real.cos v - 1| ≤ v ^ 2 / 2 := hv_sq
              _ = (|v| / 2) * |v| := by rw [← sq_abs v]; ring
              _ ≤ 1 * |v| := by gcongr; linarith
              _ = |v| := one_mul _
          · push Not at hv2
            have hlo : -1 ≤ Real.cos v := Real.neg_one_le_cos v
            have hhi : Real.cos v ≤ 1 := Real.cos_le_one v
            have h2 : |Real.cos v - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
            linarith
        have hsin_sq : ∀ u : ℝ, |Real.sin u - u| ≤ u ^ 2 := fun u ↦ by
          have hdiff' : Differentiable ℝ (fun v : ℝ ↦ Real.sin v - v) :=
            Real.differentiable_sin.sub differentiable_id
          have hd' : ∀ v ∈ segment ℝ (0 : ℝ) u,
              ‖deriv (fun t : ℝ ↦ Real.sin t - t) v‖ ≤ |u| := fun v hv ↦ by
            have hv_abs := hseg_abs u v hv
            have hdv : deriv (fun t : ℝ ↦ Real.sin t - t) v = Real.cos v - 1 :=
              ((Real.hasDerivAt_sin v).sub (hasDerivAt_id v)).deriv
            rw [hdv, Real.norm_eq_abs]
            exact (h1 v).trans hv_abs
          have hmvt' := (convex_segment (0 : ℝ) u).norm_image_sub_le_of_norm_deriv_le
            (fun v _ ↦ hdiff' v) hd' (left_mem_segment ℝ 0 u) (right_mem_segment ℝ 0 u)
          simp only [Real.sin_zero, sub_zero, Real.norm_eq_abs] at hmvt'
          rw [← sq_abs u]
          nlinarith [abs_nonneg u]
        have hdiff : Differentiable ℝ (fun u : ℝ ↦ Real.cos u + u ^ 2 / 2) :=
          Real.differentiable_cos.add ((differentiable_id.pow 2).div_const 2)
        have hd : ∀ u ∈ segment ℝ (0 : ℝ) θ,
            ‖deriv (fun t : ℝ ↦ Real.cos t + t ^ 2 / 2) u‖ ≤ θ ^ 2 := fun u hu ↦ by
          have hu_abs := hseg_abs θ u hu
          have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
            have h := (hasDerivAt_id u).pow 2
            exact (h.congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by norm_num)
          have hderiv : deriv (fun t : ℝ ↦ Real.cos t + t ^ 2 / 2) u = u - Real.sin u := by
            have h := (Real.hasDerivAt_cos u).add (hp.div_const 2)
            refine h.deriv.trans ?_
            ring
          rw [hderiv, Real.norm_eq_abs, abs_sub_comm]
          calc |Real.sin u - u| ≤ u ^ 2 := hsin_sq u
            _ ≤ θ ^ 2 := by
                simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
        have hmvt := (convex_segment (0 : ℝ) θ).norm_image_sub_le_of_norm_deriv_le
          (fun u _ ↦ hdiff u) hd (left_mem_segment ℝ 0 θ) (right_mem_segment ℝ 0 θ)
        simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div, add_zero, Real.norm_eq_abs, sub_zero] at hmvt
        have hsub : Real.cos θ + θ ^ 2 / 2 - 1 = Real.cos θ - (1 - θ ^ 2 / 2) := by ring
        rw [hsub] at hmvt
        calc |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ θ ^ 2 * |θ| := hmvt
          _ = |θ| ^ 3 := by rw [← sq_abs θ]; ring
      calc |Real.cos (Λ * s) * (Real.cos θ - (1 - θ ^ 2 / 2)) -
              Real.sin (Λ * s) * (Real.sin θ - θ)|
          ≤ |Real.cos (Λ * s) * (Real.cos θ - (1 - θ ^ 2 / 2))| +
              |Real.sin (Λ * s) * (Real.sin θ - θ)| := abs_sub _ _
        _ = |Real.cos (Λ * s)| * |Real.cos θ - (1 - θ ^ 2 / 2)| +
              |Real.sin (Λ * s)| * |Real.sin θ - θ| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |θ| ^ 3 + 1 * (|θ| ^ 3 / 2) := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_sin_le_one _
        _ = (3 / 2) * |θ| ^ 3 := by ring
        _ ≤ 2 * |θ| ^ 3 := by
              apply mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (abs_nonneg _) 3)
        _ = 2 * |Λ| ^ 3 * |ds| ^ 3 := by
              simp only [θ, abs_mul, mul_pow]
              ring
    have hexp1_dz : ∀ u ∈ segment ℝ (0 : ℝ) dz,
        |Real.exp (-k * (z + u)) - Real.exp (-k * z)| ≤ B * k * Real.exp k * |u| := fun u hu ↦ by
      have hu_abs := hseg_abs dz u hu
      have hdiff : Differentiable ℝ (fun t : ℝ ↦ Real.exp (-k * (z + t))) :=
        ((differentiable_id.const_add z).const_mul (-k)).exp
      have hd : ∀ v ∈ segment ℝ (0 : ℝ) u,
          ‖deriv (fun t : ℝ ↦ Real.exp (-k * (z + t))) v‖ ≤ B * k * Real.exp k := fun v hv ↦ by
        have hv_abs : |v| ≤ |dz| := (hseg_abs u v hv).trans hu_abs
        have hv_bd : z + v ∈ Icc (-2 : ℝ) (Z + 1) :=
          ⟨by linarith [hz.1, (abs_le.mp (hv_abs.trans hdz)).1],
            by linarith [hz.2, (abs_le.mp (hv_abs.trans hdz)).2]⟩
        have hd_val : deriv (fun t : ℝ ↦ Real.exp (-k * (z + t))) v =
            -k * Real.exp (-k * (z + v)) := by
          have h1 : HasDerivAt (fun t : ℝ ↦ -k * (z + t)) (-k) v := by
            simpa using ((hasDerivAt_id v).const_add z).const_mul (-k)
          simpa [mul_comm] using h1.exp.deriv
        rw [hd_val, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hk0,
          abs_of_pos (Real.exp_pos _)]
        have hEv : Real.exp (-k * (z + v)) ≤ B := hexp_bd (z + v) hv_bd
        calc k * Real.exp (-k * (z + v)) ≤ k * B := mul_le_mul_of_nonneg_left hEv hk0
          _ = B * k * 1 := by ring
          _ ≤ B * k * Real.exp k := by gcongr; exact Real.one_le_exp hk0
      have hmvt := (convex_segment (0 : ℝ) u).norm_image_sub_le_of_norm_deriv_le
        (fun v _ ↦ hdiff v) hd (left_mem_segment ℝ 0 u) (right_mem_segment ℝ 0 u)
      simpa [add_zero, Real.norm_eq_abs] using hmvt
    have hexp_tay : |Real.exp (-k * (z + dz)) - Real.exp (-k * z) * (1 - k * dz)| ≤
        B * k ^ 2 * Real.exp k * |dz| ^ 2 := by
      have hdiff2 : Differentiable ℝ (fun u : ℝ ↦
          Real.exp (-k * (z + u)) - Real.exp (-k * z) * (1 - k * u)) :=
        ((differentiable_id.const_add z).const_mul (-k)).exp.sub
          ((differentiable_const _).mul ((differentiable_const 1).sub
            (differentiable_id.const_mul k)))
      have hd2 : ∀ u ∈ segment ℝ (0 : ℝ) dz,
          ‖deriv (fun t : ℝ ↦ Real.exp (-k * (z + t)) - Real.exp (-k * z) * (1 - k * t)) u‖ ≤
            B * k ^ 2 * Real.exp k * |dz| := fun u hu ↦ by
        have hu_abs := hseg_abs dz u hu
        have h1 : HasDerivAt (fun t : ℝ ↦ -k * (z + t)) (-k) u := by
          simpa using ((hasDerivAt_id u).const_add z).const_mul (-k)
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-k * z) * (1 - k * t))
            (-k * Real.exp (-k * z)) u := by
          have ht : HasDerivAt (fun t : ℝ ↦ 1 - k * t) (-k) u := by
            have h := (hasDerivAt_const u 1).sub ((hasDerivAt_id u).const_mul k)
            exact (h.congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by ring)
          simpa [mul_comm] using ht.const_mul (Real.exp (-k * z))
        have hd_val : deriv (fun t : ℝ ↦
            Real.exp (-k * (z + t)) - Real.exp (-k * z) * (1 - k * t)) u =
            -k * (Real.exp (-k * (z + u)) - Real.exp (-k * z)) := by
          have hsub : HasDerivAt (fun t : ℝ ↦
              Real.exp (-k * (z + t)) - Real.exp (-k * z) * (1 - k * t))
              (Real.exp (-k * (z + u)) * (-k) - (-k * Real.exp (-k * z))) u :=
            h1.exp.sub h2
          rw [hsub.deriv]
          ring
        rw [hd_val, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hk0]
        calc k * |Real.exp (-k * (z + u)) - Real.exp (-k * z)|
            ≤ k * (B * k * Real.exp k * |u|) := mul_le_mul_of_nonneg_left (hexp1_dz u hu) hk0
          _ ≤ k * (B * k * Real.exp k * |dz|) := by gcongr
          _ = B * k ^ 2 * Real.exp k * |dz| := by ring
      have hmvt2 := (convex_segment (0 : ℝ) dz).norm_image_sub_le_of_norm_deriv_le
        (fun u _ ↦ hdiff2 u) hd2 (left_mem_segment ℝ 0 dz) (right_mem_segment ℝ 0 dz)
      simp only [add_zero, mul_zero, sub_zero, mul_one, sub_self, Real.norm_eq_abs] at hmvt2
      calc |Real.exp (-k * (z + dz)) - Real.exp (-k * z) * (1 - k * dz)|
          ≤ B * k ^ 2 * Real.exp k * |dz| * |dz| := hmvt2
        _ = B * k ^ 2 * Real.exp k * |dz| ^ 2 := by ring
    refine ⟨hY_bd, hYs_bd, hYss_bd, hYz_bd, ?_⟩
    have hsplit : Y (s + ds) (z + dz) -
          (Y s z + ds * Ys s z + dz * Yz s z + (ds ^ 2 / 2) * Yss s z) =
        Real.exp (-k * (z + dz)) * (Real.cos (Λ * (s + ds)) -
          (Real.cos (Λ * s) - Λ * ds * Real.sin (Λ * s) - (Λ * ds) ^ 2 / 2 * Real.cos (Λ * s))) +
        (Real.exp (-k * (z + dz)) - Real.exp (-k * z)) *
          (-Λ * ds * Real.sin (Λ * s) - (Λ * ds) ^ 2 / 2 * Real.cos (Λ * s)) +
        (Real.exp (-k * (z + dz)) - Real.exp (-k * z) * (1 - k * dz)) * Real.cos (Λ * s) := by
      simp only [Y, Ys, Yss, Yz, k]
      ring
    rw [hsplit]
    have hterm1 : |Real.exp (-k * (z + dz)) * (Real.cos (Λ * (s + ds)) -
        (Real.cos (Λ * s) - Λ * ds * Real.sin (Λ * s) - (Λ * ds) ^ 2 / 2 * Real.cos (Λ * s)))| ≤
        B * (2 * |Λ| ^ 3) * |ds| ^ 3 := by
      rw [abs_mul, abs_of_pos hEdzpos]
      calc Real.exp (-k * (z + dz)) * |Real.cos (Λ * (s + ds)) -
              (Real.cos (Λ * s) - Λ * ds * Real.sin (Λ * s) -
                (Λ * ds) ^ 2 / 2 * Real.cos (Λ * s))|
          ≤ B * (2 * |Λ| ^ 3 * |ds| ^ 3) :=
              mul_le_mul hEdz hcos_tay (abs_nonneg _) (Real.exp_pos _).le
        _ = B * (2 * |Λ| ^ 3) * |ds| ^ 3 := by ring
    have hterm2 : |(Real.exp (-k * (z + dz)) - Real.exp (-k * z)) *
        (-Λ * ds * Real.sin (Λ * s) - (Λ * ds) ^ 2 / 2 * Real.cos (Λ * s))| ≤
        B * (k * Real.exp k * (|Λ| + k)) * (|ds| * |dz|) := by
      rw [abs_mul]
      have hdz_bd := hexp1_dz dz (right_mem_segment ℝ 0 dz)
      have hds_bd : |-Λ * ds * Real.sin (Λ * s) - (Λ * ds) ^ 2 / 2 * Real.cos (Λ * s)| ≤
          (|Λ| + k) * |ds| := by
        have hds2 : |ds| ^ 2 ≤ |ds| := by
          calc |ds| ^ 2 = |ds| * |ds| := sq _
            _ ≤ 1 * |ds| := mul_le_mul_of_nonneg_right hds (abs_nonneg _)
            _ = |ds| := one_mul _
        have htri : |-Λ * ds * Real.sin (Λ * s) - (Λ * ds) ^ 2 / 2 * Real.cos (Λ * s)| ≤
            |-Λ * ds * Real.sin (Λ * s)| + |(Λ * ds) ^ 2 / 2 * Real.cos (Λ * s)| := abs_sub _ _
        have heq1 : |-Λ * ds * Real.sin (Λ * s)| = |Λ| * |ds| * |Real.sin (Λ * s)| := by
          rw [abs_mul, abs_mul, abs_neg]
        have heq2 : |(Λ * ds) ^ 2 / 2 * Real.cos (Λ * s)| =
            k * |ds| ^ 2 * |Real.cos (Λ * s)| := by
          rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (Λ * ds)), abs_of_pos zero_lt_two, mul_pow,
            sq_abs, show k = Λ ^ 2 / 2 from rfl]
          ring
        calc |-Λ * ds * Real.sin (Λ * s) - (Λ * ds) ^ 2 / 2 * Real.cos (Λ * s)|
            ≤ |-Λ * ds * Real.sin (Λ * s)| + |(Λ * ds) ^ 2 / 2 * Real.cos (Λ * s)| := htri
          _ = |Λ| * |ds| * |Real.sin (Λ * s)| + k * |ds| ^ 2 * |Real.cos (Λ * s)| := by
                rw [heq1, heq2]
          _ ≤ |Λ| * |ds| * 1 + k * |ds| * 1 := by
                gcongr
                · exact Real.abs_sin_le_one _
                · exact Real.abs_cos_le_one _
          _ = (|Λ| + k) * |ds| := by ring
      calc |Real.exp (-k * (z + dz)) - Real.exp (-k * z)| *
              |-Λ * ds * Real.sin (Λ * s) - (Λ * ds) ^ 2 / 2 * Real.cos (Λ * s)|
          ≤ (B * k * Real.exp k * |dz|) * ((|Λ| + k) * |ds|) :=
              mul_le_mul hdz_bd hds_bd (abs_nonneg _) (by positivity)
        _ = B * (k * Real.exp k * (|Λ| + k)) * (|ds| * |dz|) := by ring
    have hterm3 : |(Real.exp (-k * (z + dz)) - Real.exp (-k * z) * (1 - k * dz)) *
        Real.cos (Λ * s)| ≤ B * (k ^ 2 * Real.exp k) * |dz| ^ 2 := by
      rw [abs_mul]
      calc |Real.exp (-k * (z + dz)) - Real.exp (-k * z) * (1 - k * dz)| * |Real.cos (Λ * s)|
          ≤ (B * k ^ 2 * Real.exp k * |dz| ^ 2) * 1 :=
              mul_le_mul hexp_tay (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = B * (k ^ 2 * Real.exp k) * |dz| ^ 2 := by ring
    set t1 := Real.exp (-k * (z + dz)) * (Real.cos (Λ * (s + ds)) -
      (Real.cos (Λ * s) - Λ * ds * Real.sin (Λ * s) - (Λ * ds) ^ 2 / 2 * Real.cos (Λ * s)))
    set t2 := (Real.exp (-k * (z + dz)) - Real.exp (-k * z)) *
      (-Λ * ds * Real.sin (Λ * s) - (Λ * ds) ^ 2 / 2 * Real.cos (Λ * s))
    set t3 := (Real.exp (-k * (z + dz)) - Real.exp (-k * z) * (1 - k * dz)) * Real.cos (Λ * s)
    have htri3 : |t1 + t2 + t3| ≤ |t1| + |t2| + |t3| :=
      (abs_add_le (t1 + t2) t3).trans (add_le_add_left (abs_add_le t1 t2) _)
    have h123 : |t1| + |t2| + |t3| ≤
        B * (2 * |Λ| ^ 3) * |ds| ^ 3 + B * (k * Real.exp k * (|Λ| + k)) * (|ds| * |dz|) +
          B * (k ^ 2 * Real.exp k) * |dz| ^ 2 :=
      add_le_add (add_le_add hterm1 hterm2) hterm3
    have hle1 : B * (2 * |Λ| ^ 3) ≤ M := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hB_pos) (le_max_right _ _)
      have : 0 ≤ 1 + |Λ| + Λ ^ 2 + k + k * Real.exp k * (|Λ| + k) + k ^ 2 * Real.exp k := by
        positivity
      linarith
    have hle2 : B * (k * Real.exp k * (|Λ| + k)) ≤ M := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hB_pos) (le_max_right _ _)
      have : 0 ≤ 1 + |Λ| + Λ ^ 2 + k + 2 * |Λ| ^ 3 + k ^ 2 * Real.exp k := by positivity
      linarith
    have hle3 : B * (k ^ 2 * Real.exp k) ≤ M := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hB_pos) (le_max_right _ _)
      have : 0 ≤ 1 + |Λ| + Λ ^ 2 + k + 2 * |Λ| ^ 3 + k * Real.exp k * (|Λ| + k) := by positivity
      linarith
    calc |t1 + t2 + t3| ≤ |t1| + |t2| + |t3| := htri3
      _ ≤ B * (2 * |Λ| ^ 3) * |ds| ^ 3 + B * (k * Real.exp k * (|Λ| + k)) * (|ds| * |dz|) +
            B * (k ^ 2 * Real.exp k) * |dz| ^ 2 := h123
      _ ≤ M * |ds| ^ 3 + M * (|ds| * |dz|) + M * |dz| ^ 2 := by gcongr
      _ = M * (|ds| ^ 3 + |ds| * |dz| + |dz| ^ 2) := by ring

/-- Derivative of `multiscaleApprox r T Y` for `r > 0` and differentiable `Y`. -/
theorem hasDerivAt_multiscaleApprox {r : ℝ} (hr : 0 < r) (T : ℝ)
    {Y Ys Yz : ℝ → ℝ → ℝ}
    (hY : ∀ s z : ℝ,
      HasFDerivAt (fun p : ℝ × ℝ ↦ Y p.1 p.2)
        (Ys s z • ContinuousLinearMap.fst ℝ ℝ ℝ + Yz s z • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s, z))
    (t : ℝ) :
    let a₁ : ℝ := -1
    let a₂ : ℝ := 1 + Real.log r
    let s : ℝ := strainedFastTime a₁ a₂ T t
    let z : ℝ := slowTime T t
    let dsdT : ℝ := (1 + a₁ / T + a₂ / T ^ 2) / T
    let dzdT : ℝ := 1 / T ^ 3
    HasDerivAt (multiscaleApprox r T Y)
      (multiscaleFactor r s z *
        ((dsdT * Real.log r - dzdT * ((Real.log r) ^ 2 / 2)) * Y s z +
          dsdT * Ys s z + dzdT * Yz s z)) t := by
  intro a₁ a₂ s z dsdT dzdT
  have hfac : HasDerivAt (fun u : ℝ ↦
      multiscaleFactor r (strainedFastTime a₁ a₂ T u) (slowTime T u))
      (multiscaleFactor r s z * (dsdT * Real.log r - dzdT * ((Real.log r) ^ 2 / 2))) t := by
    have heq : (fun u : ℝ ↦
        multiscaleFactor r (strainedFastTime a₁ a₂ T u) (slowTime T u)) =
        fun u : ℝ ↦ Real.exp (Real.log r * strainedFastTime a₁ a₂ T u -
          (Real.log r) ^ 2 * slowTime T u / 2) := by
      ext u
      rw [multiscaleFactor_def, Real.rpow_def_of_pos hr, ← Real.exp_add]
      congr 1
      ring
    rw [heq]
    have harg : HasDerivAt (fun u : ℝ ↦ Real.log r * strainedFastTime a₁ a₂ T u -
        (Real.log r) ^ 2 * slowTime T u / 2)
        (dsdT * Real.log r - dzdT * ((Real.log r) ^ 2 / 2)) t := by
      have h1 := (hasDerivAt_strainedFastTime a₁ a₂ T t).const_mul (Real.log r)
      have h2 := ((hasDerivAt_slowTime T t).const_mul ((Real.log r) ^ 2)).div_const 2
      exact (h1.sub h2).congr_deriv (by dsimp only [dsdT, dzdT]; ring)
    have hexp := harg.exp
    refine hexp.congr_deriv ?_
    rw [← show multiscaleFactor r s z =
        Real.exp (Real.log r * s - (Real.log r) ^ 2 * z / 2) from by
          rw [multiscaleFactor_def, Real.rpow_def_of_pos hr, ← Real.exp_add]; congr 1; ring]
  have hYcomp := hasDerivAt_twoTimeComp hY a₁ a₂ T t
  have hprod := hfac.mul hYcomp
  refine hprod.congr_deriv ?_
  dsimp only [s, z, dsdT, dzdT]
  ring

end Papers.arxiv_2308_12172
