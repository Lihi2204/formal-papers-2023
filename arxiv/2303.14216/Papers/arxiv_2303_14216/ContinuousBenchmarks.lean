/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu, "Two
   Finite Element Approaches for the Porous Medium Equation That Are Positivity Preserving and
   Energy Stable", arXiv:2303.14216v1, https://arxiv.org/abs/2303.14216v1, DOI:
   https://doi.org/10.1007/s10915-024-02642-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.IntrinsicScaling.Regularity
public import PaperLib.Analysis.PorousMedium.Pressure

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Porous Medium Equation Analytical Benchmarks and Initial Data

Exact analytical Barenblatt benchmark solutions and initial data profiles (waiting-time, merging
Gaussians, and complex-support horseshoe data) from Arjun Vijaywargiya and Guosheng Fu, *Two Finite
Element Approaches for the Porous Medium Equation that are Positivity Preserving and Energy Stable*
(`arXiv:2303.14216v1`, `main.tex`).

## Main declarations

All declarations reside in `Papers.arxiv_2303_14216`:

* **Barenblatt benchmarks**: `barenblattExponent`, `barenblattExponent_one`,
  `barenblattExponent_eq_porousMediumAlpha`, `barenblattRadiusNd`,
  `barenblattRadiusNd_eq_barenblattRadius`, `barenblattNd`, `barenblattNd_eq_barenblattProfile`,
  `barenblatt1D`, `barenblattRadius1D`, `barenblattRadius1D_one`, `barenblatt1D_eq_barenblattNd`,
  `barenblattRadius1D_eq_barenblattRadiusNd`, `barenblatt1D_two_three_zero_eta_ne_zero`,
  `barenblattNd_nonneg`, `barenblattNd_pos_iff`, `tsupport_barenblattNd`,
  `integrable_barenblattNd`, `barenblattNd_pde`, `barenblattNd_mass_conservation`,
  `barenblatt1D_pde`.
* **Waiting-time, merging Gaussians & complex-support initial data**: `waitingTimeInitial`,
  `waitingTimeExact`, `waitingTimeExact_three_zero`, `waitingTimeExact_pos`,
  `waitingTimeInitial_even`, `waitingTimeInitial_nonneg`, `waitingTimeInitial_pos_iff`,
  `tsupport_waitingTimeInitial`, `continuous_waitingTimeInitial`,
  `pmePressure_waitingTimeInitial`, `pmePressure_waitingTimeInitial_le_quadratic`,
  `mergingGaussiansInitial`, `mergingGaussiansInitial_pos`, `mergingGaussiansInitial_le_two`,
  `mergingGaussiansInitial_neg`, `contDiff_mergingGaussiansInitial`,
  `mergingGaussiansInitial_origin_lt_peak`, `complexSupportInitial`,
  `complexSupportInitial_nonneg`, `complexSupportInitial_symm`,
  `complexSupportInitial_eq_zero_of_one_lt_norm`, `tsupport_complexSupportInitial_subset`,
  `continuous_complexSupportInitial`.

## Source correspondence

Corresponds to `main.tex`, Section 4 ((42), (44), (46), (47), (48)).

## Formalization notes

* **1D Barenblatt support radius formula** (`main.tex`, line 739): omits `s₀` inside `\eta_m(t)`;
  exact radius is `barenblattRadius1D m s₀ t = √(2 m s₀ / (k(m - 1))) (t + 1)^k`, while at
  `s₀ = 3, m = 2, t = 0` the profile at `\eta_2(0)` evaluates to `2 ≠ 0`
  (`barenblatt1D_two_three_zero_eta_ne_zero`).
* **Higher-dimensional Barenblatt exponent `k`** (`main.tex`, (46), line 889):
  `k = d / (d(m - 1) + 2)` (`barenblattExponent d m`), reducing to `(m + 1)⁻¹` at `d = 1`.
* **Complex support domain dimension** (`main.tex`, line 1001): `[-2, 2]` means `[-2, 2]^2`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module PorousMedium Real Set TauCeti
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2303_14216

/-! ### 1. Analytical Barenblatt Benchmark Solutions -/

section BarenblattBenchmarks

/-- `d`-dimensional Barenblatt exponent `k = d / (d(m - 1) + 2)`. -/
def barenblattExponent (d : ℕ) (m : ℝ) : ℝ := (d : ℝ) / ((d : ℝ) * (m - 1) + 2)

/-- Definitional unfolding of `barenblattExponent`. -/
theorem barenblattExponent_def (d : ℕ) (m : ℝ) :
    barenblattExponent d m = (d : ℝ) / ((d : ℝ) * (m - 1) + 2) := by rfl

/-- At `d = 1`, `barenblattExponent 1 m = (m + 1)⁻¹`. -/
@[simp]
theorem barenblattExponent_one (m : ℝ) : barenblattExponent 1 m = (m + 1)⁻¹ := by
  rw [barenblattExponent_def]; ring_nf

/-- For `m > 1`, `barenblattExponent d m = TauCeti.PDE.porousMediumAlpha d m`. -/
theorem barenblattExponent_eq_porousMediumAlpha {d : ℕ} {m : ℝ} (hm : 1 < m) :
    barenblattExponent d m = TauCeti.PDE.porousMediumAlpha d m := by
  have hm_sub : 0 < m - 1 := sub_pos.mpr hm
  have hm_prod : 0 ≤ (d : ℝ) * (m - 1) := mul_nonneg (Nat.cast_nonneg d) hm_sub.le
  have hden_pos : 0 < (d : ℝ) * (m - 1) + 2 := by linarith
  have hden : (d : ℝ) * (m - 1) + 2 ≠ 0 := hden_pos.ne'
  rw [barenblattExponent_def]
  rw [TauCeti.PDE.porousMediumAlpha_of_ne_zero hden]

/-- Free-boundary interface radius of the `d`-dimensional Barenblatt solution:
`R(t) = √(2 d m s₀ / (k (m - 1))) (t + 1)^(k / d)`. -/
def barenblattRadiusNd (d : ℕ) (m s₀ t : ℝ) : ℝ :=
  let k := barenblattExponent d m
  Real.sqrt (2 * (d : ℝ) * m * s₀ / (k * (m - 1))) * (t + 1) ^ (k / (d : ℝ))

/-- Definitional unfolding of `barenblattRadiusNd`. -/
theorem barenblattRadiusNd_def (d : ℕ) (m s₀ t : ℝ) :
    barenblattRadiusNd d m s₀ t =
      let k := barenblattExponent d m
      Real.sqrt (2 * (d : ℝ) * m * s₀ / (k * (m - 1))) * (t + 1) ^ (k / (d : ℝ)) := by rfl

/-- Bridge between `barenblattRadiusNd` and `TauCeti.PDE.barenblattRadius d m s₀ (t + 1)`. -/
theorem barenblattRadiusNd_eq_barenblattRadius {d : ℕ} (hd : 0 < d) {m s₀ t : ℝ}
    (hm : 1 < m) (hs₀ : 0 < s₀) (ht : -1 < t) :
    barenblattRadiusNd d m s₀ t = TauCeti.PDE.barenblattRadius d m s₀ (t + 1) := by
  have ht1 : 0 < t + 1 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hden : (d : ℝ) * (m - 1) + 2 ≠ 0 := by
    have := mul_nonneg (Nat.cast_nonneg d) (sub_pos.mpr hm).le; linarith
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  rw [barenblattRadiusNd_def, TauCeti.PDE.barenblattRadius_of_pos d hm hs₀ ht1,
    TauCeti.PDE.porousMediumKappa_of_ne_zero hm0 hden,
    TauCeti.PDE.porousMediumBeta_of_ne_zero hden, barenblattExponent_def]
  field_simp

/-- Higher-dimensional Barenblatt solution on `EuclideanSpace ℝ (Fin d)`. -/
def barenblattNd (d : ℕ) (m s₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let k := barenblattExponent d m
  (t + 1) ^ (-k) *
    max (s₀ - k * (m - 1) / (2 * (d : ℝ) * m) * ‖x‖ ^ 2 / (t + 1) ^ (2 * k / (d : ℝ))) 0 ^
      (1 / (m - 1))

/-- Definitional unfolding of `barenblattNd`. -/
theorem barenblattNd_def (d : ℕ) (m s₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    barenblattNd d m s₀ t x =
      let k := barenblattExponent d m
      (t + 1) ^ (-k) *
        max (s₀ - k * (m - 1) / (2 * (d : ℝ) * m) * ‖x‖ ^ 2 / (t + 1) ^ (2 * k / (d : ℝ))) 0 ^
          (1 / (m - 1)) := by rfl

/-- Bridge between `barenblattNd` and `TauCeti.PDE.barenblattProfile m s₀ (t + 1)`. -/
theorem barenblattNd_eq_barenblattProfile {d : ℕ} (hd : 0 < d) {m s₀ t : ℝ} (hm : 1 < m)
    (ht : -1 < t) (x : EuclideanSpace ℝ (Fin d)) :
    barenblattNd d m s₀ t x = TauCeti.PDE.barenblattProfile m s₀ (t + 1) x := by
  have ht1 : 0 < t + 1 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hden : (d : ℝ) * (m - 1) + 2 ≠ 0 := by
    linarith [mul_nonneg (Nat.cast_nonneg d) (sub_pos.mpr hm).le]
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
  rw [barenblattNd_def, TauCeti.PDE.barenblattProfile_of_pos m s₀ ht1 x,
    finrank_euclideanSpace_fin, barenblattExponent_eq_porousMediumAlpha hm,
    TauCeti.PDE.porousMediumAlpha_of_ne_zero hden,
    TauCeti.PDE.porousMediumKappa_of_ne_zero hm0 hden,
    TauCeti.PDE.porousMediumBeta_of_ne_zero hden]
  have hexp : 2 * ((d : ℝ) / ((d : ℝ) * (m - 1) + 2)) / (d : ℝ) =
      2 * (1 / ((d : ℝ) * (m - 1) + 2)) := by field_simp
  have hcoeff : (d : ℝ) / ((d : ℝ) * (m - 1) + 2) * (m - 1) / (2 * (d : ℝ) * m) =
      (m - 1) / (2 * m * ((d : ℝ) * (m - 1) + 2)) := by field_simp
  dsimp only; rw [hexp, hcoeff]; congr 2; congr 1; rw [div_eq_mul_inv, ← Real.rpow_neg ht1.le]

/-- One-dimensional Barenblatt solution with `k = (m + 1)⁻¹`. -/
def barenblatt1D (m s₀ t x : ℝ) : ℝ :=
  let k := (m + 1)⁻¹
  (t + 1) ^ (-k) * max (s₀ - k * (m - 1) / (2 * m) * x ^ 2 / (t + 1) ^ (2 * k)) 0 ^ (1 / (m - 1))

/-- Definitional unfolding of `barenblatt1D`. -/
theorem barenblatt1D_def (m s₀ t x : ℝ) :
    barenblatt1D m s₀ t x =
      let k := (m + 1)⁻¹
      (t + 1) ^ (-k) *
        max (s₀ - k * (m - 1) / (2 * m) * x ^ 2 / (t + 1) ^ (2 * k)) 0 ^ (1 / (m - 1)) := by rfl

/-- Exact 1D free-boundary radius `√(2 m s₀ / (k (m - 1))) (t + 1)^k`. -/
def barenblattRadius1D (m s₀ t : ℝ) : ℝ :=
  Real.sqrt (2 * m * s₀ / ((m + 1)⁻¹ * (m - 1))) * (t + 1) ^ (m + 1)⁻¹

/-- Definitional unfolding of `barenblattRadius1D`. -/
theorem barenblattRadius1D_def (m s₀ t : ℝ) :
    barenblattRadius1D m s₀ t =
      Real.sqrt (2 * m * s₀ / ((m + 1)⁻¹ * (m - 1))) * (t + 1) ^ (m + 1)⁻¹ := by rfl

/-- At `s₀ = 1`, `barenblattRadius1D m 1 t` equals the unscaled support radius
`√(2 m / ((m + 1)⁻¹ (m - 1))) (t + 1)^((m + 1)⁻¹)`. -/
theorem barenblattRadius1D_one (m t : ℝ) :
    barenblattRadius1D m 1 t = Real.sqrt (2 * m / ((m + 1)⁻¹ * (m - 1))) * (t + 1) ^ (m + 1)⁻¹ := by
  simp [barenblattRadius1D_def]

/-- `barenblatt1D` coincides with `barenblattNd 1` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem barenblatt1D_eq_barenblattNd (m s₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    barenblatt1D m s₀ t (x 0) = barenblattNd 1 m s₀ t x := by
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
  rw [barenblatt1D_def, barenblattNd_def, barenblattExponent_one, hnorm]; simp

/-- `barenblattRadius1D` coincides with `barenblattRadiusNd 1`. -/
theorem barenblattRadius1D_eq_barenblattRadiusNd (m s₀ t : ℝ) :
    barenblattRadius1D m s₀ t = barenblattRadiusNd 1 m s₀ t := by
  rw [barenblattRadius1D_def, barenblattRadiusNd_def, barenblattExponent_one]; simp

/-- Nonzero evaluation witness at `s₀ = 3, m = 2, t = 0`: the unscaled radius `√12` evaluates
to `2 ≠ 0` in `barenblatt1D`. -/
theorem barenblatt1D_two_three_zero_eta_ne_zero :
    let k : ℝ := (2 + 1 : ℝ)⁻¹
    let eta : ℝ := Real.sqrt (2 * 2 / (k * (2 - 1))) * (0 + 1 : ℝ) ^ k
    barenblatt1D 2 3 0 eta = 2 ∧ barenblatt1D 2 3 0 eta ≠ 0 := by
  have hsq : (Real.sqrt (2 * 2 / ((2 + 1 : ℝ)⁻¹ * (2 - 1)))) ^ 2 = 12 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hval : barenblatt1D 2 3 0 (Real.sqrt (2 * 2 / ((2 + 1 : ℝ)⁻¹ * (2 - 1))) *
      (0 + 1 : ℝ) ^ (2 + 1 : ℝ)⁻¹) = 2 := by
    rw [barenblatt1D_def]; simp only [zero_add, Real.one_rpow, div_one, mul_one, hsq]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Nonnegativity of `barenblattNd`. -/
theorem barenblattNd_nonneg (d : ℕ) (m s₀ : ℝ) {t : ℝ} (ht : -1 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ barenblattNd d m s₀ t x := by
  rw [barenblattNd_def]
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (le_max_right _ _) _)

/-- Positivity ball characterization `0 < barenblattNd d m s₀ t x ↔ ‖x‖ < barenblattRadiusNd`. -/
theorem barenblattNd_pos_iff {d : ℕ} (hd : 0 < d) {m s₀ t : ℝ} (hm : 1 < m) (hs₀ : 0 < s₀)
    (ht : -1 < t) (x : EuclideanSpace ℝ (Fin d)) :
    0 < barenblattNd d m s₀ t x ↔ ‖x‖ < barenblattRadiusNd d m s₀ t := by
  have ht1 : 0 < t + 1 := by linarith
  have hprof : barenblattNd d m s₀ t x = TauCeti.PDE.barenblattProfile m s₀ (t + 1) x :=
    barenblattNd_eq_barenblattProfile hd hm ht x
  have hrad : barenblattRadiusNd d m s₀ t = TauCeti.PDE.barenblattRadius d m s₀ (t + 1) :=
    barenblattRadiusNd_eq_barenblattRadius hd hm hs₀ ht
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [hprof, hrad]
  simpa [hfin] using TauCeti.PDE.barenblattProfile_pos_iff hm hs₀ ht1 (x := x)

/-- Topological support of `barenblattNd` is `closedBall 0 (barenblattRadiusNd d m s₀ t)`. -/
theorem tsupport_barenblattNd {d : ℕ} (hd : 0 < d) {m s₀ t : ℝ} (hm : 1 < m) (hs₀ : 0 < s₀)
    (ht : -1 < t) :
    tsupport (barenblattNd d m s₀ t) = closedBall 0 (barenblattRadiusNd d m s₀ t) := by
  have ht1 : 0 < t + 1 := by linarith
  have hprof : barenblattNd d m s₀ t = TauCeti.PDE.barenblattProfile m s₀ (t + 1) :=
    funext (barenblattNd_eq_barenblattProfile hd hm ht)
  have hrad : barenblattRadiusNd d m s₀ t = TauCeti.PDE.barenblattRadius d m s₀ (t + 1) :=
    barenblattRadiusNd_eq_barenblattRadius hd hm hs₀ ht
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [hprof, hrad]
  simpa [hfin] using TauCeti.PDE.tsupport_barenblattProfile (E := EuclideanSpace ℝ (Fin d))
    hm hs₀ ht1

/-- Continuity, compact support, and `L¹` integrability of `barenblattNd`. -/
theorem integrable_barenblattNd {d : ℕ} (hd : 0 < d) {m s₀ t : ℝ} (hm : 1 < m) (ht : -1 < t) :
    Continuous (barenblattNd d m s₀ t) ∧ HasCompactSupport (barenblattNd d m s₀ t) ∧
      Integrable (barenblattNd d m s₀ t) := by
  have hprof : barenblattNd d m s₀ t = TauCeti.PDE.barenblattProfile m s₀ (t + 1) :=
    funext (barenblattNd_eq_barenblattProfile hd hm ht)
  have hcont : Continuous (TauCeti.PDE.barenblattProfile m s₀ (t + 1) :
      EuclideanSpace ℝ (Fin d) → ℝ) :=
    TauCeti.PDE.continuous_barenblattProfile hm s₀ (t + 1)
  have hsupp : HasCompactSupport (TauCeti.PDE.barenblattProfile m s₀ (t + 1) :
      EuclideanSpace ℝ (Fin d) → ℝ) :=
    TauCeti.PDE.hasCompactSupport_barenblattProfile hm s₀ (t + 1)
  have hint : Integrable (TauCeti.PDE.barenblattProfile m s₀ (t + 1) :
      EuclideanSpace ℝ (Fin d) → ℝ) :=
    TauCeti.PDE.integrable_barenblattProfile hm s₀ (t + 1)
  rw [hprof]
  exact ⟨hcont, hsupp, hint⟩

/-- Exact PDE inside the positivity ball: `∂_t ρ_B(x, t) = Δ(ρ_B(·, t)^m)(x)`. -/
theorem barenblattNd_pde {d : ℕ} (hd : 0 < d) {m s₀ t : ℝ} (hm : 1 < m) (hs₀ : 0 < s₀)
    (ht : -1 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < barenblattRadiusNd d m s₀ t) :
    deriv (fun s ↦ barenblattNd d m s₀ s x) t = Δ (fun y ↦ barenblattNd d m s₀ t y ^ m) x := by
  have heq_t : (fun s ↦ barenblattNd d m s₀ s x) =ᶠ[𝓝 t]
      fun s ↦ TauCeti.PDE.barenblattProfile m s₀ (s + 1) x :=
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ barenblattNd_eq_barenblattProfile hd hm hs x
  have heq_x : (fun y ↦ barenblattNd d m s₀ t y ^ m) =
      fun y ↦ TauCeti.PDE.barenblattProfile m s₀ (t + 1) y ^ m := by
    ext y; rw [barenblattNd_eq_barenblattProfile hd hm ht y]
  rw [heq_t.deriv_eq, heq_x,
    show (fun s ↦ TauCeti.PDE.barenblattProfile m s₀ (s + 1) x) =
      fun s ↦ (fun τ ↦ TauCeti.PDE.barenblattProfile m s₀ τ x) (s + 1) from rfl,
    deriv_comp_add_const (fun τ ↦ TauCeti.PDE.barenblattProfile m s₀ τ x) 1]
  have hx' : ‖x‖ < TauCeti.PDE.barenblattRadius
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) m s₀ (t + 1) := by
    simpa [finrank_euclideanSpace_fin, barenblattRadiusNd_eq_barenblattRadius hd hm hs₀ ht] using hx
  exact TauCeti.PDE.deriv_barenblattProfile_eq_laplacian_rpow hm hs₀ (by linarith) hx'

/-- Exact mass conservation of `barenblattNd` on `ℝ^d` and on any domain `Ω` containing the
support balls at `0` and `t`. -/
theorem barenblattNd_mass_conservation {d : ℕ} (hd : 0 < d) {m s₀ t : ℝ} (hm : 1 < m)
    (hs₀ : 0 < s₀) (ht : 0 ≤ t) :
    (∫ x, barenblattNd d m s₀ t x = ∫ x, barenblattNd d m s₀ 0 x) ∧
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))},
      closedBall 0 (barenblattRadiusNd d m s₀ t) ⊆ Ω →
      closedBall 0 (barenblattRadiusNd d m s₀ 0) ⊆ Ω →
      ∫ x in Ω, barenblattNd d m s₀ t x = ∫ x in Ω, barenblattNd d m s₀ 0 x := by
  have ht' : -1 < t := by linarith
  have h0' : (-1 : ℝ) < 0 := by norm_num
  have hglob : ∫ x, barenblattNd d m s₀ t x = ∫ x, barenblattNd d m s₀ 0 x := by
    rw [show barenblattNd d m s₀ t = TauCeti.PDE.barenblattProfile m s₀ (t + 1) from
        funext (barenblattNd_eq_barenblattProfile hd hm ht'),
      show barenblattNd d m s₀ 0 = TauCeti.PDE.barenblattProfile m s₀ (0 + 1) from
        funext (barenblattNd_eq_barenblattProfile hd hm h0'), zero_add]
    exact TauCeti.PDE.integral_barenblattProfile_eq_one_time m s₀ (by linarith)
  refine ⟨hglob, fun {Ω} hΩt hΩ0 ↦ ?_⟩
  have hzero : ∀ (τ : ℝ) (hτ : -1 < τ) (hΩ : closedBall 0 (barenblattRadiusNd d m s₀ τ) ⊆ Ω) x,
      x ∉ Ω → barenblattNd d m s₀ τ x = 0 := fun τ hτ hΩ x hx ↦ by
    have hnot : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (barenblattRadiusNd d m s₀ τ) :=
      fun hm ↦ hx (hΩ hm)
    rw [mem_closedBall_zero_iff, not_le] at hnot
    exact le_antisymm (not_lt.mp (by rw [barenblattNd_pos_iff hd hm hs₀ hτ]; linarith))
      (barenblattNd_nonneg d m s₀ hτ.le x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hzero t ht' hΩt),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hzero 0 h0' hΩ0), hglob]

/-- Exact 1D PDE `∂_t ρ_B(x, t) = ∂_x^2 (ρ_B(·, t)^m)(x)` inside `|x| < barenblattRadius1D`. -/
theorem barenblatt1D_pde {m s₀ t x : ℝ} (hm : 1 < m) (hs₀ : 0 < s₀) (ht : -1 < t)
    (hx : |x| < barenblattRadius1D m s₀ t) :
    deriv (fun s ↦ barenblatt1D m s₀ s x) t =
      deriv (deriv (fun y ↦ barenblatt1D m s₀ t y ^ m)) x := by
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ y)
      map_add' := fun a b ↦ by ext; simp
      map_smul' := fun r a ↦ by ext; simp
      cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id) }
  have hx' : ‖e x‖ < barenblattRadiusNd 1 m s₀ t := by
    have he_norm : ‖e x‖ = |x| := by rw [EuclideanSpace.norm_eq]; simp [e, Real.sqrt_sq_eq_abs]
    rwa [he_norm, ← barenblattRadius1D_eq_barenblattRadiusNd]
  let g : ℝ → ℝ := fun y ↦ barenblatt1D m s₀ t y ^ m
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h1D_x : (fun y ↦ barenblattNd 1 m s₀ t y ^ m) = g ∘ p₀ := by
    ext y; simp [g, p₀, barenblatt1D_eq_barenblattNd m s₀ t y]
  have hcd_g : ContDiffAt ℝ 2 g x := by
    have hx'' : ‖e x‖ < TauCeti.PDE.barenblattRadius
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) m s₀ (t + 1) := by
      rwa [finrank_euclideanSpace_fin, ← barenblattRadiusNd_eq_barenblattRadius one_pos hm hs₀ ht]
    have hcd_e : ContDiffAt ℝ 2 (fun y ↦ TauCeti.PDE.barenblattProfile m s₀ (t + 1) y ^ m)
        (e x) :=
      (TauCeti.PDE.contDiffAt_barenblattProfile_rpow hm hs₀ (by linarith) hx'').of_le (by norm_num)
    exact (hcd_e.comp x (e.contDiff.contDiffAt : ContDiffAt ℝ 2 e x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        dsimp only [g, Function.comp_apply]; change barenblatt1D m s₀ t ((e y) 0) ^ m = _
        rw [barenblatt1D_eq_barenblattNd m s₀ t (e y),
          barenblattNd_eq_barenblattProfile one_pos hm ht (e y)])
  have hgrad_all : ∀ y, ∇ (⇑p₀) y = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := fun y ↦ by
    refine (toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective ?_
    rw [toDual_gradient, p₀.hasFDerivAt.fderiv]; ext v; simp [p₀, EuclideanSpace.inner_single_left]
  have hlap_p0 : Δ (⇑p₀) (e x) = 0 := by
    rw [TauCeti.laplacian_eq_traceL,
      show fderiv ℝ (⇑p₀) = fun _ ↦ p₀ from funext fun y ↦ p₀.hasFDerivAt.fderiv,
      (hasFDerivAt_const p₀ (e x)).fderiv, map_zero]
  rw [show (fun s ↦ barenblatt1D m s₀ s x) = fun s ↦ barenblattNd 1 m s₀ s (e x) from
      funext fun s ↦ barenblatt1D_eq_barenblattNd m s₀ s (e x),
    barenblattNd_pde one_pos hm hs₀ ht hx', h1D_x,
    hcd_g.laplacian_comp (p₀.contDiff.contDiffAt : ContDiffAt ℝ 2 (⇑p₀) (e x)),
    hgrad_all (e x), hlap_p0]
  have hnorm1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp
  change deriv (deriv g) (p₀ (e x)) * ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 +
    deriv g (p₀ (e x)) * 0 = deriv (deriv g) x
  rw [hnorm1]; change deriv (deriv g) x * 1 + deriv g x * 0 = deriv (deriv g) x; ring

end BarenblattBenchmarks

/-! ### 2. Waiting-Time, Merging Gaussians, and Complex-Support Initial Data -/

section InitialDataBenchmarks

/-- Waiting-time initial data on `[-π/2, π/2]`, `0` elsewhere. -/
def waitingTimeInitial (m θ x : ℝ) : ℝ :=
  if x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) then
    ((m - 1) / m * ((1 - θ) * Real.cos x ^ 2 + θ * Real.cos x ^ 4)) ^ (1 / (m - 1))
  else 0

/-- Definitional unfolding of `waitingTimeInitial`. -/
theorem waitingTimeInitial_def (m θ x : ℝ) :
    waitingTimeInitial m θ x = if x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) then
      ((m - 1) / m * ((1 - θ) * Real.cos x ^ 2 + θ * Real.cos x ^ 4)) ^ (1 / (m - 1))
    else 0 := by rfl

/-- Exact theoretical waiting time `t^* = 1 / (2(m + 1)(1 - θ))` for `0 ≤ θ ≤ 1 / 4`. -/
def waitingTimeExact (m θ : ℝ) : ℝ := 1 / (2 * (m + 1) * (1 - θ))

/-- Definitional unfolding of `waitingTimeExact`. -/
theorem waitingTimeExact_def (m θ : ℝ) :
    waitingTimeExact m θ = 1 / (2 * (m + 1) * (1 - θ)) := by rfl

/-- Theoretical waiting time for the benchmark parameters `m = 3, θ = 0` (`t^* = 0.125`). -/
@[simp]
theorem waitingTimeExact_three_zero : waitingTimeExact 3 0 = 1 / 8 := by
  rw [waitingTimeExact_def]; norm_num

/-- Positivity of `waitingTimeExact m θ` for `m > 1` and `θ < 1`. -/
theorem waitingTimeExact_pos {m θ : ℝ} (hm : 1 < m) (hθ : θ < 1) : 0 < waitingTimeExact m θ := by
  rw [waitingTimeExact_def]
  exact div_pos zero_lt_one (mul_pos (mul_pos two_pos (by linarith)) (sub_pos.mpr hθ))

/-- Evenness of `waitingTimeInitial`. -/
theorem waitingTimeInitial_even (m θ x : ℝ) :
    waitingTimeInitial m θ (-x) = waitingTimeInitial m θ x := by
  have hmem : (-x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) ↔
      x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    simp only [mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  simp only [waitingTimeInitial_def, hmem, Real.cos_neg]

/-- Nonnegativity of `waitingTimeInitial` for `m > 1` and `θ ∈ [0, 1]`. -/
theorem waitingTimeInitial_nonneg {m θ : ℝ} (hm : 1 < m) (hθ : θ ∈ Icc 0 1) (x : ℝ) :
    0 ≤ waitingTimeInitial m θ x := by
  rw [waitingTimeInitial_def]; split_ifs with hx
  · exact Real.rpow_nonneg (mul_nonneg (div_nonneg (sub_pos.mpr hm).le (zero_lt_one.trans hm).le)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (sq_nonneg _))
        (mul_nonneg hθ.1 (pow_nonneg (Real.cos_nonneg_of_mem_Icc hx) 4)))) _
  · exact le_rfl

/-- Strict positivity characterization `0 < waitingTimeInitial m θ x ↔ x ∈ (-π/2, π/2)`. -/
theorem waitingTimeInitial_pos_iff {m θ : ℝ} (hm : 1 < m) (hθ : θ ∈ Icc 0 1) (x : ℝ) :
    0 < waitingTimeInitial m θ x ↔ x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [waitingTimeInitial_def]
  have hm_frac : 0 < (m - 1) / m := div_pos (sub_pos.mpr hm) (zero_lt_one.trans hm)
  have hexp_ne : (m - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr hm).ne'
  constructor
  · intro hpos; split_ifs at hpos with hx
    · refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩ <;>
        (rintro rfl; simp only [Real.cos_neg, Real.cos_pi_div_two, zero_pow two_ne_zero,
          zero_pow (by norm_num : 4 ≠ 0), mul_zero, add_zero, one_div,
          Real.zero_rpow hexp_ne] at hpos; exact lt_irrefl 0 hpos)
    · exact absurd hpos (lt_irrefl 0)
  · intro hx; split_ifs with hmem
    · have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
      have h1 : 0 < (1 - θ) + θ * Real.cos x ^ 2 := by
        rcases eq_or_lt_of_le hθ.2 with rfl | hlt
        · simpa using sq_pos_of_pos hcos
        · exact add_pos_of_pos_of_nonneg (sub_pos.mpr hlt) (mul_nonneg hθ.1 (sq_nonneg _))
      have hcomb : 0 < (1 - θ) * Real.cos x ^ 2 + θ * Real.cos x ^ 4 := by
        rw [show (1 - θ) * Real.cos x ^ 2 + θ * Real.cos x ^ 4 =
          Real.cos x ^ 2 * ((1 - θ) + θ * Real.cos x ^ 2) by ring]
        exact mul_pos (sq_pos_of_pos hcos) h1
      exact Real.rpow_pos_of_pos (mul_pos hm_frac hcomb) _
    · exact absurd (Ioo_subset_Icc_self hx) hmem

/-- Topological support of `waitingTimeInitial` is `[-π/2, π/2]`. -/
theorem tsupport_waitingTimeInitial {m θ : ℝ} (hm : 1 < m) (hθ : θ ∈ Icc 0 1) :
    tsupport (waitingTimeInitial m θ) = Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have hsupp : Function.support (waitingTimeInitial m θ) = Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    ext x; rw [Function.mem_support, ← waitingTimeInitial_pos_iff hm hθ x]
    exact ⟨fun h ↦ lt_of_le_of_ne (waitingTimeInitial_nonneg hm hθ x) h.symm, ne_of_gt⟩
  rw [tsupport, hsupp, closure_Ioo (by linarith [Real.pi_pos])]

/-- Global continuity of `waitingTimeInitial` on `ℝ` for `m > 1`. -/
theorem continuous_waitingTimeInitial {m θ : ℝ} (hm : 1 < m) :
    Continuous (waitingTimeInitial m θ) := by
  have hg : Continuous fun x : ℝ ↦
      ((m - 1) / m * ((1 - θ) * Real.cos x ^ 2 + θ * Real.cos x ^ 4)) ^ (1 / (m - 1)) :=
    (continuous_const.mul ((continuous_const.mul (Real.continuous_cos.pow 2)).add
      (continuous_const.mul (Real.continuous_cos.pow 4)))).rpow_const fun _ ↦
      Or.inr (div_nonneg zero_le_one (sub_pos.mpr hm).le)
  have h1 : ContinuousOn (waitingTimeInitial m θ) (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    hg.continuousOn.congr fun x hx ↦ by simp [waitingTimeInitial_def, hx]
  have hexp_ne : (m - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr hm).ne'
  have hzero : ∀ b : ℝ, ∀ s : Set ℝ, (∀ x ∈ s, x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) → x = b) →
      (b = -(Real.pi / 2) ∨ b = Real.pi / 2) → ContinuousOn (waitingTimeInitial m θ) s :=
    fun b s hs hb ↦ (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
      rw [waitingTimeInitial_def]; split_ifs with hmem
      · obtain rfl := hs x hx hmem; rcases hb with rfl | rfl <;>
          simp only [Real.cos_neg, Real.cos_pi_div_two, zero_pow two_ne_zero,
            zero_pow (by norm_num : 4 ≠ 0), mul_zero, add_zero, one_div, Real.zero_rpow hexp_ne]
      · rfl
  have huniv : Icc (-(Real.pi / 2)) (Real.pi / 2) ∪
      (Iic (-(Real.pi / 2)) ∪ Ici (Real.pi / 2)) = univ := by
    ext x; simp only [mem_union, mem_Icc, mem_Iic, mem_Ici, mem_univ, iff_true]
    rcases le_total x (-(Real.pi / 2)) with h1 | h1 <;>
      rcases le_total x (Real.pi / 2) with h2 | h2 <;> simp [h1, h2]
  rw [← continuousOn_univ, ← huniv]
  exact h1.union_of_isClosed
    ((hzero _ _ (fun _ h1 h2 ↦ le_antisymm h1 h2.1) (Or.inl rfl)).union_of_isClosed
      (hzero _ _ (fun _ h1 h2 ↦ le_antisymm h2.2 h1) (Or.inr rfl)) isClosed_Iic isClosed_Ici)
    isClosed_Icc (isClosed_Iic.union isClosed_Ici)

/-- Darcy pressure of the waiting-time initial profile on `[-π/2, π/2]`. -/
theorem pmePressure_waitingTimeInitial {m θ : ℝ} (hm : 1 < m) (hθ : θ ∈ Icc 0 1) {x : ℝ}
    (hx : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    pmePressure m (waitingTimeInitial m θ x) = (1 - θ) * Real.cos x ^ 2 + θ * Real.cos x ^ 4 := by
  have hnonneg : 0 ≤ (m - 1) / m * ((1 - θ) * Real.cos x ^ 2 + θ * Real.cos x ^ 4) :=
    mul_nonneg (div_nonneg (sub_pos.mpr hm).le (zero_lt_one.trans hm).le)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (sq_nonneg _))
        (mul_nonneg hθ.1 (pow_nonneg (Real.cos_nonneg_of_mem_Icc hx) 4)))
  rw [waitingTimeInitial_def]; split_ifs
  rw [pmePressure_def, ← Real.rpow_mul hnonneg,
    one_div_mul_cancel (sub_pos.mpr hm).ne', Real.rpow_one]
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'; have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  field_simp

/-- Aronson–Caffarelli–Kamin quadratic barrier bound for `0 ≤ θ ≤ 1 / 4` on `[-π/2, π/2]`:
`pmePressure m (waitingTimeInitial m θ x) ≤ (1 - θ) (π / 2 - |x|)²`. -/
theorem pmePressure_waitingTimeInitial_le_quadratic {m θ : ℝ} (hm : 1 < m) (hθ0 : 0 ≤ θ)
    (hθ4 : θ ≤ 1 / 4) {x : ℝ} (hx : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    pmePressure m (waitingTimeInitial m θ x) ≤ (1 - θ) * (Real.pi / 2 - |x|) ^ 2 := by
  rw [pmePressure_waitingTimeInitial hm ⟨hθ0, by linarith⟩ hx]
  let y : ℝ := Real.pi / 2 - |x|
  have hy0 : 0 ≤ y := sub_nonneg.mpr (abs_le.mpr hx)
  have hy_pi : y ≤ Real.pi := by dsimp only [y]; linarith [Real.pi_pos, abs_nonneg x]
  rw [show Real.cos x = Real.sin y by
    rw [← Real.cos_abs, show |x| = Real.pi / 2 - y by ring, Real.cos_pi_div_two_sub]]
  have hsin_le : Real.sin y ^ 2 ≤ y ^ 2 :=
    pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hy0 hy_pi) (Real.sin_le hy0) 2
  have hkey : 3 * Real.sin y ^ 2 + Real.sin y ^ 4 ≤ 3 * y ^ 2 := by
    let f : ℝ → ℝ := fun s ↦ 3 * s ^ 2 - 3 * Real.sin s ^ 2 - Real.sin s ^ 4
    let f' : ℝ → ℝ := fun s ↦ 6 * s - 6 * Real.sin s * Real.cos s - 4 * Real.sin s ^ 3 * Real.cos s
    have hf' : ∀ s, HasDerivAt f (f' s) s := fun s ↦
      ((((hasDerivAt_pow 2 s).const_mul 3).congr_deriv (by ring)).sub
        ((((Real.hasDerivAt_sin s).fun_pow 2).const_mul 3).congr_deriv (by ring))).sub
        (((Real.hasDerivAt_sin s).fun_pow 4).congr_deriv (by ring))
    have hf'' : ∀ s, HasDerivAt f' (16 * Real.sin s ^ 4) s := fun s ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 6 * s) 6 s := by simpa using (hasDerivAt_id' s).const_mul 6
      have h2 : HasDerivAt (fun s : ℝ ↦ 6 * Real.sin s * Real.cos s)
          (6 * Real.cos s ^ 2 - 6 * Real.sin s ^ 2) s :=
        (((Real.hasDerivAt_sin s).const_mul 6).fun_mul (Real.hasDerivAt_cos s)).congr_deriv
          (by ring)
      have h3 : HasDerivAt (fun s : ℝ ↦ 4 * Real.sin s ^ 3 * Real.cos s)
          (12 * Real.sin s ^ 2 * Real.cos s ^ 2 - 4 * Real.sin s ^ 4) s :=
        ((((Real.hasDerivAt_sin s).fun_pow 3).const_mul 4).fun_mul
          (Real.hasDerivAt_cos s)).congr_deriv (by ring)
      refine ((h1.sub h2).sub h3).congr_deriv ?_
      rw [show Real.cos s ^ 2 = 1 - Real.sin s ^ 2 by linarith [Real.sin_sq_add_cos_sq s]]; ring
    have hf'_mono : MonotoneOn f' (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hf'' s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf'' s).differentiableAt.differentiableWithinAt)
      fun s _ ↦ by rw [(hf'' s).deriv]; positivity
    have hfy := (monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hf' s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf' s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [interior_Ici] at hs; rw [(hf' s).deriv, ← show f' 0 = 0 by simp [f']]
        exact hf'_mono (mem_Ici.mpr le_rfl) (Ioi_subset_Ici_self hs) hs.le)
      (mem_Ici.mpr le_rfl) hy0 hy0
    rw [show f 0 = 0 by simp [f]] at hfy; dsimp only [f] at hfy; linarith
  calc (1 - θ) * Real.sin y ^ 2 + θ * Real.sin y ^ 4
      = (1 - 4 * θ) * Real.sin y ^ 2 + θ * (3 * Real.sin y ^ 2 + Real.sin y ^ 4) := by ring
    _ ≤ (1 - 4 * θ) * y ^ 2 + θ * (3 * y ^ 2) := add_le_add
        (mul_le_mul_of_nonneg_left hsin_le (by linarith)) (mul_le_mul_of_nonneg_left hkey hθ0)
    _ = (1 - θ) * y ^ 2 := by ring

/-- Merging Gaussians initial data on `ℝ²`. -/
def mergingGaussiansInitial (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-20 * ((x 0 - 3 / 10) ^ 2 + (x 1 - 3 / 10) ^ 2)) +
    Real.exp (-20 * ((x 0 + 3 / 10) ^ 2 + (x 1 + 3 / 10) ^ 2))

/-- Definitional unfolding of `mergingGaussiansInitial`. -/
theorem mergingGaussiansInitial_def (x : EuclideanSpace ℝ (Fin 2)) :
    mergingGaussiansInitial x =
      Real.exp (-20 * ((x 0 - 3 / 10) ^ 2 + (x 1 - 3 / 10) ^ 2)) +
        Real.exp (-20 * ((x 0 + 3 / 10) ^ 2 + (x 1 + 3 / 10) ^ 2)) := by rfl

/-- Everywhere strict positivity of `mergingGaussiansInitial`. -/
theorem mergingGaussiansInitial_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < mergingGaussiansInitial x := add_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Uniform upper bound `mergingGaussiansInitial x ≤ 2`. -/
theorem mergingGaussiansInitial_le_two (x : EuclideanSpace ℝ (Fin 2)) :
    mergingGaussiansInitial x ≤ 2 := by
  have hle : ∀ a b : ℝ, Real.exp (-20 * (a ^ 2 + b ^ 2)) ≤ 1 := fun a b ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [mergingGaussiansInitial_def]
  linarith [hle (x 0 - 3 / 10) (x 1 - 3 / 10), hle (x 0 + 3 / 10) (x 1 + 3 / 10)]

/-- Central reflection symmetry `ρ⁰(-x) = ρ⁰(x)` of `mergingGaussiansInitial`. -/
theorem mergingGaussiansInitial_neg (x : EuclideanSpace ℝ (Fin 2)) :
    mergingGaussiansInitial (-x) = mergingGaussiansInitial x := by
  simp only [mergingGaussiansInitial_def, PiLp.neg_apply]
  rw [show (-x 0 - 3 / 10) ^ 2 + (-x 1 - 3 / 10) ^ 2 =
      (x 0 + 3 / 10) ^ 2 + (x 1 + 3 / 10) ^ 2 by ring,
    show (-x 0 + 3 / 10) ^ 2 + (-x 1 + 3 / 10) ^ 2 =
      (x 0 - 3 / 10) ^ 2 + (x 1 - 3 / 10) ^ 2 by ring, add_comm]

/-- `C^∞` smoothness of `mergingGaussiansInitial` and its log-density `log ∘ ρ⁰`. -/
theorem contDiff_mergingGaussiansInitial :
    ContDiff ℝ ⊤ mergingGaussiansInitial ∧
      ContDiff ℝ ⊤ (fun x ↦ Real.log (mergingGaussiansInitial x)) := by
  have hp0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hcd : ContDiff ℝ ⊤ mergingGaussiansInitial :=
    (contDiff_exp.comp (contDiff_const.mul
      (((hp0.sub contDiff_const).pow 2).add ((hp1.sub contDiff_const).pow 2)))).add
      (contDiff_exp.comp (contDiff_const.mul
        (((hp0.add contDiff_const).pow 2).add ((hp1.add contDiff_const).pow 2))))
  exact ⟨hcd, hcd.log fun x ↦ (mergingGaussiansInitial_pos x).ne'⟩

/-- Two-peak separation: the valley at the origin is strictly below `(0.3, 0.3)`. -/
theorem mergingGaussiansInitial_origin_lt_peak :
    mergingGaussiansInitial 0 < mergingGaussiansInitial (WithLp.toLp 2 ![3 / 10, 3 / 10]) := by
  have h0 : mergingGaussiansInitial 0 = 2 * Real.exp (-18 / 5) := by
    rw [mergingGaussiansInitial_def]; simp only [PiLp.zero_apply, zero_sub, zero_add]; ring_nf
  have hp : mergingGaussiansInitial (WithLp.toLp 2 ![3 / 10, 3 / 10]) = 1 + Real.exp (-72 / 5) := by
    rw [mergingGaussiansInitial_def]
    change Real.exp (-20 * ((3 / 10 - 3 / 10) ^ 2 + (3 / 10 - 3 / 10) ^ 2)) +
      Real.exp (-20 * ((3 / 10 + 3 / 10) ^ 2 + (3 / 10 + 3 / 10) ^ 2)) = _
    norm_num [add_comm]
  have hexp_lt : Real.exp (-18 / 5) < 1 / 2 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h1 : Real.exp (-18 / 5) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_neg] at h1
    exact h1.trans (inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith))
  rw [h0, hp]; linarith [Real.exp_pos (-72 / 5 : ℝ)]

/-- Complex support (horseshoe) initial data on `ℝ²`. -/
def complexSupportInitial (m : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 ∧ (x 0 < 0 ∨ x 1 < 0) then
    25 * ((1 / 4) ^ 2 - (‖x‖ - 3 / 4) ^ 2) ^ (3 / (2 * (m - 1)))
  else if x 0 ^ 2 + (x 1 - 3 / 4) ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 0 then
    25 * ((1 / 4) ^ 2 - x 0 ^ 2 - (x 1 - 3 / 4) ^ 2) ^ (3 / (2 * (m - 1)))
  else if (x 0 - 3 / 4) ^ 2 + x 1 ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 1 then
    25 * ((1 / 4) ^ 2 - (x 0 - 3 / 4) ^ 2 - x 1 ^ 2) ^ (3 / (2 * (m - 1)))
  else 0

/-- Definitional unfolding of `complexSupportInitial`. -/
theorem complexSupportInitial_def (m : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    complexSupportInitial m x =
      if 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 ∧ (x 0 < 0 ∨ x 1 < 0) then
        25 * ((1 / 4) ^ 2 - (‖x‖ - 3 / 4) ^ 2) ^ (3 / (2 * (m - 1)))
      else if x 0 ^ 2 + (x 1 - 3 / 4) ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 0 then
        25 * ((1 / 4) ^ 2 - x 0 ^ 2 - (x 1 - 3 / 4) ^ 2) ^ (3 / (2 * (m - 1)))
      else if (x 0 - 3 / 4) ^ 2 + x 1 ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 1 then
        25 * ((1 / 4) ^ 2 - (x 0 - 3 / 4) ^ 2 - x 1 ^ 2) ^ (3 / (2 * (m - 1)))
      else 0 := by rfl

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private lemma norm_fin_two_eq_sqrt (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [← norm_sq_fin_two, Real.sqrt_sq (norm_nonneg x)]

private lemma annulus_core_nonneg_iff (r : ℝ) :
    0 ≤ (1 / 4 : ℝ) ^ 2 - (r - 3 / 4) ^ 2 ↔ 1 / 2 ≤ r ∧ r ≤ 1 := by
  rw [show (1 / 4 : ℝ) ^ 2 - (r - 3 / 4) ^ 2 = (r - 1 / 2) * (1 - r) by ring]
  exact ⟨fun h ↦ by
    by_contra hnot; rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · linarith [mul_neg_of_neg_of_pos (by linarith : r - 1 / 2 < 0) (by linarith : 0 < 1 - r)]
    · linarith [mul_neg_of_pos_of_neg (by linarith : 0 < r - 1 / 2) (by linarith : 1 - r < 0)],
    fun ⟨h1, h2⟩ ↦ mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)⟩

private lemma sq_sub_three_fourths_le_iff (r : ℝ) :
    (r - 3 / 4) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 ↔ 1 / 2 ≤ r ∧ r ≤ 1 := by
  rw [← sub_nonneg, annulus_core_nonneg_iff]

/-- Nonnegativity of `complexSupportInitial` everywhere on `ℝ²`. -/
theorem complexSupportInitial_nonneg (m : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ complexSupportInitial m x := by
  rw [complexSupportInitial_def]; split_ifs with h1 h2 h3
  · exact mul_nonneg (by norm_num)
      (Real.rpow_nonneg ((annulus_core_nonneg_iff ‖x‖).mpr ⟨h1.1, h1.2.1⟩) _)
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [h2.1]) _)
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [h3.1]) _)
  · exact le_rfl

/-- Diagonal reflection symmetry `ρ⁰(y, x) = ρ⁰(x, y)` of `complexSupportInitial`. -/
theorem complexSupportInitial_symm (m : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    complexSupportInitial m (WithLp.toLp 2 ![x 1, x 0]) = complexSupportInitial m x := by
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 1, x 0]
  have hy0 : y 0 = x 1 := rfl; have hy1 : y 1 = x 0 := rfl
  have hnorm : ‖y‖ = ‖x‖ := by
    rw [norm_fin_two_eq_sqrt, norm_fin_two_eq_sqrt, hy0, hy1, add_comm]
  have hdisj : ¬ ((x 0 ^ 2 + (x 1 - 3 / 4) ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 0) ∧
      ((x 0 - 3 / 4) ^ 2 + x 1 ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 1)) := by
    rintro ⟨⟨hA, _⟩, ⟨hB, _⟩⟩
    have hx0 := ((sq_sub_three_fourths_le_iff (x 0)).mp (by linarith [sq_nonneg (x 1)])).1
    have hsq0 : (1 / 2 : ℝ) ^ 2 ≤ x 0 ^ 2 := pow_le_pow_left₀ (by norm_num) hx0 2
    linarith [sq_nonneg (x 1 - 3 / 4)]
  let P1 (z : EuclideanSpace ℝ (Fin 2)) : Prop := 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ (z 0 < 0 ∨ z 1 < 0)
  let P2 (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
    z 0 ^ 2 + (z 1 - 3 / 4) ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ z 0
  let P3 (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
    (z 0 - 3 / 4) ^ 2 + z 1 ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ z 1
  have hP1 : P1 y ↔ P1 x := by simp only [P1, hnorm, hy0, hy1, or_comm]
  have hP2 : P2 y ↔ P3 x := by simp only [P2, P3, hy0, hy1, add_comm]
  have hP3 : P3 y ↔ P2 x := by simp only [P2, P3, hy0, hy1, add_comm]
  rw [complexSupportInitial_def, complexSupportInitial_def]
  change (if P1 y then _ else if P2 y then _ else if P3 y then _ else 0) =
    (if P1 x then _ else if P2 x then _ else if P3 x then _ else 0)
  by_cases h1 : P1 x
  · simp only [h1, hP1.mpr h1, ↓reduceIte]; rw [show ‖!₂[x 1, x 0]‖ = ‖x‖ from hnorm]
  · simp only [h1, mt hP1.mp h1, ↓reduceIte]; by_cases h2 : P2 x
    · simp only [h2, mt hP2.mp (fun h ↦ hdisj ⟨h2, h⟩), hP3.mpr h2, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
    · simp only [h2, mt hP3.mp h2, ↓reduceIte]; by_cases h3 : P3 x
      · simp only [h3, hP2.mpr h3, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
      · simp only [h3, mt hP2.mp h3, ↓reduceIte]

/-- Vanishing of `complexSupportInitial` outside `closedBall 0 1`. -/
theorem complexSupportInitial_eq_zero_of_one_lt_norm (m : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 1 < ‖x‖) : complexSupportInitial m x = 0 := by
  have hsq : 1 < x 0 ^ 2 + x 1 ^ 2 := by rw [← norm_sq_fin_two]; exact one_lt_pow₀ hx two_ne_zero
  have hnot1 : ¬ (1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 ∧ (x 0 < 0 ∨ x 1 < 0)) := fun h ↦ by linarith [h.2.1]
  have hnot2 : ¬ (x 0 ^ 2 + (x 1 - 3 / 4) ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 0) := fun h ↦ by
    have := ((sq_sub_three_fourths_le_iff (x 1)).mp (by linarith [sq_nonneg (x 0), h.1])).2
    linarith [h.1,
      show x 0 ^ 2 + x 1 ^ 2 = x 0 ^ 2 + (x 1 - 3 / 4) ^ 2 + 3 / 2 * x 1 - 9 / 16 by ring]
  have hnot3 : ¬ ((x 0 - 3 / 4) ^ 2 + x 1 ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 1) := fun h ↦ by
    have := ((sq_sub_three_fourths_le_iff (x 0)).mp (by linarith [sq_nonneg (x 1), h.1])).2
    linarith [h.1,
      show x 0 ^ 2 + x 1 ^ 2 = (x 0 - 3 / 4) ^ 2 + x 1 ^ 2 + 3 / 2 * x 0 - 9 / 16 by ring]
  rw [complexSupportInitial_def]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot3]

/-- Compact support of `complexSupportInitial` inside `closedBall 0 1` and `(-2, 2)²`. -/
theorem tsupport_complexSupportInitial_subset (m : ℝ) :
    tsupport (complexSupportInitial m) ⊆ closedBall 0 1 ∧
      tsupport (complexSupportInitial m) ⊆ {x | -2 < x 0 ∧ x 0 < 2 ∧ -2 < x 1 ∧ x 1 < 2} ∧
      HasCompactSupport (complexSupportInitial m) := by
  have hsub : Function.support (complexSupportInitial m) ⊆ closedBall 0 1 := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]; by_contra hnot
    exact hx (complexSupportInitial_eq_zero_of_one_lt_norm m (not_le.mp hnot))
  have htsub := closure_minimal hsub isClosed_closedBall
  have hsq : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      {x | -2 < x 0 ∧ x 0 < 2 ∧ -2 < x 1 ∧ x 1 < 2} := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx
    have hnorm : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
      rw [← norm_sq_fin_two]; exact pow_le_one₀ (norm_nonneg x) hx
    have h0 := abs_le_of_sq_le_sq' (by linarith [sq_nonneg (x 1)] : x 0 ^ 2 ≤ 1 ^ 2) zero_le_one
    have h1 := abs_le_of_sq_le_sq' (by linarith [sq_nonneg (x 0)] : x 1 ^ 2 ≤ 1 ^ 2) zero_le_one
    exact ⟨by linarith [h0.1], by linarith [h0.2], by linarith [h1.1], by linarith [h1.2]⟩
  exact ⟨htsub, htsub.trans hsq, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) hsub⟩

/-- Global continuity of `complexSupportInitial` across all piecewise seams for `m > 1`. -/
theorem continuous_complexSupportInitial {m : ℝ} (hm : 1 < m) :
    Continuous (complexSupportInitial m) := by
  let p : ℝ := 3 / (2 * (m - 1))
  have hp : 0 < p := div_pos (by norm_num) (mul_pos two_pos (sub_pos.mpr hm))
  have hmax0 : ∀ r : ℝ, r ≤ 0 → (25 : ℝ) * max r 0 ^ p = 0 := fun r hr ↦ by
    rw [max_eq_right hr, Real.zero_rpow hp.ne', mul_zero]
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ 25 * max ((1 / 4 : ℝ) ^ 2 - (‖x‖ - 3 / 4) ^ 2) 0 ^ p
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ 25 * max ((1 / 4 : ℝ) ^ 2 - x 0 ^ 2 - (x 1 - 3 / 4) ^ 2) 0 ^ p
  let f₃ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ 25 * max ((1 / 4 : ℝ) ^ 2 - (x 0 - 3 / 4) ^ 2 - x 1 ^ 2) 0 ^ p
  have hp0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := (EuclideanSpace.proj 0).continuous
  have hp1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := (EuclideanSpace.proj 1).continuous
  have hf₁ : Continuous f₁ := continuous_const.mul (((continuous_const.sub
    ((continuous_norm.sub continuous_const).pow 2)).max continuous_const).rpow_const
      fun _ ↦ Or.inr hp.le)
  have hf₂ : Continuous f₂ := continuous_const.mul ((((continuous_const.sub (hp0.pow 2)).sub
    ((hp1.sub continuous_const).pow 2)).max continuous_const).rpow_const fun _ ↦ Or.inr hp.le)
  have hf₃ : Continuous f₃ := continuous_const.mul ((((continuous_const.sub
    ((hp0.sub continuous_const).pow 2)).sub (hp1.pow 2)).max continuous_const).rpow_const
      fun _ ↦ Or.inr hp.le)
  have hf_half : EqOn (complexSupportInitial m) f₁ {x | x 0 ≤ 0} := fun x (hx0 : x 0 ≤ 0) ↦ by
    rw [complexSupportInitial_def]
    have hnot3 : ¬ ((x 0 - 3 / 4) ^ 2 + x 1 ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 1) := fun h ↦ by
      linarith [((sq_sub_three_fourths_le_iff (x 0)).mp (by linarith [sq_nonneg (x 1), h.1])).1]
    rcases hx0.lt_or_eq with hx0_lt | hx0_eq
    · have hnot2 : ¬ (x 0 ^ 2 + (x 1 - 3 / 4) ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 0) :=
        fun h ↦ by linarith [h.2]
      by_cases h1 : 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 ∧ (x 0 < 0 ∨ x 1 < 0)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        exact (congrArg (fun t ↦ 25 * t ^ p)
          (max_eq_left ((annulus_core_nonneg_iff ‖x‖).mpr ⟨h1.1, h1.2.1⟩))).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot3]
        exact (hmax0 _ (not_lt.mp fun hp' ↦
          let hm' := (annulus_core_nonneg_iff ‖x‖).mp hp'.le
          h1 ⟨hm'.1, hm'.2, Or.inl hx0_lt⟩)).symm
    · have hnorm : ‖x‖ = |x 1| := by rw [norm_fin_two_eq_sqrt, hx0_eq]; simp [Real.sqrt_sq_eq_abs]
      by_cases hx1_lt : x 1 < 0
      · have hnot2 : ¬ (x 0 ^ 2 + (x 1 - 3 / 4) ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 0) := fun h ↦ by
          linarith [((sq_sub_three_fourths_le_iff (x 1)).mp (by linarith [sq_nonneg (x 0), h.1])).1]
        by_cases h1 : 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 ∧ (x 0 < 0 ∨ x 1 < 0)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
          exact (congrArg (fun t ↦ 25 * t ^ p)
            (max_eq_left ((annulus_core_nonneg_iff ‖x‖).mpr ⟨h1.1, h1.2.1⟩))).symm
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnot3]
          exact (hmax0 _ (not_lt.mp fun hp' ↦
            let hm' := (annulus_core_nonneg_iff ‖x‖).mp hp'.le
            h1 ⟨hm'.1, hm'.2, Or.inr hx1_lt⟩)).symm
      · have hnorm_eq : ‖x‖ = x 1 := by rw [hnorm, abs_of_nonneg (not_lt.mp hx1_lt)]
        have hnot1 : ¬ (1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 ∧ (x 0 < 0 ∨ x 1 < 0)) := fun h ↦ by
          rcases h.2.2 with ha | hb <;> linarith
        by_cases h2 : x 0 ^ 2 + (x 1 - 3 / 4) ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 0
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
            ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          dsimp only [f₁]
          rw [hx0_eq, hnorm_eq, zero_pow two_ne_zero, sub_zero, max_eq_left
            ((annulus_core_nonneg_iff (x 1)).mpr
              ((sq_sub_three_fourths_le_iff (x 1)).mp (by linarith [sq_nonneg (x 0), h2.1])))]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnot3]
          exact (hmax0 _ (not_lt.mp fun hp' ↦ by
            have hm' := (annulus_core_nonneg_iff ‖x‖).mp hp'.le; rw [hnorm_eq] at hm'
            exact h2 ⟨by rw [hx0_eq]; linarith [(sq_sub_three_fourths_le_iff (x 1)).mpr hm'],
              by linarith⟩)).symm
  have hf_S₁ : EqOn (complexSupportInitial m) f₁ {x | x 0 ≤ 0 ∨ x 1 ≤ 0} := fun x hx ↦ by
    rcases hx with hx0 | hx1
    · exact hf_half hx0
    · let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 1, x 0]
      have hnorm : ‖y‖ = ‖x‖ := by
        rw [norm_fin_two_eq_sqrt, norm_fin_two_eq_sqrt]; simp [y, add_comm]
      rw [← complexSupportInitial_symm m x, hf_half (show y 0 ≤ 0 from hx1)]
      simp only [f₁, hnorm]
  have hf_S₂ : EqOn (complexSupportInitial m) (fun x ↦ f₂ x + f₃ x) {x | 0 ≤ x 0 ∧ 0 ≤ x 1} :=
    fun x hx ↦ by
      have hnot1 : ¬ (1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 ∧ (x 0 < 0 ∨ x 1 < 0)) := fun h ↦ by
        rcases h.2.2 with ha | hb <;> linarith [hx.1, hx.2]
      rw [complexSupportInitial_def]
      by_cases h2 : x 0 ^ 2 + (x 1 - 3 / 4) ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 0
      · have hf3 : f₃ x = 0 := hmax0 _ (by
          have h1 := (sq_sub_three_fourths_le_iff (x 1)).mp (by linarith [sq_nonneg (x 0), h2.1])
          have hsq1 : (1 / 2 : ℝ) ^ 2 ≤ x 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h1.1 2
          linarith [sq_nonneg (x 0 - 3 / 4)])
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        dsimp only [f₂]; rw [max_eq_left (by linarith [h2.1]), hf3, add_zero]
      · have hf2 : f₂ x = 0 := hmax0 _ (not_lt.mp fun hlt ↦ h2 ⟨by linarith, hx.1⟩)
        by_cases h3 : (x 0 - 3 / 4) ^ 2 + x 1 ^ 2 ≤ (1 / 4) ^ 2 ∧ 0 ≤ x 1
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
          dsimp only [f₃]; rw [max_eq_left (by linarith [h3.1]), hf2, zero_add]
        · have hf3 : f₃ x = 0 := hmax0 _ (not_lt.mp fun hlt ↦ h3 ⟨by linarith, hx.2⟩)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2,
            ite_eq_right_iff.mpr fun h ↦ absurd h h3]
          dsimp only; rw [hf2, hf3, add_zero]
  have huniv : {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∨ x 1 ≤ 0} ∪
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} = univ := by
    ext x; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    rcases le_total (x 0) 0 with h0 | h0 <;> rcases le_total (x 1) 0 with h1 | h1 <;> simp [h0, h1]
  rw [← continuousOn_univ, ← huniv]
  exact (hf₁.continuousOn.congr hf_S₁).union_of_isClosed ((hf₂.add hf₃).continuousOn.congr hf_S₂)
    ((isClosed_le hp0 continuous_const).union (isClosed_le hp1 continuous_const))
    ((isClosed_le continuous_const hp0).inter (isClosed_le continuous_const hp1))

end InitialDataBenchmarks

end Papers.arxiv_2303_14216
