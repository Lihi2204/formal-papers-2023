/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_00990.Equations

import PaperLib.Analysis.PDE.PeriodicDispersive.PeriodicCalculus
import PaperLib.Analysis.PDE.PeriodicDispersive.WaveExistence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Periodic Invariants of the KdV Equation by the Energy Method (`arXiv:2301.00990v1`)

This module formalizes Section 2.1 and Remark 1 of `arXiv:2301.00990v1`, proving conservation of
the first four periodic invariants `M₁, M₂, M₃, M₄` of the Korteweg--de Vries equation
`u_t - 4 u u_x - 2 u_{xxx} = 0` (`\eqref{eq1.2}`) under periodic boundary conditions via the energy
method, together with the fourth-order conservation law and parameter identities for the general KdV
equation `u_t - a u u_x - b u_{xxx} = 0` and smooth non-constant periodic traveling-wave witnesses.

## Main declarations

* `Papers.arxiv_2301_00990.kdvM1`, `Papers.arxiv_2301_00990.kdvM2`,
  `Papers.arxiv_2301_00990.kdvM3`, `Papers.arxiv_2301_00990.kdvM4`,
  `Papers.arxiv_2301_00990.generalKdVM`: periodic integral invariants (`main.tex:203–205, 284`).
* `Papers.arxiv_2301_00990.kdv_ibp_eq1_19`, `Papers.arxiv_2301_00990.kdv_ibp_eq1_20`,
  `Papers.arxiv_2301_00990.kdv_ibp_eq1_21`, `Papers.arxiv_2301_00990.kdv_ibp_eq1_22`,
  `Papers.arxiv_2301_00990.kdv_ibp_eq1_23`, `Papers.arxiv_2301_00990.kdv_ibp_eq1_24`,
  `Papers.arxiv_2301_00990.kdv_ibp_eq1_25`,
  `Papers.arxiv_2301_00990.kdv_multiplier_flux_integral_zero`,
  `Papers.arxiv_2301_00990.hasDerivAt_generalKdVM`,
  `Papers.arxiv_2301_00990.hasDerivAt_kdvM4`,
  `Papers.arxiv_2301_00990.kdv_energy_identity_eq1_18`: energy-method identities
  `\eqref{eq1.18}`--`\eqref{eq1.25}` (`main.tex:250–275`).
* `Papers.arxiv_2301_00990.hasDerivAt_kdvM1_zero`, `Papers.arxiv_2301_00990.kdvM1_conserved`,
  `Papers.arxiv_2301_00990.hasDerivAt_kdvM2_zero`, `Papers.arxiv_2301_00990.kdvM2_conserved`,
  `Papers.arxiv_2301_00990.hasDerivAt_kdvM3_zero`, `Papers.arxiv_2301_00990.kdvM3_conserved`,
  `Papers.arxiv_2301_00990.hasDerivAt_kdvM4_zero`, `Papers.arxiv_2301_00990.kdvM4_conserved`:
  conservation of `M₁, M₂, M₃, M₄` along periodic solutions of `\eqref{eq1.2}`.
* `Papers.arxiv_2301_00990.generalKdV_multiplier_flux_integral`,
  `Papers.arxiv_2301_00990.hasDerivAt_generalKdVM_zero`,
  `Papers.arxiv_2301_00990.generalKdVM_conserved`,
  `Papers.arxiv_2301_00990.generalKdV_sq_eq_twenty_mul`,
  `Papers.arxiv_2301_00990.generalKdV_ratio_relations`,
  `Papers.arxiv_2301_00990.generalKdV_params_neg_six_neg_one_iff`,
  `Papers.arxiv_2301_00990.generalKdVM_neg_six_neg_one_conserved`: Remark 1 general KdV
  conservation law and parameter relations (`main.tex:277–313`).
* `Papers.arxiv_2301_00990.exists_nontrivial_periodic_generalKdVSol`,
  `Papers.arxiv_2301_00990.exists_nontrivial_periodic_kdvSol`,
  `Papers.arxiv_2301_00990.exists_nontrivial_periodic_generalKdVSol_neg_six_neg_one`: smooth
  non-constant periodic solution witnesses.

## Source correspondence

* Section 1 (`main.tex`, lines 195--206): `\eqref{eq1.2}` and
  periodic invariants `M₁, M₂, M₃, M₄`.
* Section 2.1 (`main.tex`, lines 245--276): conservation of
  `M₁, M₂, M₃, M₄` and identities `\eqref{eq1.18}`--`\eqref{eq1.25}`.
* Remark 1 (`main.tex`, lines 277--313): general KdV invariant,
  compatibility system `5a = 3Ab, 12Bb = Aa`, `A² = 20B`, and `(a, b) = (-6, -1)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00990

open Function MeasureTheory PeriodicDispersive Set
open scoped ContDiff

/-! ### Section 1: Definitions of periodic KdV and general KdV invariants -/

/-- First periodic invariant `M₁ = ∫₀ᵀ v(x) dx` of `\eqref{eq1.2}` (`main.tex:203`). -/
def kdvM1 (T : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, v x

/-- Definitional unfolding of `kdvM1`. -/
theorem kdvM1_def (T : ℝ) (v : ℝ → ℝ) : kdvM1 T v = ∫ x in (0 : ℝ)..T, v x := by
  rw [kdvM1]

/-- Second periodic invariant `M₂ = ∫₀ᵀ v(x)² dx` of `\eqref{eq1.2}` (`main.tex:204`). -/
def kdvM2 (T : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, v x ^ 2

/-- Definitional unfolding of `kdvM2`. -/
theorem kdvM2_def (T : ℝ) (v : ℝ → ℝ) : kdvM2 T v = ∫ x in (0 : ℝ)..T, v x ^ 2 := by
  rw [kdvM2]

/-- Third periodic invariant `M₃ = ∫₀ᵀ (v_x² - (2/3) v³) dx` of `\eqref{eq1.2}` (`main.tex:204`). -/
def kdvM3 (T : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, (deriv v x ^ 2 - (2 / 3) * v x ^ 3)

/-- Definitional unfolding of `kdvM3`. -/
theorem kdvM3_def (T : ℝ) (v : ℝ → ℝ) :
    kdvM3 T v = ∫ x in (0 : ℝ)..T, (deriv v x ^ 2 - (2 / 3) * v x ^ 3) := by
  rw [kdvM3]

/-- Fourth periodic invariant `M₄ = ∫₀ᵀ (v_{xx}² - (10/3) v v_x² + (5/9) v⁴) dx` of `\eqref{eq1.2}`
(`main.tex:205`). -/
def kdvM4 (T : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T,
    (iteratedDeriv 2 v x ^ 2 - (10 / 3) * v x * deriv v x ^ 2 + (5 / 9) * v x ^ 4)

/-- Definitional unfolding of `kdvM4`. -/
theorem kdvM4_def (T : ℝ) (v : ℝ → ℝ) :
    kdvM4 T v = ∫ x in (0 : ℝ)..T,
      (iteratedDeriv 2 v x ^ 2 - (10 / 3) * v x * deriv v x ^ 2 + (5 / 9) * v x ^ 4) := by
  rw [kdvM4]

/-- Fourth-order periodic invariant `M = ∫₀ᵀ (v_{xx}² - A v v_x² + B v⁴) dx` for the general KdV
equation `u_t - a u u_x - b u_{xxx} = 0` (`main.tex:284`). -/
def generalKdVM (A B T : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, (iteratedDeriv 2 v x ^ 2 - A * v x * deriv v x ^ 2 + B * v x ^ 4)

/-- Definitional unfolding of `generalKdVM`. -/
theorem generalKdVM_def (A B T : ℝ) (v : ℝ → ℝ) :
    generalKdVM A B T v =
      ∫ x in (0 : ℝ)..T, (iteratedDeriv 2 v x ^ 2 - A * v x * deriv v x ^ 2 + B * v x ^ 4) := by
  rw [generalKdVM]

/-- At `A = 10 / 3` and `B = 5 / 9`, `generalKdVM` coincides with `kdvM4`. -/
@[simp]
theorem generalKdVM_ten_thirds_five_ninths (T : ℝ) (v : ℝ → ℝ) :
    generalKdVM (10 / 3) (5 / 9) T v = kdvM4 T v := by
  rw [generalKdVM_def, kdvM4_def]

/-! ### Internal regularity, derivative, and integral helpers -/

private lemma contDiff_slice {n : ℕ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ n (Function.uncurry u) (I ×ˢ Set.univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ n (u t) :=
  contDiffOn_univ.mp <|
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ ↦ ⟨ht, mem_univ x⟩

private lemma contDiff_timeDeriv {n : ℕ} {I : Set ℝ} (hI : IsOpen I) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ (n + 1) (Function.uncurry u) (I ×ˢ Set.univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ n (fun x ↦ deriv (fun s ↦ u s x) t) := by
  have hW : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := hI.prod isOpen_univ
  have hu' : ContDiffOn ℝ ((n : ℕ∞ω) + 1) (Function.uncurry u) (I ×ˢ Set.univ) := by
    exact_mod_cast hu
  have hfd : ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0)) (I ×ˢ Set.univ) :=
    (hu'.fderiv_of_isOpen hW le_rfl).clm_apply contDiffOn_const
  have hslice : ContDiff ℝ n (fun x ↦ fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) :=
    contDiffOn_univ.mp <|
      hfd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ ↦ ⟨ht, mem_univ x⟩
  have heq : (fun x ↦ deriv (fun s ↦ u s x) t) =
      fun x ↦ fderiv ℝ (Function.uncurry u) (t, x) (1, 0) := funext fun x ↦ by
    have hcd : ContDiffAt ℝ 1 (Function.uncurry u) (t, x) :=
      (hu.of_le (by exact_mod_cast Nat.le_add_left 1 n)).contDiffAt
        (hW.mem_nhds ⟨ht, mem_univ x⟩)
    exact (TauCeti.hasDerivAt_parameterCurve_uncurry (hcd.differentiableAt one_ne_zero)).deriv
  rwa [heq]

private lemma periodic_timeDeriv {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hper : ∀ t, Periodic (u t) T) (t : ℝ) :
    Periodic (fun x ↦ deriv (fun s ↦ u s x) t) T := fun x ↦ by
  change deriv (fun s ↦ u s (x + T)) t = deriv (fun s ↦ u s x) t
  rw [funext fun s ↦ hper s x]

private lemma hasDerivAt_iteratedDeriv {n : ℕ∞ω} {k : ℕ} {v : ℝ → ℝ} (hv : ContDiff ℝ n v)
    (hk : ((k + 1 : ℕ) : ℕ∞ω) ≤ n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k v) (iteratedDeriv (k + 1) v x) x := by
  rw [iteratedDeriv_succ]
  exact (hv.differentiable_iteratedDeriv k
    (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk) x).hasDerivAt

private lemma hasDerivAt_self_of_contDiff {n : ℕ∞ω} {v : ℝ → ℝ} (hv : ContDiff ℝ n v)
    (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt v (deriv v x) x := by
  simpa only [Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv (k := 0) hv hn x

private lemma hasDerivAt_deriv_of_contDiff {n : ℕ∞ω} {v : ℝ → ℝ} (hv : ContDiff ℝ n v)
    (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (deriv v) (iteratedDeriv 2 v x) x := by
  simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv (k := 1) hv hn x

private lemma intervalIntegral_add4 {T : ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄) :
    (∫ x in (0 : ℝ)..T, (f₁ x + f₂ x + f₃ x + f₄ x)) =
      (∫ x in (0 : ℝ)..T, f₁ x) + (∫ x in (0 : ℝ)..T, f₂ x) +
        (∫ x in (0 : ℝ)..T, f₃ x) + ∫ x in (0 : ℝ)..T, f₄ x := by
  have i₁ : IntervalIntegrable f₁ volume 0 T := h₁.intervalIntegrable 0 T
  have i₂ : IntervalIntegrable f₂ volume 0 T := h₂.intervalIntegrable 0 T
  have i₃ : IntervalIntegrable f₃ volume 0 T := h₃.intervalIntegrable 0 T
  have i₄ : IntervalIntegrable f₄ volume 0 T := h₄.intervalIntegrable 0 T
  rw [intervalIntegral.integral_add ((i₁.add i₂).add i₃) i₄,
    intervalIntegral.integral_add (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂]

private lemma intervalIntegral_add8 {T : ℝ} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : ℝ → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄)
    (h₅ : Continuous f₅) (h₆ : Continuous f₆) (h₇ : Continuous f₇) (h₈ : Continuous f₈) :
    (∫ x in (0 : ℝ)..T,
        ((f₁ x + f₂ x + f₃ x + f₄ x) + (f₅ x + f₆ x + f₇ x + f₈ x))) =
      ((∫ x in (0 : ℝ)..T, f₁ x) + (∫ x in (0 : ℝ)..T, f₂ x) +
          (∫ x in (0 : ℝ)..T, f₃ x) + ∫ x in (0 : ℝ)..T, f₄ x) +
        ((∫ x in (0 : ℝ)..T, f₅ x) + (∫ x in (0 : ℝ)..T, f₆ x) +
          (∫ x in (0 : ℝ)..T, f₇ x) + ∫ x in (0 : ℝ)..T, f₈ x) := by
  have ia : IntervalIntegrable (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x) volume 0 T :=
    (((h₁.add h₂).add h₃).add h₄).intervalIntegrable 0 T
  have ib : IntervalIntegrable (fun x ↦ f₅ x + f₆ x + f₇ x + f₈ x) volume 0 T :=
    (((h₅.add h₆).add h₇).add h₈).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add ia ib, intervalIntegral_add4 h₁ h₂ h₃ h₄,
    intervalIntegral_add4 h₅ h₆ h₇ h₈]

/-! ### Section 2: Energy-method identities (`\eqref{eq1.18}`--`\eqref{eq1.25}`) -/

/-- Periodic integration-by-parts identity `-8 ∫ v v_x v_{xxxx} = -20 ∫ v_x v_{xx}²`
(`\eqref{eq1.19}`, `main.tex:263`). -/
theorem kdv_ibp_eq1_19 {T : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ 4 v) (hper : Periodic v T) :
    -8 * ∫ x in (0 : ℝ)..T, v x * deriv v x * iteratedDeriv 4 v x =
      -20 * ∫ x in (0 : ℝ)..T, deriv v x * iteratedDeriv 2 v x ^ 2 := by
  rw [intervalIntegral_mul_deriv_mul_iteratedDeriv_four hv hper]
  ring

/-- Periodic integration-by-parts identity `-(80/3) ∫ v² v_x v_{xx} = (80/3) ∫ v v_x³`
(`\eqref{eq1.20}`, `main.tex:264`). -/
theorem kdv_ibp_eq1_20 {T : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hper : Periodic v T) :
    -(80 / 3) * ∫ x in (0 : ℝ)..T, v x ^ 2 * deriv v x * iteratedDeriv 2 v x =
      (80 / 3) * ∫ x in (0 : ℝ)..T, v x * deriv v x ^ 3 := by
  rw [intervalIntegral_sq_mul_deriv_mul_iteratedDeriv_two hv hper]
  ring

/-- Periodic derivative-vanishing identity `-(80/9) ∫ v⁴ v_x = 0` (`\eqref{eq1.21}`,
`main.tex:265`). -/
theorem kdv_ibp_eq1_21 {T : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hper : Periodic v T) :
    -(80 / 9) * ∫ x in (0 : ℝ)..T, v x ^ 4 * deriv v x = 0 := by
  rw [intervalIntegral_pow_mul_deriv_eq_zero (n := 4) hv hper, mul_zero]

/-- Periodic derivative-vanishing identity `-4 ∫ v_{xxx} v_{xxxx} = 0` (`\eqref{eq1.22}`,
`main.tex:266`). -/
theorem kdv_ibp_eq1_22 {T : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ 4 v) (hper : Periodic v T) :
    -4 * ∫ x in (0 : ℝ)..T, iteratedDeriv 3 v x * iteratedDeriv 4 v x = 0 := by
  have hv' : ContDiff ℝ ((3 : ℕ) + 1) v := hv.of_le (by norm_num)
  rw [intervalIntegral_iteratedDeriv_mul_succ_self_eq_zero (k := 3) hv' hper, mul_zero]

/-- Periodic integration-by-parts identity `-(20/3) ∫ v_{xxx} v_x² = (40/3) ∫ v_x v_{xx}²`
(`\eqref{eq1.23}`, `main.tex:269`). -/
theorem kdv_ibp_eq1_23 {T : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (hper : Periodic v T) :
    -(20 / 3) * ∫ x in (0 : ℝ)..T, iteratedDeriv 3 v x * deriv v x ^ 2 =
      (40 / 3) * ∫ x in (0 : ℝ)..T, deriv v x * iteratedDeriv 2 v x ^ 2 := by
  have hcomm : (∫ x in (0 : ℝ)..T, iteratedDeriv 3 v x * deriv v x ^ 2) =
      ∫ x in (0 : ℝ)..T, deriv v x ^ 2 * iteratedDeriv 3 v x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hcomm, intervalIntegral_deriv_sq_mul_iteratedDeriv_three hv hper]
  ring

/-- Periodic integration-by-parts identity `-(40/3) ∫ v v_{xx} v_{xxx} = (20/3) ∫ v_x v_{xx}²`
(`\eqref{eq1.24}`, `main.tex:270`). -/
theorem kdv_ibp_eq1_24 {T : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (hper : Periodic v T) :
    -(40 / 3) * ∫ x in (0 : ℝ)..T, v x * iteratedDeriv 2 v x * iteratedDeriv 3 v x =
      (20 / 3) * ∫ x in (0 : ℝ)..T, deriv v x * iteratedDeriv 2 v x ^ 2 := by
  rw [intervalIntegral_mul_iteratedDeriv_two_mul_three hv hper]
  ring

/-- Periodic integration-by-parts identity `-(40/9) ∫ v³ v_{xxx} = -(40/3) ∫ v v_x³`
(`\eqref{eq1.25}`, `main.tex:271`). -/
theorem kdv_ibp_eq1_25 {T : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (hper : Periodic v T) :
    -(40 / 9) * ∫ x in (0 : ℝ)..T, v x ^ 3 * iteratedDeriv 3 v x =
      -(40 / 3) * ∫ x in (0 : ℝ)..T, v x * deriv v x ^ 3 := by
  rw [intervalIntegral_cube_mul_iteratedDeriv_three hv hper]
  ring

/-- Vanishing of the periodic spatial flux pairing between `4 v v_x + 2 v_{xxx}` and the KdV
energy multiplier `2 v_{xxxx} + (10/3) v_x² + (20/3) v v_{xx} + (20/9) v³`, obtained by
substituting `\eqref{eq1.19}`--`\eqref{eq1.25}` into `\eqref{eq1.18}` (`main.tex:255–275`). -/
theorem kdv_multiplier_flux_integral_zero {T : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 4 v) (hper : Periodic v T) :
    ∫ x in (0 : ℝ)..T,
      (2 * iteratedDeriv 4 v x + (10 / 3) * deriv v x ^ 2 +
        (20 / 3) * v x * iteratedDeriv 2 v x + (20 / 9) * v x ^ 3) *
        (4 * v x * deriv v x + 2 * iteratedDeriv 3 v x) = 0 := by
  have hc0 : Continuous v := hv.continuous
  have hc1 : Continuous (deriv v) := hv.continuous_deriv (by norm_num)
  have hc2 : Continuous (iteratedDeriv 2 v) := hv.continuous_iteratedDeriv 2 (by norm_num)
  have hc3 : Continuous (iteratedDeriv 3 v) := hv.continuous_iteratedDeriv 3 (by norm_num)
  have hc4 : Continuous (iteratedDeriv 4 v) := hv.continuous_iteratedDeriv 4 le_rfl
  suffices hneg : -(∫ x in (0 : ℝ)..T,
      (2 * iteratedDeriv 4 v x + (10 / 3) * deriv v x ^ 2 +
        (20 / 3) * v x * iteratedDeriv 2 v x + (20 / 9) * v x ^ 3) *
        (4 * v x * deriv v x + 2 * iteratedDeriv 3 v x)) = 0 by linarith
  have hexp : ∀ x, -((2 * iteratedDeriv 4 v x + (10 / 3) * deriv v x ^ 2 +
        (20 / 3) * v x * iteratedDeriv 2 v x + (20 / 9) * v x ^ 3) *
        (4 * v x * deriv v x + 2 * iteratedDeriv 3 v x)) =
      ((-8 * (v x * deriv v x * iteratedDeriv 4 v x) + -(40 / 3) * (v x * deriv v x ^ 3) +
          -(80 / 3) * (v x ^ 2 * deriv v x * iteratedDeriv 2 v x) +
          -(80 / 9) * (v x ^ 4 * deriv v x)) +
        (-4 * (iteratedDeriv 3 v x * iteratedDeriv 4 v x) +
          -(20 / 3) * (iteratedDeriv 3 v x * deriv v x ^ 2) +
          -(40 / 3) * (v x * iteratedDeriv 2 v x * iteratedDeriv 3 v x) +
          -(40 / 9) * (v x ^ 3 * iteratedDeriv 3 v x))) := fun _ ↦ by ring
  rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr fun x _ ↦ hexp x,
    intervalIntegral_add8 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [intervalIntegral.integral_const_mul]
  rw [kdv_ibp_eq1_19 hv hper, kdv_ibp_eq1_20 (hv.of_le (by norm_num)) hper,
    kdv_ibp_eq1_21 (hv.of_le (by norm_num)) hper, kdv_ibp_eq1_22 hv hper,
    kdv_ibp_eq1_23 (hv.of_le (by norm_num)) hper, kdv_ibp_eq1_24 (hv.of_le (by norm_num)) hper,
    kdv_ibp_eq1_25 (hv.of_le (by norm_num)) hper]
  ring

/-- Time-derivative variational formula for `generalKdVM A B T (u s)` along a periodic `C⁴`
spacetime field `u` on an open time domain `I` (`main.tex:254–258, 284`). -/
theorem hasDerivAt_generalKdVM {A B : ℝ} {I : Set ℝ} (hI : IsOpen I) {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 4 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ generalKdVM A B T (u s))
      (∫ x in (0 : ℝ)..T,
        (2 * iteratedDeriv 4 (u t) x + A * deriv (u t) x ^ 2 +
          2 * A * u t x * iteratedDeriv 2 (u t) x + 4 * B * u t x ^ 3) *
          deriv (fun s ↦ u s x) t) t := by
  let v := u t
  let w : ℝ → ℝ := fun x ↦ deriv (fun s ↦ u s x) t
  have hv : ContDiff ℝ 4 v := contDiff_slice hu ht
  have hw2 : ContDiff ℝ 2 w :=
    contDiff_timeDeriv hI (hu.of_le (by norm_num : ((2 + 1 : ℕ) : ℕ∞ω) ≤ 4)) ht
  have hperv : Periodic v T := hper t
  have hperw : Periodic w T := periodic_timeDeriv hper t
  have hu0 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ) := hu.of_le (by norm_num)
  have hu1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (I ×ˢ Set.univ) :=
    contDiffOn_deriv_snd_of_contDiffOn hI (hu.of_le (by norm_num))
  have hu2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) (I ×ˢ Set.univ) :=
    (contDiffOn_iteratedDeriv_snd_of_contDiffOn (n := 2) (m := 2) hI hu).of_le (by norm_num)
  let G : ℝ × ℝ → ℝ := fun p ↦
    iteratedDeriv 2 (u p.1) p.2 ^ 2 - A * u p.1 p.2 * deriv (u p.1) p.2 ^ 2 + B * u p.1 p.2 ^ 4
  have hG : ContDiffOn ℝ 1 G (I ×ˢ Set.univ) :=
    ((hu2.pow 2).sub ((contDiffOn_const.mul hu0).mul (hu1.pow 2))).add
      (contDiffOn_const.mul (hu0.pow 4))
  have hpart : ∀ x, HasDerivAt (fun s ↦ G (s, x))
      (2 * (iteratedDeriv 2 v x * iteratedDeriv 2 w x) + -(A * (deriv v x ^ 2 * w x)) +
        -(2 * A * ((v x * deriv v x) * deriv w x)) + 4 * B * v x ^ 3 * w x) t := fun x ↦ by
    have hd0 : HasDerivAt (fun s ↦ u s x) (w x) t := by
      simpa only [iteratedDeriv_zero] using
        hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 0) hI hu0 ht x
    have hd1 : HasDerivAt (fun s ↦ deriv (u s) x) (deriv w x) t :=
      hasDerivAt_deriv_snd_of_contDiffOn hI (hu.of_le (by norm_num)) ht x
    have hd2 : HasDerivAt (fun s ↦ iteratedDeriv 2 (u s) x) (iteratedDeriv 2 w x) t :=
      hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 2) hI (hu.of_le (by norm_num)) ht x
    refine (((hd2.fun_pow 2).sub ((hd0.const_mul A).fun_mul (hd1.fun_pow 2))).add
      ((hd0.fun_pow 4).const_mul B)).congr_deriv ?_
    simp only [Nat.cast_ofNat, v]; ring
  have hd_raw := hasDerivAt_intervalIntegral_of_contDiffOn_prod (T := T) hI hG ht hpart
  rw [funext fun s ↦ generalKdVM_def A B T (u s)]
  refine hd_raw.congr_deriv ?_
  have hvc0 : Continuous v := hv.continuous
  have hvc1 : Continuous (deriv v) := hv.continuous_deriv (by norm_num)
  have hvc2 : Continuous (iteratedDeriv 2 v) := hv.continuous_iteratedDeriv 2 (by norm_num)
  have hvc4 : Continuous (iteratedDeriv 4 v) := hv.continuous_iteratedDeriv 4 le_rfl
  have hwc0 : Continuous w := hw2.continuous
  have hwc1 : Continuous (deriv w) := hw2.continuous_deriv (by norm_num)
  have hwc2 : Continuous (iteratedDeriv 2 w) := hw2.continuous_iteratedDeriv 2 le_rfl
  rw [intervalIntegral_add4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  have hibp2 : (∫ x in (0 : ℝ)..T, iteratedDeriv 2 v x * iteratedDeriv 2 w x) =
      ∫ x in (0 : ℝ)..T, iteratedDeriv 4 v x * w x := by
    have step1 := intervalIntegral_iteratedDeriv_mul_succ_eq_neg (j := 2) (m := 1)
      (hv.of_le (by norm_num)) hw2 hperv hperw
    have step2 := intervalIntegral_iteratedDeriv_mul_succ_eq_neg (j := 3) (m := 0)
      hv (hw2.of_le (by norm_num)) hperv hperw
    simp only [iteratedDeriv_zero] at step2
    linarith
  have hvv' : ContDiff ℝ 1 (fun x ↦ v x * deriv v x) :=
    (hv.of_le (by norm_num)).mul ((hv.of_le (by norm_num : (1 : ℕ∞ω) + 1 ≤ 4)).deriv')
  have hibp1 : (∫ x in (0 : ℝ)..T, (v x * deriv v x) * deriv w x) =
      -∫ x in (0 : ℝ)..T, (deriv v x ^ 2 + v x * iteratedDeriv 2 v x) * w x := by
    rw [intervalIntegral_mul_deriv_eq_neg hvv' (hw2.of_le (by norm_num))
      (hperv.mul hperv.deriv) hperw]
    congr 1
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [((hasDerivAt_self_of_contDiff hv (by norm_num) x).fun_mul
        (hasDerivAt_deriv_of_contDiff hv (by norm_num) x)).deriv]
      ring
  have hpt : ∀ x, (2 * iteratedDeriv 4 v x + A * deriv v x ^ 2 +
        2 * A * v x * iteratedDeriv 2 v x + 4 * B * v x ^ 3) * w x =
      2 * (iteratedDeriv 4 v x * w x) + -(A * (deriv v x ^ 2 * w x)) +
        2 * A * ((deriv v x ^ 2 + v x * iteratedDeriv 2 v x) * w x) +
        4 * B * v x ^ 3 * w x := fun _ ↦ by ring
  rw [intervalIntegral.integral_congr fun x _ ↦ hpt x,
    intervalIntegral_add4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hibp2, hibp1]
  ring

/-- Time-derivative identity for the fourth KdV invariant `M₄` (`\eqref{eq1.18}`,
`main.tex:254–258`). -/
theorem hasDerivAt_kdvM4 {I : Set ℝ} (hI : IsOpen I) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 4 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ kdvM4 T (u s))
      (∫ x in (0 : ℝ)..T,
        (2 * iteratedDeriv 4 (u t) x + (10 / 3) * deriv (u t) x ^ 2 +
          (20 / 3) * u t x * iteratedDeriv 2 (u t) x + (20 / 9) * u t x ^ 3) *
          deriv (fun s ↦ u s x) t) t := by
  have hd := hasDerivAt_generalKdVM (A := 10 / 3) (B := 5 / 9) hI hu hper ht
  simp only [generalKdVM_ten_thirds_five_ninths] at hd
  exact hd.congr_deriv (intervalIntegral.integral_congr fun _ _ ↦ by ring)

/-- Expanded eight-integral energy identity `\eqref{eq1.18}` (`main.tex:254–260`) obtained by
pairing the KdV equation `u_t - 4 u u_x - 2 u_{xxx} = 0` against
`2 u_{xxxx} + (10 / 3) u_x² + (20 / 3) u u_{xx} + (20 / 9) u³` over `[0, T]`. -/
theorem kdv_energy_identity_eq1_18 {I : Set ℝ} (hI : IsOpen I) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 4 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsKdVSol I u) {t : ℝ} (ht : t ∈ I) :
    0 = deriv (fun s ↦ kdvM4 T (u s)) t -
      8 * (∫ x in (0 : ℝ)..T, u t x * deriv (u t) x * iteratedDeriv 4 (u t) x) -
      (40 / 3) * (∫ x in (0 : ℝ)..T, u t x * deriv (u t) x ^ 3) -
      (80 / 3) * (∫ x in (0 : ℝ)..T, u t x ^ 2 * deriv (u t) x * iteratedDeriv 2 (u t) x) -
      (80 / 9) * (∫ x in (0 : ℝ)..T, u t x ^ 4 * deriv (u t) x) -
      4 * (∫ x in (0 : ℝ)..T, iteratedDeriv 3 (u t) x * iteratedDeriv 4 (u t) x) -
      (20 / 3) * (∫ x in (0 : ℝ)..T, iteratedDeriv 3 (u t) x * deriv (u t) x ^ 2) -
      (40 / 3) * (∫ x in (0 : ℝ)..T, u t x * iteratedDeriv 2 (u t) x * iteratedDeriv 3 (u t) x) -
      (40 / 9) * ∫ x in (0 : ℝ)..T, u t x ^ 3 * iteratedDeriv 3 (u t) x := by
  have hv : ContDiff ℝ 4 (u t) := contDiff_slice hu ht
  have hc0 : Continuous (u t) := hv.continuous
  have hc1 : Continuous (deriv (u t)) := hv.continuous_deriv (by norm_num)
  have hc2 : Continuous (iteratedDeriv 2 (u t)) := hv.continuous_iteratedDeriv 2 (by norm_num)
  have hc3 : Continuous (iteratedDeriv 3 (u t)) := hv.continuous_iteratedDeriv 3 (by norm_num)
  have hc4 : Continuous (iteratedDeriv 4 (u t)) := hv.continuous_iteratedDeriv 4 le_rfl
  rw [(hasDerivAt_kdvM4 hI hu hper ht).deriv]
  have hpde : ∀ x, deriv (fun s ↦ u s x) t =
      4 * u t x * deriv (u t) x + 2 * iteratedDeriv 3 (u t) x := fun x ↦ by
    linarith [(isKdVSol_def I u).mp hsol t ht x]
  rw [intervalIntegral.integral_congr fun x _ ↦ by rw [hpde x]]
  have hexp : ∀ x,
      (2 * iteratedDeriv 4 (u t) x + (10 / 3) * deriv (u t) x ^ 2 +
        (20 / 3) * u t x * iteratedDeriv 2 (u t) x + (20 / 9) * u t x ^ 3) *
        (4 * u t x * deriv (u t) x + 2 * iteratedDeriv 3 (u t) x) =
      ((8 * (u t x * deriv (u t) x * iteratedDeriv 4 (u t) x) +
          (40 / 3) * (u t x * deriv (u t) x ^ 3) +
          (80 / 3) * (u t x ^ 2 * deriv (u t) x * iteratedDeriv 2 (u t) x) +
          (80 / 9) * (u t x ^ 4 * deriv (u t) x)) +
        (4 * (iteratedDeriv 3 (u t) x * iteratedDeriv 4 (u t) x) +
          (20 / 3) * (iteratedDeriv 3 (u t) x * deriv (u t) x ^ 2) +
          (40 / 3) * (u t x * iteratedDeriv 2 (u t) x * iteratedDeriv 3 (u t) x) +
          (40 / 9) * (u t x ^ 3 * iteratedDeriv 3 (u t) x))) := fun _ ↦ by ring
  rw [intervalIntegral.integral_congr fun x _ ↦ hexp x,
    intervalIntegral_add8 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [intervalIntegral.integral_const_mul]
  ring

/-! ### Section 3: Conservation of `M₁, M₂, M₃, M₄` for the KdV equation -/

/-- The first KdV invariant `M₁` has zero time derivative along any periodic `C³` solution of
`\eqref{eq1.2}`, corresponding to energy multiplier `1` (`main.tex:247`). -/
theorem hasDerivAt_kdvM1_zero {I : Set ℝ} (hI : IsOpen I) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsKdVSol I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ kdvM1 T (u s)) 0 t := by
  have hv : ContDiff ℝ 3 (u t) := contDiff_slice hu ht
  have hperv : Periodic (u t) T := hper t
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ) := hu.of_le (by norm_num)
  rw [funext fun s ↦ kdvM1_def T (u s)]
  refine hasDerivAt_intervalIntegral_zero_of_periodic_flux hI hu1 ht
    (Q := fun x ↦ 2 * u t x ^ 2 + 2 * iteratedDeriv 2 (u t) x)
    (var := fun x ↦ 1 * (4 * u t x * deriv (u t) x + 2 * iteratedDeriv 3 (u t) x))
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ by simp [hperv x, hperv.iteratedDeriv 2 x])
  · refine ((((hasDerivAt_self_of_contDiff hv (by norm_num) x).fun_pow 2).const_mul 2).add
      ((hasDerivAt_iteratedDeriv (k := 2) hv le_rfl x).const_mul 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  · have hd0 : HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t := by
      simpa only [iteratedDeriv_zero] using
        hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 0) hI hu1 ht x
    exact hd0.congr_deriv (by linarith [(isKdVSol_def I u).mp hsol t ht x])

/-- Conservation of `M₁` along periodic `C³` solutions of `\eqref{eq1.2}` (`main.tex:247`). -/
theorem kdvM1_conserved {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I) {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsKdVSol I u) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    kdvM1 T (u t₁) = kdvM1 T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun _ ht ↦ hasDerivAt_kdvM1_zero hI hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-- The second KdV invariant `M₂` has zero time derivative along any periodic `C³` solution of
`\eqref{eq1.2}`, corresponding to energy multiplier `u` (`main.tex:247`). -/
theorem hasDerivAt_kdvM2_zero {I : Set ℝ} (hI : IsOpen I) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsKdVSol I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ kdvM2 T (u s)) 0 t := by
  have hv : ContDiff ℝ 3 (u t) := contDiff_slice hu ht
  have hperv : Periodic (u t) T := hper t
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ) := hu.of_le (by norm_num)
  rw [funext fun s ↦ kdvM2_def T (u s)]
  refine hasDerivAt_intervalIntegral_zero_of_periodic_flux hI (hu1.pow 2) ht
    (Q := fun x ↦ (8 / 3) * u t x ^ 3 + 4 * u t x * iteratedDeriv 2 (u t) x -
      2 * deriv (u t) x ^ 2)
    (var := fun x ↦ 2 * u t x * (4 * u t x * deriv (u t) x + 2 * iteratedDeriv 3 (u t) x))
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ by simp [hperv x, hperv.deriv x, hperv.iteratedDeriv 2 x])
  · have hd0 := hasDerivAt_self_of_contDiff hv (by norm_num) x
    have hd1 := hasDerivAt_deriv_of_contDiff hv (by norm_num) x
    have hd2 := hasDerivAt_iteratedDeriv (k := 2) hv le_rfl x
    refine ((((hd0.fun_pow 3).const_mul (8 / 3)).add
      ((hd0.const_mul 4).fun_mul hd2)).sub ((hd1.fun_pow 2).const_mul 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  · have hd0 : HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t := by
      simpa only [iteratedDeriv_zero] using
        hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 0) hI hu1 ht x
    have h_ut : deriv (fun s ↦ u s x) t =
        4 * u t x * deriv (u t) x + 2 * iteratedDeriv 3 (u t) x := by
      linarith [(isKdVSol_def I u).mp hsol t ht x]
    refine (hd0.fun_pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, h_ut]; ring

/-- Conservation of `M₂` along periodic `C³` solutions of `\eqref{eq1.2}` (`main.tex:247`). -/
theorem kdvM2_conserved {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I) {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsKdVSol I u) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    kdvM2 T (u t₁) = kdvM2 T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun _ ht ↦ hasDerivAt_kdvM2_zero hI hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-- The third KdV invariant `M₃` has zero time derivative along any periodic `C³` solution of
`\eqref{eq1.2}`, via energy multiplier `u² + u_{xx}` (`main.tex:247`). -/
theorem hasDerivAt_kdvM3_zero {I : Set ℝ} (hI : IsOpen I) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsKdVSol I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ kdvM3 T (u s)) 0 t := by
  let v := u t
  let w : ℝ → ℝ := fun x ↦ deriv (fun s ↦ u s x) t
  have hv : ContDiff ℝ 3 v := contDiff_slice hu ht
  have hw1 : ContDiff ℝ 1 w :=
    contDiff_timeDeriv hI (hu.of_le (by norm_num : ((1 + 1 : ℕ) : ℕ∞ω) ≤ 3)) ht
  have hperv : Periodic v T := hper t
  have hperw : Periodic w T := periodic_timeDeriv hper t
  have hu0 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ) := hu.of_le (by norm_num)
  have hu1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (I ×ˢ Set.univ) :=
    contDiffOn_deriv_snd_of_contDiffOn hI (hu.of_le (by norm_num))
  let G : ℝ × ℝ → ℝ := fun p ↦ deriv (u p.1) p.2 ^ 2 - (2 / 3) * u p.1 p.2 ^ 3
  have hG : ContDiffOn ℝ 1 G (I ×ˢ Set.univ) :=
    (hu1.pow 2).sub (contDiffOn_const.mul (hu0.pow 3))
  have hpart : ∀ x, HasDerivAt (fun s ↦ G (s, x))
      (2 * (deriv v x * deriv w x) - 2 * (v x ^ 2 * w x)) t := fun x ↦ by
    have hd0 : HasDerivAt (fun s ↦ u s x) (w x) t := by
      simpa only [iteratedDeriv_zero] using
        hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 0) hI hu0 ht x
    have hd1 : HasDerivAt (fun s ↦ deriv (u s) x) (deriv w x) t :=
      hasDerivAt_deriv_snd_of_contDiffOn hI (hu.of_le (by norm_num)) ht x
    refine ((hd1.fun_pow 2).sub ((hd0.fun_pow 3).const_mul (2 / 3))).congr_deriv ?_
    simp only [Nat.cast_ofNat, v]; ring
  have hd_raw := hasDerivAt_intervalIntegral_of_contDiffOn_prod (T := T) hI hG ht hpart
  rw [funext fun s ↦ kdvM3_def T (u s)]
  refine hd_raw.congr_deriv ?_
  have hvc0 : Continuous v := hv.continuous
  have hvc1 : Continuous (deriv v) := hv.continuous_deriv (by norm_num)
  have hvc2 : Continuous (iteratedDeriv 2 v) := hv.continuous_iteratedDeriv 2 (by norm_num)
  have hvc3 : Continuous (iteratedDeriv 3 v) := hv.continuous_iteratedDeriv 3 le_rfl
  have hwc0 : Continuous w := hw1.continuous
  have hwc1 : Continuous (deriv w) := hw1.continuous_deriv le_rfl
  have i1 : IntervalIntegrable (fun x ↦ 2 * (deriv v x * deriv w x)) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  have i2 : IntervalIntegrable (fun x ↦ 2 * (v x ^ 2 * w x)) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hibp : (∫ x in (0 : ℝ)..T, deriv v x * deriv w x) =
      -∫ x in (0 : ℝ)..T, iteratedDeriv 2 v x * w x := by
    simpa only [Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one] using
      intervalIntegral_iteratedDeriv_mul_succ_eq_neg (j := 1) (m := 0)
        (hv.of_le (by norm_num)) hw1 hperv hperw
  have hflux : (∫ x in (0 : ℝ)..T, (v x ^ 2 + iteratedDeriv 2 v x) * w x) = 0 := by
    have hpde : ∀ x, w x = 4 * v x * deriv v x + 2 * iteratedDeriv 3 v x := fun x ↦ by
      linarith [(isKdVSol_def I u).mp hsol t ht x]
    rw [intervalIntegral.integral_congr fun x _ ↦ by rw [hpde x]]
    refine intervalIntegral_eq_zero_of_hasDerivAt_periodic
      (F := fun x ↦ (v x ^ 2 + iteratedDeriv 2 v x) ^ 2)
      (fun x ↦ ?_) (by fun_prop) (fun x ↦ by simp [hperv x, hperv.iteratedDeriv 2 x])
    exact ((((hasDerivAt_self_of_contDiff hv (by norm_num) x).fun_pow 2).fun_add
      (hasDerivAt_iteratedDeriv (k := 2) hv le_rfl x)).fun_pow 2).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  have i3 : IntervalIntegrable (fun x ↦ v x ^ 2 * w x) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  have i4 : IntervalIntegrable (fun x ↦ iteratedDeriv 2 v x * w x) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  rw [intervalIntegral.integral_congr fun x _ ↦ add_mul (v x ^ 2) (iteratedDeriv 2 v x) (w x),
    intervalIntegral.integral_add i3 i4] at hflux
  linarith

/-- Conservation of `M₃` along periodic `C³` solutions of `\eqref{eq1.2}` (`main.tex:247`). -/
theorem kdvM3_conserved {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I) {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsKdVSol I u) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    kdvM3 T (u t₁) = kdvM3 T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun _ ht ↦ hasDerivAt_kdvM3_zero hI hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-- The fourth KdV invariant `M₄` has zero time derivative along any periodic `C⁴` solution of
`\eqref{eq1.2}`, combining `\eqref{eq1.18}` with `\eqref{eq1.19}`--`\eqref{eq1.25}`
(`main.tex:250–275`). -/
theorem hasDerivAt_kdvM4_zero {I : Set ℝ} (hI : IsOpen I) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 4 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsKdVSol I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ kdvM4 T (u s)) 0 t := by
  refine (hasDerivAt_kdvM4 hI hu hper ht).congr_deriv ?_
  have hpde : ∀ x, deriv (fun s ↦ u s x) t =
      4 * u t x * deriv (u t) x + 2 * iteratedDeriv 3 (u t) x := fun x ↦ by
    linarith [(isKdVSol_def I u).mp hsol t ht x]
  rw [intervalIntegral.integral_congr fun x _ ↦ by rw [hpde x]]
  exact kdv_multiplier_flux_integral_zero (contDiff_slice hu ht) (hper t)

/-- Conservation of `M₄` along periodic `C⁴` solutions of `\eqref{eq1.2}` (`main.tex:250–275`). -/
theorem kdvM4_conserved {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I) {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 4 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsKdVSol I u) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    kdvM4 T (u t₁) = kdvM4 T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun _ ht ↦ hasDerivAt_kdvM4_zero hI hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-! ### Section 4: Remark 1 — General KdV equation `u_t - a u u_x - b u_{xxx} = 0` -/

/-- General periodic energy-method flux identity for `u_t - a u u_x - b u_{xxx} = 0` and
`M(t) = ∫₀ᵀ (u_{xx}² - A u u_x² + B u⁴) dx`, expressing the pairing of `a v v_x + b v_{xxx}` with
`2 v_{xxxx} + A v_x² + 2 A v v_{xx} + 4 B v³` in terms of `5a - 3Ab` and `12Bb - Aa`
(`main.tex:286–294`). -/
theorem generalKdV_multiplier_flux_integral {a b A B T : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 4 v) (hper : Periodic v T) :
    ∫ x in (0 : ℝ)..T,
        (2 * iteratedDeriv 4 v x + A * deriv v x ^ 2 + 2 * A * v x * iteratedDeriv 2 v x +
          4 * B * v x ^ 3) * (a * v x * deriv v x + b * iteratedDeriv 3 v x) =
      (5 * a - 3 * A * b) * (∫ x in (0 : ℝ)..T, deriv v x * iteratedDeriv 2 v x ^ 2) +
        (12 * B * b - A * a) * ∫ x in (0 : ℝ)..T, v x * deriv v x ^ 3 := by
  have hc0 : Continuous v := hv.continuous
  have hc1 : Continuous (deriv v) := hv.continuous_deriv (by norm_num)
  have hc2 : Continuous (iteratedDeriv 2 v) := hv.continuous_iteratedDeriv 2 (by norm_num)
  have hc3 : Continuous (iteratedDeriv 3 v) := hv.continuous_iteratedDeriv 3 (by norm_num)
  have hc4 : Continuous (iteratedDeriv 4 v) := hv.continuous_iteratedDeriv 4 le_rfl
  have hexp : ∀ x, (2 * iteratedDeriv 4 v x + A * deriv v x ^ 2 +
        2 * A * v x * iteratedDeriv 2 v x + 4 * B * v x ^ 3) *
        (a * v x * deriv v x + b * iteratedDeriv 3 v x) =
      ((2 * a * (v x * deriv v x * iteratedDeriv 4 v x) + (a * A) * (v x * deriv v x ^ 3) +
          (2 * a * A) * (v x ^ 2 * deriv v x * iteratedDeriv 2 v x) +
          (4 * a * B) * (v x ^ 4 * deriv v x)) +
        ((2 * b) * (iteratedDeriv 3 v x * iteratedDeriv 4 v x) +
          (A * b) * (deriv v x ^ 2 * iteratedDeriv 3 v x) +
          (2 * A * b) * (v x * iteratedDeriv 2 v x * iteratedDeriv 3 v x) +
          (4 * B * b) * (v x ^ 3 * iteratedDeriv 3 v x))) := fun _ ↦ by ring
  have hv31 : ContDiff ℝ ((3 : ℕ) + 1) v := hv.of_le (by norm_num)
  rw [intervalIntegral.integral_congr fun x _ ↦ hexp x,
    intervalIntegral_add8 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [intervalIntegral.integral_const_mul]
  rw [intervalIntegral_mul_deriv_mul_iteratedDeriv_four hv hper,
    intervalIntegral_sq_mul_deriv_mul_iteratedDeriv_two (hv.of_le (by norm_num)) hper,
    intervalIntegral_pow_mul_deriv_eq_zero (n := 4) (hv.of_le (by norm_num)) hper,
    intervalIntegral_iteratedDeriv_mul_succ_self_eq_zero (k := 3) hv31 hper,
    intervalIntegral_deriv_sq_mul_iteratedDeriv_three (hv.of_le (by norm_num)) hper,
    intervalIntegral_mul_iteratedDeriv_two_mul_three (hv.of_le (by norm_num)) hper,
    intervalIntegral_cube_mul_iteratedDeriv_three (hv.of_le (by norm_num)) hper]
  ring

/-- Under `5a = 3Ab` and `12Bb = Aa`, `generalKdVM A B T` has zero time derivative along any
periodic `C⁴` solution of `u_t - a u u_x - b u_{xxx} = 0` (`main.tex:278–294`). -/
theorem hasDerivAt_generalKdVM_zero {a b A B : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (h1 : 5 * a = 3 * A * b) (h2 : 12 * B * b = A * a) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 4 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsGeneralKdVSol a b I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ generalKdVM A B T (u s)) 0 t := by
  refine (hasDerivAt_generalKdVM hI hu hper ht).congr_deriv ?_
  have hpde : ∀ x, deriv (fun s ↦ u s x) t =
      a * u t x * deriv (u t) x + b * iteratedDeriv 3 (u t) x := fun x ↦ by
    linarith [(isGeneralKdVSol_def a b I u).mp hsol t ht x]
  rw [intervalIntegral.integral_congr fun x _ ↦ by rw [hpde x],
    generalKdV_multiplier_flux_integral (contDiff_slice hu ht) (hper t),
    sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]
  ring

/-- Conservation of `generalKdVM A B T` along periodic `C⁴` solutions of
`u_t - a u u_x - b u_{xxx} = 0` on a preconnected open time domain when `5a = 3Ab` and `12Bb = Aa`
(`main.tex:278–294`). -/
theorem generalKdVM_conserved {a b A B : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hI_conn : IsPreconnected I) (h1 : 5 * a = 3 * A * b) (h2 : 12 * B * b = A * a)
    {T : ℝ} {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 4 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsGeneralKdVSol a b I u) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    generalKdVM A B T (u t₁) = generalKdVM A B T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun _ ht ↦ hasDerivAt_generalKdVM_zero hI h1 h2 hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-- Quadratic relation `A² = 20B` implied by `5a = 3Ab` and `12Bb = Aa` whenever `b ≠ 0`
(`main.tex:288–302`). -/
theorem generalKdV_sq_eq_twenty_mul {a b A B : ℝ} (hb : b ≠ 0)
    (h1 : 5 * a = 3 * A * b) (h2 : 12 * B * b = A * a) :
    A ^ 2 = 20 * B := by
  apply mul_right_cancel₀ hb
  calc A ^ 2 * b = (1 / 3) * A * (3 * A * b) := by ring
    _ = (1 / 3) * A * (5 * a) := by rw [← h1]
    _ = (5 / 3) * (A * a) := by ring
    _ = (5 / 3) * (12 * B * b) := by rw [← h2]
    _ = 20 * B * b := by ring

/-- Ratio chain `a / b = 3A / 5 = 12B / A` and quadratic relation `A² = 20B` for nondegenerate
parameters `b ≠ 0` and `A ≠ 0` (`main.tex:296–302`). -/
theorem generalKdV_ratio_relations {a b A B : ℝ} (hb : b ≠ 0) (hA : A ≠ 0)
    (h1 : 5 * a = 3 * A * b) (h2 : 12 * B * b = A * a) :
    a / b = 3 * A / 5 ∧ 3 * A / 5 = 12 * B / A ∧ A ^ 2 = 20 * B := by
  have hsq : A ^ 2 = 20 * B := generalKdV_sq_eq_twenty_mul hb h1 h2
  refine ⟨?_, ?_, hsq⟩
  · rw [div_eq_div_iff hb (by norm_num)]
    linarith
  · rw [div_eq_div_iff (by norm_num) hA]
    calc 3 * A * A = 3 * A ^ 2 := by ring
      _ = 3 * (20 * B) := by rw [hsq]
      _ = 12 * B * 5 := by ring

/-- At `a = -6` and `b = -1`, the compatibility system `5a = 3Ab` and `12Bb = Aa` holds if and
only if `A = 10` and `B = 5` (`main.tex:303–305`). -/
theorem generalKdV_params_neg_six_neg_one_iff (A B : ℝ) :
    (5 * (-6 : ℝ) = 3 * A * (-1) ∧ 12 * B * (-1) = A * (-6)) ↔ A = 10 ∧ B = 5 := by
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; norm_num

/-- Conservation of `∫₀ᵀ (u_{xx}² - 10 u u_x² + 5 u⁴) dx` along periodic `C⁴` solutions of
`u_t + 6 u u_x + u_{xxx} = 0`, i.e., `IsGeneralKdVSol (-6) (-1) I u` (`main.tex:303–312`). -/
theorem generalKdVM_neg_six_neg_one_conserved {I : Set ℝ} (hI : IsOpen I)
    (hI_conn : IsPreconnected I) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 4 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsGeneralKdVSol (-6) (-1) I u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    generalKdVM 10 5 T (u t₁) = generalKdVM 10 5 T (u t₂) := by
  have hp := (generalKdV_params_neg_six_neg_one_iff 10 5).mpr ⟨rfl, rfl⟩
  exact generalKdVM_conserved hI hI_conn hp.1 hp.2 hu hper hsol ht₁ ht₂

/-! ### Section 5: Smooth non-constant periodic traveling-wave solution witnesses -/

/-- For every nonzero dispersion parameter `b ≠ 0` and nonlinearity parameter `a : ℝ`, the general
KdV equation `u_t - a u u_x - b u_{xxx} = 0` admits a smooth (`C^∞`) spatially `T`-periodic
(`T > 0`) global-in-time solution whose initial profile is non-constant. -/
theorem exists_nontrivial_periodic_generalKdVSol {a b : ℝ} (hb : b ≠ 0) :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Periodic (u t) T) ∧
      IsGeneralKdVSol a b Set.univ u ∧
      ∃ x₁ x₂, u 0 x₁ ≠ u 0 x₂ := by
  let G : ℝ × ℝ → ℝ := fun p ↦ -p.1 - (a / (2 * b)) * p.1 ^ 2
  have hG : ContDiff ℝ ⊤ G :=
    contDiff_fst.neg.sub (contDiff_const.mul (contDiff_fst.pow 2))
  have hGderiv : HasDerivAt (fun w ↦ G (w, 0)) (-1) 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).neg.sub
      (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul (a / (2 * b)))).congr_deriv ?_
    norm_num
  obtain ⟨T, hT, w, hw_an, hw_per, hw_ode, -, y₁, y₂, hw_ne⟩ :=
    exists_periodic_secondOrderEvenODE hG (by simp [G]) (fun _ _ ↦ rfl) hGderiv zero_lt_one
  have hw_inf : ContDiff ℝ ∞ w := hw_an.of_le le_top
  have hw3 : ContDiff ℝ 3 w := hw_an.of_le le_top
  have hw_it3 : ∀ y, b * iteratedDeriv 3 w y = -b * deriv w y - a * w y * deriv w y := fun y ↦ by
    have hfun : iteratedDeriv 2 w = fun z ↦ -w z - (a / (2 * b)) * w z ^ 2 := funext hw_ode
    have hd : HasDerivAt (fun z ↦ -w z - (a / (2 * b)) * w z ^ 2)
        (-deriv w y - (a / b) * w y * deriv w y) y := by
      have hd0 := hasDerivAt_self_of_contDiff hw3 (by norm_num) y
      refine (hd0.neg.sub ((hd0.fun_pow 2).const_mul (a / (2 * b)))).congr_deriv ?_
      simp only [Nat.cast_ofNat]; field_simp [hb]; ring
    rw [iteratedDeriv_succ, hfun, hd.deriv]
    field_simp [hb]
  let u : ℝ → ℝ → ℝ := fun t x ↦ w (x - b * t)
  refine ⟨T, hT, u, hw_inf.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst)),
    fun t x ↦ ?_, ?_, y₁, y₂, by simpa [u] using hw_ne⟩
  · change w ((x + T) - b * t) = w (x - b * t)
    have hshift : (x + T) - b * t = (x - b * t) + T := by ring
    rw [hshift, hw_per]
  · rw [isGeneralKdVSol_def]
    intro t _ x
    set y := x - b * t
    have hinner : HasDerivAt (fun s ↦ x - b * s) (-b) t := by
      simpa using ((hasDerivAt_id t).const_mul b).const_sub x
    have h_ut : deriv (fun s ↦ u s x) t = -b * deriv w y :=
      (((hasDerivAt_self_of_contDiff hw3 (by norm_num) y).comp t hinner).congr_deriv
        (by ring)).deriv
    have h_ux : deriv (u t) x = deriv w y := by
      simpa only [u, y] using deriv_comp_sub_const w (b * t) x
    have h_uxxx : iteratedDeriv 3 (u t) x = iteratedDeriv 3 w y := by
      simpa only [u, y] using congr_fun (iteratedDeriv_comp_sub_const 3 w (b * t)) x
    rw [h_ut, h_ux, h_uxxx]
    have h_ode := hw_it3 y
    change -b * deriv w y - a * w y * deriv w y - b * iteratedDeriv 3 w y = 0
    linarith

/-- Existence of a smooth (`C^∞`) spatially periodic (`T > 0`) global-in-time non-constant
solution of the KdV equation `u_t - 4 u u_x - 2 u_{xxx} = 0` (`\eqref{eq1.2}`). -/
theorem exists_nontrivial_periodic_kdvSol :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Periodic (u t) T) ∧
      IsKdVSol Set.univ u ∧
      ∃ x₁ x₂, u 0 x₁ ≠ u 0 x₂ := by
  obtain ⟨T, hT, u, hu_cd, hu_per, hu_sol, hx⟩ :=
    exists_nontrivial_periodic_generalKdVSol (a := 4) (b := 2) (by norm_num)
  exact ⟨T, hT, u, hu_cd, hu_per, (isGeneralKdVSol_four_two_iff Set.univ u).mp hu_sol, hx⟩

/-- Existence of a smooth (`C^∞`) spatially periodic (`T > 0`) global-in-time non-constant
solution of `u_t + 6 u u_x + u_{xxx} = 0`, i.e., `IsGeneralKdVSol (-6) (-1) Set.univ u`
(`main.tex:307`). -/
theorem exists_nontrivial_periodic_generalKdVSol_neg_six_neg_one :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Periodic (u t) T) ∧
      IsGeneralKdVSol (-6) (-1) Set.univ u ∧
      ∃ x₁ x₂, u 0 x₁ ≠ u 0 x₂ :=
  exists_nontrivial_periodic_generalKdVSol (a := -6) (b := -1) (by norm_num)

end Papers.arxiv_2301_00990

end
