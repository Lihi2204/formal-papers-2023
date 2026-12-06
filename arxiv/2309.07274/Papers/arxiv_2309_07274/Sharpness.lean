module

/-
Source paper attribution (adapted work):
- Author: Sullivan Francis MacDonald
- Title: "Regularity of Singular Solutions to p-Poisson Equations"
- Source: arXiv:2309.07274 (v1), https://arxiv.org/abs/2309.07274
- Copyright © 2023 Sullivan Francis MacDonald. Licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: the source work is licensed without warranties (CC BY 4.0, Section 5).
- Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from the source
  preprint; no endorsement by the original author or licensor is implied.
-/

public import Papers.arxiv_2309_07274.Preliminaries

import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Sobolev.W1p.ClosedOperator

/-!
# Sharpness of `L^r` Regularity for Singular Solutions to `p`-Poisson Equations

This module formalizes Section 5 (Sharpness) and the sharpness half of the main regularity theorem
of Sullivan Francis MacDonald, *Regularity of Singular Solutions to `p`-Poisson Equations*
(`arXiv:2309.07274v1`).

On `B(0, 1) ⊆ ℝ^n` with `1 < p`, `1 ≤ q < n / p`, and `ε > 0`, we construct the radial source
`f(x) = -‖x‖^{ℓ - n / q}` (`sharpnessSource`), singular radial profile `u(x) = A (‖x‖^α - 1)`
(`sharpnessProfile`), and radial vector field `∇u(x)` (`sharpnessGrad`) calibrated by `ℓ = ε (n /
q - p)^2 / ((p - 1) n + ε (n / q - p))` (`sharpnessShift`):

1. **Polar integrability, blowup, and distributional `p`-Poisson identity:** `f ∈ L^q(B(0, 1))`
   with `∫_{B(0, 1)} |f|^q dx = n ω_n / (ℓ q)`, `u ∉ L^{(p - 1) q n / (n - p q) + ε}(B(0, 1))`,
   and `∫_{B(0, 1)} ⟪J_p(∇u), ∇φ⟫ dx = ∫_{B(0, 1)} f φ dx` for all `φ ∈ 𝓓(B(0, 1), ℝ)`.
2. **Exact `W^{1,p}_0(B(0, 1))` threshold and collar-truncation lifting:** `∇u ∈ L^p(B(0, 1))`
   holds iff `n p / (n - p) < (p - 1) q n / (n - p q) + ε` (`memLp_sharpnessGrad_iff`), above
   which collar truncations lift via `radialW1p0OfLipschitz` and `isClosed_weakGradientPMap` to a
   weak `p`-Poisson solution `u ∈ W^{1,p}_0(B(0, 1))` (`exists_sharpnessSol_w1p0`), proving
   sharpness for `r > max (n p / (n - p)) ((p - 1) q n / (n - p q))`
   (`exists_unitBall_weakSol_not_memLp_of_lt`) and for `r > (p - 1) q n / (n - p q)` whenever `n p
   / (n p - n + p) ≤ q < n / p` (`exists_unitBall_weakSol_not_memLp`).
3. **Sobolev obstruction and `ℝ^3` benchmarks:** Every `u ∈ W^{1,p}_0(Ω)` on bounded `Ω` (`1 ≤ p <
   dim E`) lies in `L^r(Ω)` for `r ≤ n p / (n - p)` (`memLp_value_of_le_sobolevConjugateExp`,
   `not_exists_weakSol_not_memLp_of_le_sobolevConjugateExp`), illustrated at `n = 3, p = 2, q = 11
   / 10, r = 5` (`counterexample_unitBallR3_subdual_sharpness`) and `n = 3, p = 2, q = 5 / 4, r =
   13` (`witness_unitBallR3_superSobolev_singular_sol`).

## Main declarations
* `Papers.«arxiv-2309.07274».euclideanUnitBall`, `Papers.«arxiv-2309.07274».sharpnessShift`,
  `Papers.«arxiv-2309.07274».sharpnessExp`, `Papers.«arxiv-2309.07274».sharpnessCoeff`,
  `Papers.«arxiv-2309.07274».critExponent_with_shift_eq`,
  `Papers.«arxiv-2309.07274».sharpnessExp_eq_neg_div`,
  `Papers.«arxiv-2309.07274».sharpnessCoeff_mul_sharpnessExp`.
* `Papers.«arxiv-2309.07274».sharpnessSource`, `Papers.«arxiv-2309.07274».sharpnessProfile`,
  `Papers.«arxiv-2309.07274».sharpnessProfile_eq_zero_of_mem_sphere`,
  `Papers.«arxiv-2309.07274».sharpnessGrad`.
* `Papers.«arxiv-2309.07274».memLp_sharpnessSource`,
  `Papers.«arxiv-2309.07274».integral_abs_sharpnessSource_rpow`,
  `Papers.«arxiv-2309.07274».not_memLp_sharpnessProfile`,
  `Papers.«arxiv-2309.07274».integrableOn_pLaplaceVec_sharpnessGrad`,
  `Papers.«arxiv-2309.07274».integral_pLaplaceVec_sharpnessGrad_eq`.
* `Papers.«arxiv-2309.07274».memLp_sharpnessGrad_iff`,
  `Papers.«arxiv-2309.07274».exists_sharpnessSol_w1p0`,
  `Papers.«arxiv-2309.07274».exists_unitBall_weakSol_not_memLp_of_lt`,
  `Papers.«arxiv-2309.07274».exists_unitBall_weakSol_not_memLp`.
* `Papers.«arxiv-2309.07274».memLp_value_of_le_sobolevConjugateExp`,
  `Papers.«arxiv-2309.07274».not_exists_weakSol_not_memLp_of_le_sobolevConjugateExp`,
  `Papers.«arxiv-2309.07274».counterexample_unitBallR3_subdual_sharpness`,
  `Papers.«arxiv-2309.07274».witness_unitBallR3_superSobolev_singular_sol`.

## Source correspondence
* `arXiv.tex`, Section 1 & Section 5 (`arXiv:2309.07274v1`):
  * Line 252 (`Ω = B(0, 1) ⊆ ℝ^n`): `Papers.«arxiv-2309.07274».euclideanUnitBall`.
  * Line 260 (`ℓ`, `f(x) = -|x|^{ℓ - n / q}`): `Papers.«arxiv-2309.07274».sharpnessShift`,
    `Papers.«arxiv-2309.07274».sharpnessShift_pos`, `Papers.«arxiv-2309.07274».sharpnessSource`.
  * Lines 261–264 (`∫_{B(0, 1)} |f|^q dx`, `f ∈ L^q(B(0, 1))`):
    `Papers.«arxiv-2309.07274».integral_abs_sharpnessSource_rpow`,
    `Papers.«arxiv-2309.07274».memLp_sharpnessSource`.
  * Lines 265–269 (`u(x)`, vanishing on `S^{n - 1}`, and `p`-Poisson equation):
    `Papers.«arxiv-2309.07274».sharpnessExp`, `Papers.«arxiv-2309.07274».sharpnessCoeff`,
    `Papers.«arxiv-2309.07274».sharpnessProfile`,
    `Papers.«arxiv-2309.07274».sharpnessProfile_eq_zero_of_mem_sphere`,
    `Papers.«arxiv-2309.07274».sharpnessGrad`,
    `Papers.«arxiv-2309.07274».integral_pLaplaceVec_sharpnessGrad_eq`.
  * Line 273 (`(p - 1) q n / (n - p q - ℓ q) = (p - 1) q n / (n - p q) + ε`):
    `Papers.«arxiv-2309.07274».critExponent_with_shift_eq`.
  * Lemma 3, Eq. (8) (lines 251–256, 275–280), and Theorem 1 (line 68):
    `Papers.«arxiv-2309.07274».not_memLp_sharpnessProfile`,
    `Papers.«arxiv-2309.07274».memLp_sharpnessGrad_iff`,
    `Papers.«arxiv-2309.07274».exists_sharpnessSol_w1p0`,
    `Papers.«arxiv-2309.07274».exists_unitBall_weakSol_not_memLp_of_lt`,
    `Papers.«arxiv-2309.07274».exists_unitBall_weakSol_not_memLp`.
-/

public noncomputable section

open Filter MeasureTheory Metric Module PaperLib.MeasureTheory Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2309_07274

/-! ### 1. Euclidean unit ball and radial sharpness parameters -/
section Parameters
/-- The open Euclidean unit ball `B(0, 1) ⊆ ℝ^n` as an element of `Opens`. -/
@[nolint defsWithUnderscore]
def euclideanUnitBall (n : ℕ) : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1, isOpen_ball⟩
/-- Definitional unfolding of `euclideanUnitBall n`. -/
theorem euclideanUnitBall_def (n : ℕ) : euclideanUnitBall n = ⟨ball 0 1, isOpen_ball⟩ := by rfl
/-- Coercion of `euclideanUnitBall n` to a set is `Metric.ball 0 1`. -/
@[simp, grind =] theorem coe_euclideanUnitBall (n : ℕ) :
    (euclideanUnitBall n : Set (EuclideanSpace ℝ (Fin n))) = ball 0 1 := by rfl
/-- Boundedness of `euclideanUnitBall n`. -/
theorem isBounded_euclideanUnitBall (n : ℕ) :
    Bornology.IsBounded (euclideanUnitBall n : Set (EuclideanSpace ℝ (Fin n))) := isBounded_ball
/-- Nonemptiness of `euclideanUnitBall n`. -/
theorem nonempty_euclideanUnitBall (n : ℕ) :
    (euclideanUnitBall n : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
  nonempty_ball.mpr zero_lt_one
/-- The positive radial exponent shift `ℓ = ε (n / q - p)^2 / ((p - 1) n + ε (n / q - p))`. -/
@[nolint defsWithUnderscore]
def sharpnessShift (n : ℕ) (p q ε : ℝ) : ℝ :=
  ε * ((n : ℝ) / q - p) ^ 2 / ((p - 1) * (n : ℝ) + ε * ((n : ℝ) / q - p))
/-- Definitional formula for `sharpnessShift n p q ε`. -/
theorem sharpnessShift_def (n : ℕ) (p q ε : ℝ) : sharpnessShift n p q ε =
      ε * ((n : ℝ) / q - p) ^ 2 / ((p - 1) * (n : ℝ) + ε * ((n : ℝ) / q - p)) := by rfl
private lemma subcritical_param_bounds {n : ℕ} {p q : ℝ} (hp1 : 1 < p) (hq0 : 0 < q)
    (hqn : q < (n : ℝ) / p) :
    0 < p ∧ p * q < (n : ℝ) ∧ 0 < (n : ℝ) ∧ 0 < n ∧ 0 < (n : ℝ) / q - p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpq : p * q < (n : ℝ) := by linarith [(lt_div_iff₀ hp0).mp hqn]
  have hn0 : (0 : ℝ) < (n : ℝ) := (mul_pos hp0 hq0).trans hpq
  exact ⟨hp0, hpq, hn0, Nat.cast_pos.mp hn0, sub_pos.mpr ((lt_div_iff₀ hq0).mpr hpq)⟩
private lemma sharpnessShift_denom_pos {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq0 : 0 < q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) : 0 < (p - 1) * (n : ℝ) + ε * ((n : ℝ) / q - p) := by
  obtain ⟨-, -, hn0, -, hsub⟩ := subcritical_param_bounds hp1 hq0 hqn
  exact add_pos (mul_pos (sub_pos.mpr hp1) hn0) (mul_pos hε hsub)
private lemma sub_sharpnessShift_mul_eq {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq0 : 0 < q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) : (n : ℝ) - p * q - sharpnessShift n p q ε * q =
      ((n : ℝ) - p * q) * (p - 1) * (n : ℝ) / ((p - 1) * (n : ℝ) + ε * ((n : ℝ) / q - p)) := by
  set D : ℝ := (p - 1) * (n : ℝ) + ε * ((n : ℝ) / q - p)
  have hD : D ≠ 0 := (sharpnessShift_denom_pos hp1 hq0 hqn hε).ne'; rw [sharpnessShift_def]
  change (n : ℝ) - p * q - ε * ((n : ℝ) / q - p) ^ 2 / D * q =
    ((n : ℝ) - p * q) * (p - 1) * (n : ℝ) / D
  rw [eq_div_iff hD, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hD]
  dsimp only [D]; field_simp [hq0.ne']; ring
/-- Positivity of `sharpnessShift n p q ε` for `1 < p`, `0 < q < n / p`, and `0 < ε`. -/
theorem sharpnessShift_pos {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq0 : 0 < q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) : 0 < sharpnessShift n p q ε := by
  obtain ⟨-, -, -, -, hsub⟩ := subcritical_param_bounds hp1 hq0 hqn
  exact div_pos (mul_pos hε (sq_pos_of_pos hsub)) (sharpnessShift_denom_pos hp1 hq0 hqn hε)
/-- Positivity of `n - p * q - sharpnessShift n p q ε * q` for `1 < p`, `0 < q < n / p`, `0 < ε`. -/
theorem sub_sharpnessShift_mul_pos {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq0 : 0 < q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) : 0 < (n : ℝ) - p * q - sharpnessShift n p q ε * q := by
  obtain ⟨-, hpq, hn0, -, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  rw [sub_sharpnessShift_mul_eq hp1 hq0 hqn hε]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hp1)) hn0)
    (sharpnessShift_denom_pos hp1 hq0 hqn hε)
/-- Calibration identity `(p - 1) q n / (n - p q - ℓ q) = pPoissonCritExponent n p q + ε`. -/
theorem critExponent_with_shift_eq {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq0 : 0 < q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) :
    (p - 1) * q * (n : ℝ) / ((n : ℝ) - p * q - sharpnessShift n p q ε * q) =
      pPoissonCritExponent n p q + ε := by
  obtain ⟨-, hpq, hn0, -, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  have hden := (sharpnessShift_denom_pos hp1 hq0 hqn hε).ne'
  rw [sub_sharpnessShift_mul_eq hp1 hq0 hqn hε, pPoissonCritExponent_def]
  field_simp [hq0.ne', hn0.ne', (sub_pos.mpr hp1).ne', (sub_pos.mpr hpq).ne', hden]
/-- The negative radial power exponent `α = (p q - n + ℓ q) / ((p - 1) q)`. -/
@[nolint defsWithUnderscore]
def sharpnessExp (n : ℕ) (p q ε : ℝ) : ℝ :=
  (p * q - (n : ℝ) + sharpnessShift n p q ε * q) / ((p - 1) * q)
/-- Definitional formula for `sharpnessExp n p q ε`. -/
theorem sharpnessExp_def (n : ℕ) (p q ε : ℝ) :
    sharpnessExp n p q ε = (p * q - (n : ℝ) + sharpnessShift n p q ε * q) / ((p - 1) * q) := by rfl
/-- Representation `sharpnessExp n p q ε = -n / (pPoissonCritExponent n p q + ε)`. -/
theorem sharpnessExp_eq_neg_div {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq0 : 0 < q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) :
    sharpnessExp n p q ε = -(n : ℝ) / (pPoissonCritExponent n p q + ε) := by
  obtain ⟨-, -, hn0, -, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  have hsub_ne := (sub_sharpnessShift_mul_pos hp1 hq0 hqn hε).ne'
  rw [← critExponent_with_shift_eq hp1 hq0 hqn hε, sharpnessExp_def]
  field_simp [(sub_pos.mpr hp1).ne', hq0.ne', hn0.ne', hsub_ne]; ring
/-- Negativity of `sharpnessExp n p q ε` for `1 < p`, `0 < q < n / p`, and `0 < ε`. -/
theorem sharpnessExp_neg {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq0 : 0 < q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) : sharpnessExp n p q ε < 0 := by
  obtain ⟨-, -, hn0, -, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  rw [sharpnessExp_eq_neg_div hp1 hq0 hqn hε]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hn0)
    (add_pos (pPoissonCritExponent_pos hp1 hq0 hqn) hε)
/-- The amplitude coefficient normalizing `sharpnessProfile` to solve the `p`-Poisson problem. -/
@[nolint defsWithUnderscore]
def sharpnessCoeff (n : ℕ) (p q ε : ℝ) : ℝ :=
  (p - 1) * q ^ (p / (p - 1)) /
    (((n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q) ^ (1 / (p - 1)) *
      (p * q - (n : ℝ) + sharpnessShift n p q ε * q))
/-- Definitional formula for `sharpnessCoeff n p q ε`. -/
theorem sharpnessCoeff_def (n : ℕ) (p q ε : ℝ) :
    sharpnessCoeff n p q ε = (p - 1) * q ^ (p / (p - 1)) /
        (((n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q) ^ (1 / (p - 1)) *
          (p * q - (n : ℝ) + sharpnessShift n p q ε * q)) := by rfl
private lemma radial_flux_denom_pos {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) :
    0 < (n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨-, -, hn0, -, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  have h1 : 0 ≤ (n : ℝ) * q - (n : ℝ) := by
    rw [show (n : ℝ) * q - (n : ℝ) = (n : ℝ) * (q - 1) by ring]
    exact mul_nonneg hn0.le (sub_nonneg.mpr hq1)
  exact add_pos_of_nonneg_of_pos h1 (mul_pos (sharpnessShift_pos hp1 hq0 hqn hε) hq0)
private lemma lt_nat_of_one_le_lt_div {n : ℕ} {p q : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) : p < (n : ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  exact (le_mul_of_one_le_left hp0.le hq1).trans_lt ((lt_div_iff₀ hp0).mp hqn)
/-- Negativity of `sharpnessCoeff n p q ε` for `1 < p`, `1 ≤ q < n / p`, and `0 < ε`. -/
theorem sharpnessCoeff_neg {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) : sharpnessCoeff n p q ε < 0 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1; have hM := radial_flux_denom_pos hp1 hq1 hqn hε
  have hneg : p * q - (n : ℝ) + sharpnessShift n p q ε * q < 0 := by
    linarith [sub_sharpnessShift_mul_pos hp1 hq0 hqn hε]
  rw [sharpnessCoeff_def]
  exact div_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hp1) (Real.rpow_pos_of_pos hq0 _))
    (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hM _) hneg)
/-- Product identity `sharpnessCoeff * sharpnessExp = (q / (n q - n + ℓ q)) ^ (1 / (p - 1))`. -/
theorem sharpnessCoeff_mul_sharpnessExp {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) : sharpnessCoeff n p q ε * sharpnessExp n p q ε =
      (q / ((n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q)) ^ (1 / (p - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1; have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
  set M : ℝ := (n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q
  set S : ℝ := p * q - (n : ℝ) + sharpnessShift n p q ε * q
  have hM : 0 < M := radial_flux_denom_pos hp1 hq1 hqn hε
  have hMp : 0 < M ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hM _
  have hS_ne : S ≠ 0 := by dsimp only [S]; linarith [sub_sharpnessShift_mul_pos hp1 hq0 hqn hε]
  have hq_pow : q ^ (p / (p - 1)) = q ^ (1 / (p - 1)) * q := by
    rw [← Real.rpow_add_one hq0.ne']; congr 1; field_simp [hp1_ne]; ring
  rw [sharpnessCoeff_def, sharpnessExp_def, Real.div_rpow hq0.le hM.le]
  change (p - 1) * q ^ (p / (p - 1)) / (M ^ (1 / (p - 1)) * S) * (S / ((p - 1) * q)) =
    q ^ (1 / (p - 1)) / M ^ (1 / (p - 1))
  rw [hq_pow]; field_simp [hp1_ne, hq0.ne', hMp.ne', hS_ne]
end Parameters

/-! ### 2. Explicit radial source, singular profile, and formal gradient -/
section RadialFunctions
/-- The radial source function `f(x) = -‖x‖ ^ (sharpnessShift n p q ε - n / q)` on `ℝ^n`. -/
@[nolint defsWithUnderscore]
def sharpnessSource (n : ℕ) (p q ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -‖x‖ ^ (sharpnessShift n p q ε - (n : ℝ) / q)
/-- Definitional formula for `sharpnessSource n p q ε x`. -/
theorem sharpnessSource_def (n : ℕ) (p q ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sharpnessSource n p q ε x = -‖x‖ ^ (sharpnessShift n p q ε - (n : ℝ) / q) := by rfl
/-- The singular radial profile `u(x) = sharpnessCoeff * (‖x‖ ^ sharpnessExp - 1)` (`0` at `0`). -/
@[nolint defsWithUnderscore]
def sharpnessProfile (n : ℕ) (p q ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0 else sharpnessCoeff n p q ε * (‖x‖ ^ sharpnessExp n p q ε - 1)
/-- Definitional formula for `sharpnessProfile n p q ε x`. -/
theorem sharpnessProfile_def (n : ℕ) (p q ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sharpnessProfile n p q ε x =
      if x = 0 then 0 else sharpnessCoeff n p q ε * (‖x‖ ^ sharpnessExp n p q ε - 1) := by rfl
/-- Vanishing of `sharpnessProfile n p q ε` on the unit sphere `sphere 0 1 ⊆ ℝ^n`. -/
theorem sharpnessProfile_eq_zero_of_mem_sphere {n : ℕ} {p q ε : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sharpnessProfile n p q ε x = 0 := by
  have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hnorm
  simp only [sharpnessProfile_def, hx0, ↓reduceIte, hnorm, Real.one_rpow, sub_self, mul_zero]
/-- The formal radial gradient of `sharpnessProfile` on `ℝ^n` (`0` at `0`). -/
@[nolint defsWithUnderscore]
def sharpnessGrad (n : ℕ) (p q ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if x = 0 then 0
  else ((sharpnessCoeff n p q ε * sharpnessExp n p q ε) * ‖x‖ ^ (sharpnessExp n p q ε - 2)) • x
/-- Definitional formula for `sharpnessGrad n p q ε x`. -/
theorem sharpnessGrad_def (n : ℕ) (p q ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sharpnessGrad n p q ε x = if x = 0 then 0
      else ((sharpnessCoeff n p q ε * sharpnessExp n p q ε) *
        ‖x‖ ^ (sharpnessExp n p q ε - 2)) • x := by rfl
end RadialFunctions

/-! ### 3. Polar integrability, critical-plus-`ε` blowup, and distributional `p`-Poisson identity -/
section PolarAndDistributional
private lemma ae_ne_zero_unitBall {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1), x ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
private lemma integrableOn_ball_norm_rpow_iff {n : ℕ} (hn : 0 < n) (s : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ s) (ball 0 1) volume ↔ -(n : ℝ) < s := by
  rw [integrableOn_fun_norm_ball_iff hn 1 (fun r : ℝ ↦ r ^ s),
    ← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
  have hcongr : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * r ^ s) (Ioo 0 1) volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 + s)) (Ioo 0 1) volume :=
    integrableOn_congr_fun (fun r hr ↦ by
      rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr.1, Nat.cast_sub hn, Nat.cast_one])
      measurableSet_Ioo
  rw [hcongr, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma measurable_sharpnessSource (n : ℕ) (p q ε : ℝ) :
    Measurable (sharpnessSource n p q ε) := (measurable_norm.pow_const _).neg
private lemma measurable_sharpnessGrad (n : ℕ) (p q ε : ℝ) : Measurable (sharpnessGrad n p q ε) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_const.mul (measurable_norm.pow_const _)).smul measurable_id)
private lemma abs_sharpnessSource_rpow_ae {n : ℕ} (hn : 0 < n) {p q ε : ℝ} (hq0 : 0 < q) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦ |sharpnessSource n p q ε x| ^ q)
      =ᵐ[volume.restrict (ball 0 1)] fun x ↦ ‖x‖ ^ (sharpnessShift n p q ε * q - (n : ℝ)) := by
  filter_upwards [ae_ne_zero_unitBall hn] with x hx0
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  rw [sharpnessSource_def, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hnx _),
    ← Real.rpow_mul hnx.le]
  congr 1; field_simp [hq0.ne']
/-- Exact polar evaluation `∫_{B(0, 1)} |sharpnessSource x| ^ q dx = n * ω_n / (ℓ * q)`. -/
theorem integral_abs_sharpnessSource_rpow {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq0 : 0 < q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) : ∫ x in ball 0 1, |sharpnessSource n p q ε x| ^ q =
      (n : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal /
        (sharpnessShift n p q ε * q) := by
  obtain ⟨-, -, -, hn, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  set ℓ : ℝ := sharpnessShift n p q ε
  have hℓq : 0 < ℓ * q := mul_pos (sharpnessShift_pos hp1 hq0 hqn hε) hq0
  have hrad : ∀ r ∈ Ioc (0 : ℝ) 1,
      r ^ (n - 1) * r ^ (ℓ * q - (n : ℝ)) = r ^ (ℓ * q - 1) := fun r hr ↦ by
    rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr.1, Nat.cast_sub hn, Nat.cast_one]
    congr 1; ring
  rw [integral_congr_ae (abs_sharpnessSource_rpow_ae hn hq0),
    setIntegral_fun_norm_ball hn 1 (fun r ↦ r ^ (ℓ * q - (n : ℝ))),
    setIntegral_congr_fun measurableSet_Ioc hrad, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < ℓ * q - 1))]
  have h1 : ℓ * q - 1 + 1 = ℓ * q := by ring
  rw [h1, Real.zero_rpow hℓq.ne', Real.one_rpow, sub_zero]; ring
/-- Membership `sharpnessSource n p q ε ∈ L^q(B(0, 1))` for `1 < p`, `0 < q < n / p`, `0 < ε`. -/
theorem memLp_sharpnessSource {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq0 : 0 < q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) :
    MemLp (sharpnessSource n p q ε) (ENNReal.ofReal q) (volume.restrict (euclideanUnitBall n)) := by
  obtain ⟨-, -, -, hn, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  have hℓq : 0 < sharpnessShift n p q ε * q := mul_pos (sharpnessShift_pos hp1 hq0 hqn hε) hq0
  rw [coe_euclideanUnitBall,
    ← integrable_norm_rpow_iff (measurable_sharpnessSource n p q ε).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le]
  exact ((integrableOn_ball_norm_rpow_iff hn _).mpr (by linarith)).congr
    ((abs_sharpnessSource_rpow_ae hn hq0).symm.trans (Eventually.of_forall fun _ ↦ by simp))
/-- Critical-plus-`ε` blowup: `sharpnessProfile n p q ε ∉ L^{pPoissonCritExponent + ε}(B(0, 1))`. -/
theorem not_memLp_sharpnessProfile {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) :
    ¬ MemLp (sharpnessProfile n p q ε) (ENNReal.ofReal (pPoissonCritExponent n p q + ε))
      (volume.restrict (euclideanUnitBall n)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨-, -, -, hn, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  set γ : ℝ := pPoissonCritExponent n p q + ε; set A : ℝ := sharpnessCoeff n p q ε
  set α : ℝ := sharpnessExp n p q ε
  have hγ : 0 < γ := add_pos (pPoissonCritExponent_pos hp1 hq0 hqn) hε
  have hA_ne : A ≠ 0 := (sharpnessCoeff_neg hp1 hq1 hqn hε).ne
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  intro hmem; rw [coe_euclideanUnitBall] at hmem
  have hrpow_mem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) (ENNReal.ofReal γ)
      (volume.restrict (ball 0 1)) := by
    refine ((hmem.add (memLp_const A)).const_smul A⁻¹).ae_eq ?_
    filter_upwards [ae_ne_zero_unitBall hn] with x hx0
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, sharpnessProfile_def, hx0, ↓reduceIte]
    dsimp only [A, α] at hA_ne ⊢; field_simp [hA_ne]; ring
  have hint := hrpow_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hγ).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hγ.le] at hint
  have hint_neg_n : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (-(n : ℝ)))
      (ball 0 1) volume := hint.congr (by
    filter_upwards [ae_ne_zero_unitBall hn] with x hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hmul : α * γ = -(n : ℝ) := by
      dsimp only [α, γ]; rw [sharpnessExp_eq_neg_div hp1 hq0 hqn hε, div_mul_cancel₀ _ hγ.ne']
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), ← Real.rpow_mul hnx.le, hmul])
  exact lt_irrefl (-(n : ℝ)) ((integrableOn_ball_norm_rpow_iff hn (-(n : ℝ))).mp hint_neg_n)
private lemma pLaplaceVec_sharpnessGrad_eq_of_ne_zero {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p)
    (hq1 : 1 ≤ q) (hqn : q < (n : ℝ) / p) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0) : pLaplaceVec p (sharpnessGrad n p q ε x) =
      ((q / ((n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q)) *
        ‖x‖ ^ (sharpnessShift n p q ε - (n : ℝ) / q)) • x := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1; have hp1_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set M : ℝ := (n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q
  have hM : 0 < M := radial_flux_denom_pos hp1 hq1 hqn hε
  set c : ℝ := sharpnessCoeff n p q ε * sharpnessExp n p q ε
  have hc_eq : c = (q / M) ^ (1 / (p - 1)) := sharpnessCoeff_mul_sharpnessExp hp1 hq1 hqn hε
  have hc_pos : 0 < c := by rw [hc_eq]; exact Real.rpow_pos_of_pos (div_pos hq0 hM) _
  have hc_pow : c ^ (p - 1) = q / M := by
    rw [hc_eq, ← Real.rpow_mul (div_pos hq0 hM).le, one_div_mul_cancel hp1_sub.ne', Real.rpow_one]
  set α : ℝ := sharpnessExp n p q ε
  have hexp : (α - 2) * (p - 1) + (p - 2) = sharpnessShift n p q ε - (n : ℝ) / q := by
    dsimp only [α]; rw [sharpnessExp_def]; field_simp [hp1_sub.ne', hq0.ne']; ring
  simp only [sharpnessGrad_def, hx0, ↓reduceIte]
  change pLaplaceVec p ((c * ‖x‖ ^ (α - 2)) • x) = _
  rw [pLaplaceVec_smul_of_nonneg hp1 (mul_nonneg hc_pos.le (Real.rpow_nonneg hnx.le _)) x,
    pLaplaceVec_def, smul_smul, Real.mul_rpow hc_pos.le (Real.rpow_nonneg hnx.le _), hc_pow,
    ← Real.rpow_mul hnx.le, mul_assoc, ← Real.rpow_add hnx, hexp]
/-- Integrability `pLaplaceVec p ∘ sharpnessGrad n p q ε ∈ L^1(B(0, 1); ℝ^n)` for all `1 < p`,
`1 ≤ q < n / p`, and `0 < ε`. -/
theorem integrableOn_pLaplaceVec_sharpnessGrad {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) :
    IntegrableOn (fun x ↦ pLaplaceVec p (sharpnessGrad n p q ε x))
      (euclideanUnitBall n) volume := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨-, -, hn0, hn, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  have hℓ : 0 < sharpnessShift n p q ε := sharpnessShift_pos hp1 hq0 hqn hε
  set M : ℝ := (n : ℝ) * q - (n : ℝ) + sharpnessShift n p q ε * q
  have hM : 0 < M := radial_flux_denom_pos hp1 hq1 hqn hε
  have hs : -(n : ℝ) < sharpnessShift n p q ε - (n : ℝ) / q + 1 := by
    linarith [div_le_self hn0.le hq1]
  have hdom := ((integrableOn_ball_norm_rpow_iff hn _).mpr hs).const_mul (q / M)
  have hmeas := (continuous_pLaplaceVec hp1).measurable.comp (measurable_sharpnessGrad n p q ε)
  rw [coe_euclideanUnitBall]; refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_unitBall hn] with x hx0
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  rw [pLaplaceVec_sharpnessGrad_eq_of_ne_zero hp1 hq1 hqn hε hx0, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (div_pos hq0 hM).le (Real.rpow_nonneg hnx.le _)),
    mul_assoc, ← Real.rpow_add_one hnx.ne']
private lemma setIntegral_ball_eq_toSphere_Ioc {n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_intOn : IntegrableOn F (ball 0 1) volume)
    (hF_out : ∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) 1, F x = 0) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, F x =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in Ioc (0 : ℝ) 1, r ^ (n - 1) * F (r • (θ : EuclideanSpace ℝ (Fin n))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hF_ind : (ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator F = F :=
    indicator_eq_self.mpr fun x hx ↦ by_contra fun hnot ↦ hx (hF_out x hnot)
  have hF_int : Integrable F volume := hF_ind ▸ hF_intOn.integrable_indicator measurableSet_ball
  rw [← MeasureTheory.integral_indicator measurableSet_ball, hF_ind,
    integral_eq_integral_toSphere_Ioi hn hF_int]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_); dsimp only
  have hθ : ‖(θ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hind : ∀ r ∈ Ioi (0 : ℝ), r ^ (n - 1) * F (r • (θ : EuclideanSpace ℝ (Fin n))) =
      (Ioc 0 1).indicator
        (fun t ↦ t ^ (n - 1) * F (t • (θ : EuclideanSpace ℝ (Fin n)))) r := fun r hr ↦ by
    by_cases hle : r ≤ 1
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨hr, hle⟩)]
    · have hnot : r • (θ : EuclideanSpace ℝ (Fin n)) ∉ ball 0 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.out.le, hθ, mul_one]
        exact not_lt.mpr (le_of_not_ge hle)
      rw [indicator_of_notMem (fun h ↦ hle (mem_Ioc.mp h).2), hF_out _ hnot, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self]
/-- **Distributional `p`-Poisson identity on `B(0, 1)`.** For `1 < p`, `1 ≤ q < n / p`, `0 < ε`,
and every `φ ∈ 𝓓(euclideanUnitBall n, ℝ)`, `∫_{B(0, 1)} ⟪pLaplaceVec p (sharpnessGrad x), ∇φ(x)⟫
dx = ∫_{B(0, 1)} sharpnessSource x * φ x dx`. -/
theorem integral_pLaplaceVec_sharpnessGrad_eq {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) (φ : 𝓓(euclideanUnitBall n, ℝ)) :
    ∫ x in euclideanUnitBall n,
        ⟪pLaplaceVec p (sharpnessGrad n p q ε x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
      ∫ x in euclideanUnitBall n, sharpnessSource n p q ε x * φ x := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨-, -, -, hn, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  let E := EuclideanSpace ℝ (Fin n); set ℓ : ℝ := sharpnessShift n p q ε
  set M : ℝ := (n : ℝ) * q - (n : ℝ) + ℓ * q
  have hM : 0 < M := radial_flux_denom_pos hp1 hq1 hqn hε; set K : ℝ := q / M
  set β : ℝ := M / q; have hβ : 0 < β := div_pos hM hq0
  have hKβ : K * β = 1 := by dsimp only [K, β]; field_simp [hq0.ne', hM.ne']
  let F₁ : E → ℝ := fun x ↦ ⟪pLaplaceVec p (sharpnessGrad n p q ε x), ∇ (φ : E → ℝ) x⟫_ℝ
  let F₂ : E → ℝ := fun x ↦ sharpnessSource n p q ε x * (φ : E → ℝ) x
  have hgradφ_cont : Continuous (fun x : E ↦ ∇ (φ : E → ℝ) x) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
  have hdom_ball : ∀ {G : Type} [NormedAddCommGroup G] {g : E → ℝ} {h : E → G} {w : E → ℝ},
      IntegrableOn g (ball (0 : E) 1) volume → Continuous h →
      AEStronglyMeasurable w (volume.restrict (ball (0 : E) 1)) →
      (∀ x, ‖w x‖ ≤ |g x| * ‖h x‖) → IntegrableOn w (ball (0 : E) 1) volume := by
    intro G _ g h w hg hh hwm hle
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hh.continuousOn
    refine (hg.norm.const_mul (max C 0)).mono' hwm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, mul_comm (max C 0)]
    exact (hle x).trans (mul_le_mul_of_nonneg_left
      ((hC x (ball_subset_closedBall hx)).trans (le_max_left _ _)) (abs_nonneg _))
  have hflux := integrableOn_pLaplaceVec_sharpnessGrad hp1 hq1 hqn hε
  rw [coe_euclideanUnitBall] at hflux
  have hF₁_intOn : IntegrableOn F₁ (ball (0 : E) 1) volume := hdom_ball hflux.norm hgradφ_cont
      (hflux.aestronglyMeasurable.inner hgradφ_cont.aestronglyMeasurable) fun x ↦ by
        dsimp only [F₁]; rw [Real.norm_eq_abs, abs_norm]
        exact abs_real_inner_le_norm (pLaplaceVec p (sharpnessGrad n p q ε x)) (∇ (φ : E → ℝ) x)
  have hF₂_intOn : IntegrableOn F₂ (ball (0 : E) 1) volume := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : E) 1)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hsrc_mem := memLp_sharpnessSource hp1 hq0 hqn hε; rw [coe_euclideanUnitBall] at hsrc_mem
    have hsrc := hsrc_mem.integrable (ENNReal.one_le_ofReal.mpr hq1)
    exact hdom_ball hsrc φ.contDiff.continuous
      (hsrc.aestronglyMeasurable.mul φ.contDiff.continuous.aestronglyMeasurable)
      fun x ↦ by simp [F₂, norm_mul]
  rw [coe_euclideanUnitBall]; change ∫ x in ball (0 : E) 1, F₁ x = ∫ x in ball (0 : E) 1, F₂ x
  rw [setIntegral_ball_eq_toSphere_Ioc hn hF₁_intOn (fun x hx ↦ by
      simp [F₁, _root_.gradient, fderiv_of_notMem_tsupport ℝ (fun ht ↦ hx (φ.tsupport_subset ht))]),
    setIntegral_ball_eq_toSphere_Ioc hn hF₂_intOn (fun x hx ↦ by
      simp [F₂, image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (φ.tsupport_subset ht))])]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_); dsimp only
  have hθ_norm : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hnorm_r : ∀ {r : ℝ}, 0 < r → ‖r • (θ : E)‖ = r := fun hr0 ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr0.le, hθ_norm, mul_one]
  let ψ : ℝ → ℝ := fun r ↦ (φ : E → ℝ) (r • (θ : E))
  let ψ' : ℝ → ℝ := fun r ↦ fderiv ℝ (φ : E → ℝ) (r • (θ : E)) (θ : E)
  have hψ_cont : Continuous ψ := φ.contDiff.continuous.comp (continuous_id.smul continuous_const)
  have hψ'_cont : Continuous ψ' := ((φ.contDiff.continuous_fderiv (by simp)).comp
    (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ (ψ' r) r := fun r ↦
    ((φ.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r
      (by simpa using (hasDerivAt_id r).smul_const (θ : E))
  have hψ1 : ψ 1 = 0 := by
    dsimp only [ψ]; rw [one_smul]
    exact image_eq_zero_of_notMem_tsupport fun ht ↦ by
      have hlt : ‖(θ : E)‖ < 1 := mem_ball_zero_iff.mp (φ.tsupport_subset ht)
      rw [hθ_norm] at hlt; exact lt_irrefl 1 hlt
  have hpt₁ : ∀ r ∈ Ioc (0 : ℝ) 1,
      r ^ (n - 1) * F₁ (r • (θ : E)) = K * r ^ β * ψ' r := fun r ⟨hr0, _⟩ ↦ by
    have hne0 : r • (θ : E) ≠ 0 := norm_ne_zero_iff.mp ((hnorm_r hr0).trans_ne hr0.ne')
    have hexp_β : ((n - 1 : ℕ) : ℝ) + ((ℓ - (n : ℝ) / q) + 1) = β := by
      rw [Nat.cast_sub hn, Nat.cast_one]; dsimp only [β, M]; field_simp [hq0.ne']; ring
    dsimp only [F₁]
    rw [pLaplaceVec_sharpnessGrad_eq_of_ne_zero hp1 hq1 hqn hε hne0, hnorm_r hr0,
      smul_smul, real_inner_smul_left, real_inner_comm, inner_gradient_left]
    change r ^ (n - 1) * (K * r ^ (ℓ - (n : ℝ) / q) * r * ψ' r) = K * r ^ β * ψ' r
    have hrpow : r ^ (n - 1) * (r ^ (ℓ - (n : ℝ) / q) * r) = r ^ β := by
      rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add_one hr0.ne' (ℓ - (n : ℝ) / q),
        ← Real.rpow_add hr0, hexp_β]
    linear_combination K * ψ' r * hrpow
  have hpt₂ : ∀ r ∈ Ioc (0 : ℝ) 1,
      r ^ (n - 1) * F₂ (r • (θ : E)) = -(K * β * r ^ (β - 1) * ψ r) := fun r ⟨hr0, _⟩ ↦ by
    have hexp_β1 : ((n - 1 : ℕ) : ℝ) + (ℓ - (n : ℝ) / q) = β - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]; dsimp only [β, M]; field_simp [hq0.ne']; ring
    dsimp only [F₂, ψ]; rw [sharpnessSource_def, hnorm_r hr0, hKβ, one_mul]
    have hrpow : r ^ (n - 1) * r ^ (ℓ - (n : ℝ) / q) = r ^ (β - 1) := by
      rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr0, hexp_β1]
    linear_combination -(ψ r) * hrpow
  rw [setIntegral_congr_fun measurableSet_Ioc hpt₁, setIntegral_congr_fun measurableSet_Ioc hpt₂,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  let g₁ : ℝ → ℝ := fun r ↦ K * β * r ^ (β - 1) * ψ r; let g₂ : ℝ → ℝ := fun r ↦ K * r ^ β * ψ' r
  let H : ℝ → ℝ := fun r ↦ K * r ^ β * ψ r
  have hH_cont : ContinuousOn H (Icc 0 1) := ((continuous_const.mul
    (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le)).mul hψ_cont).continuousOn
  have hH_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt H (g₁ r + g₂ r) r := fun r hr ↦
    (((Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')).const_mul K).mul (hψ_deriv r)).congr_deriv
      (by dsimp only [g₁, g₂]; ring)
  have hg₂_int : IntervalIntegrable g₂ volume 0 1 := ((continuous_const.mul
    (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le)).mul hψ'_cont).intervalIntegrable 0 1
  have hg₁_int : IntervalIntegrable g₁ volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    obtain ⟨Cψ, hCψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont.continuousOn
    have hdom : IntegrableOn (fun r : ℝ ↦ |K * β| * max Cψ 0 * r ^ (β - 1)) (Ioc 0 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < β - 1))).const_mul _
    refine hdom.mono' (((measurable_const.mul (measurable_id.pow_const (β - 1))).mul
      hψ_cont.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hψ_bd : ‖ψ r‖ ≤ max Cψ 0 := (hCψ r ⟨hr.1.le, hr.2⟩).trans (le_max_left _ _)
    dsimp only [g₁]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
    calc |K * β| * r ^ (β - 1) * |ψ r| = |K * β| * |ψ r| * r ^ (β - 1) := by ring
      _ ≤ |K * β| * max Cψ 0 * r ^ (β - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ_bd (abs_nonneg _))
            (Real.rpow_nonneg hr.1.le _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hH_cont hH_deriv (hg₁_int.add hg₂_int)
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [Real.zero_rpow hβ.ne', mul_zero, zero_mul]
  have hH1 : H 1 = 0 := by dsimp only [H]; rw [hψ1, mul_zero]
  rw [hH1, hH0, sub_self, intervalIntegral.integral_add hg₁_int hg₂_int] at hftc
  rw [intervalIntegral.integral_neg]; linarith
end PolarAndDistributional

/-! ### 4. `W^{1,p}_0(B(0, 1))` characterization and collar-truncation lifting -/
section W1p0Lifting
/-- **Exact `L^p(B(0, 1))` threshold for `sharpnessGrad`.** For `1 < p`, `1 ≤ q < n / p`, and `0
< ε`, `sharpnessGrad n p q ε ∈ L^p(B(0, 1); ℝ^n)` holds if and only if `sobolevConjugateExp n p
< pPoissonCritExponent n p q + ε`. -/
theorem memLp_sharpnessGrad_iff {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε) :
    MemLp (sharpnessGrad n p q ε) (ENNReal.ofReal p) (volume.restrict (euclideanUnitBall n)) ↔
      sobolevConjugateExp n p < pPoissonCritExponent n p q + ε := by
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hpn : p < (n : ℝ) := lt_nat_of_one_le_lt_div hp1 hq1 hqn
  obtain ⟨-, -, -, hn, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  set c : ℝ := sharpnessCoeff n p q ε * sharpnessExp n p q ε
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [sharpnessCoeff_mul_sharpnessExp hp1 hq1 hqn hε]
    exact Real.rpow_pos_of_pos (div_pos hq0 (radial_flux_denom_pos hp1 hq1 hqn hε)) _
  have hcp_unit : IsUnit (c ^ p) := isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hc_pos p).ne'
  set α : ℝ := sharpnessExp n p q ε; set γ : ℝ := pPoissonCritExponent n p q + ε
  have hγ : 0 < γ := add_pos (pPoissonCritExponent_pos hp1 hq0 hqn) hε
  rw [coe_euclideanUnitBall,
    ← integrable_norm_rpow_iff (measurable_sharpnessGrad n p q ε).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  have hcongr : Integrable (fun x ↦ ‖sharpnessGrad n p q ε x‖ ^ p)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ↔
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ c ^ p * ‖x‖ ^ ((α - 1) * p))
        (ball 0 1) volume := integrable_congr (by
    filter_upwards [ae_ne_zero_unitBall hn] with x hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0; simp only [sharpnessGrad_def, hx0, ↓reduceIte]
    change ‖(c * ‖x‖ ^ (α - 2)) • x‖ ^ p = c ^ p * ‖x‖ ^ ((α - 1) * p)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hnx.le _)),
      mul_assoc, ← Real.rpow_add_one hnx.ne', show α - 2 + 1 = α - 1 by ring,
      Real.mul_rpow hc_pos.le (Real.rpow_nonneg hnx.le _), ← Real.rpow_mul hnx.le])
  rw [hcongr, IntegrableOn, integrable_const_mul_iff hcp_unit, ← IntegrableOn,
    integrableOn_ball_norm_rpow_iff hn ((α - 1) * p)]
  have hα : α = -(n : ℝ) / γ := sharpnessExp_eq_neg_div hp1 hq0 hqn hε
  have halg : (-(n : ℝ) / γ - 1) * p = -((n : ℝ) * p / γ) - p := by ring
  rw [hα, halg, sobolevConjugateExp_def, div_lt_iff₀ (sub_pos.mpr hpn)]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have h2 := (div_lt_iff₀ hγ).mp (show (n : ℝ) * p / γ < (n : ℝ) - p by linarith)
    linarith [mul_comm ((n : ℝ) - p) γ]
  · have h1 := (div_lt_iff₀ hγ).mpr (show (n : ℝ) * p < ((n : ℝ) - p) * γ by
      linarith [mul_comm ((n : ℝ) - p) γ])
    linarith
private lemma memLp_sharpnessProfile_of_sob {n : ℕ} {p q ε : ℝ} (hp1 : 1 < p) (hq1 : 1 ≤ q)
    (hqn : q < (n : ℝ) / p) (hε : 0 < ε)
    (hsob : sobolevConjugateExp n p < pPoissonCritExponent n p q + ε) :
    MemLp (sharpnessProfile n p q ε) (ENNReal.ofReal p)
      (volume.restrict (euclideanUnitBall n)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hpn : p < (n : ℝ) := lt_nat_of_one_le_lt_div hp1 hq1 hqn
  obtain ⟨-, -, -, hn, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  rw [coe_euclideanUnitBall]
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  set α : ℝ := sharpnessExp n p q ε; set γ : ℝ := pPoissonCritExponent n p q + ε
  have hγ : 0 < γ := add_pos (pPoissonCritExponent_pos hp1 hq0 hqn) hε
  have hαp : -(n : ℝ) < α * p := by
    have h1 : (n : ℝ) * p < γ * ((n : ℝ) - p) := by
      rwa [sobolevConjugateExp_def, div_lt_iff₀ (sub_pos.mpr hpn)] at hsob
    have h2 : (n : ℝ) * p / γ < (n : ℝ) := by rw [div_lt_iff₀ hγ]; nlinarith [mul_pos hp0 hγ]
    dsimp only [α]; rw [sharpnessExp_eq_neg_div hp1 hq0 hqn hε]
    linarith [show (-(n : ℝ) / γ) * p = -((n : ℝ) * p / γ) by ring]
  have hrpow_mem : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) (ENNReal.ofReal p)
      (volume.restrict (ball 0 1)) := by
    rw [← integrable_norm_rpow_iff (measurable_norm.pow_const α).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    refine ((integrableOn_ball_norm_rpow_iff hn (α * p)).mpr hαp).congr ?_
    filter_upwards [ae_ne_zero_unitBall hn] with x hx0
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _), ← Real.rpow_mul hnx.le]
  refine ((hrpow_mem.sub (memLp_const 1)).const_smul (sharpnessCoeff n p q ε)).ae_eq ?_
  filter_upwards [ae_ne_zero_unitBall hn] with x hx0; simp [sharpnessProfile_def, hx0, α]
private lemma collarProfile_lipschitzOn {A α δ : ℝ} (hA : A < 0) (hα : α < 0)
    (hδ : 0 < δ) (hδ1 : δ < 1) : LipschitzOnWith ⟨(A * α) * δ ^ (α - 1), by
      have hc : 0 < A * α := mul_pos_of_neg_of_neg hA hα
      positivity⟩ (fun r : ℝ ↦ A * ((max r δ) ^ α - 1)) (Icc 0 1) := by
  have hc : 0 < A * α := mul_pos_of_neg_of_neg hA hα; let L : ℝ := (A * α) * δ ^ (α - 1)
  let g : ℝ → ℝ := fun t ↦ A * (t ^ α - 1)
  have hg_deriv : ∀ t ∈ Icc δ 1, HasDerivAt g ((A * α) * t ^ (α - 1)) t := fun t ht ↦
    (((Real.hasDerivAt_rpow_const (Or.inl (hδ.trans_le ht.1).ne')).sub_const 1).const_mul
      A).congr_deriv (by ring)
  have hg_lip : ∀ a ∈ Icc δ 1, ∀ b ∈ Icc δ 1, |g a - g b| ≤ L * |a - b| := fun a ha b hb ↦ by
    have hbound : ∀ t ∈ Icc δ 1, ‖(A * α) * t ^ (α - 1)‖ ≤ L := fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hc (Real.rpow_pos_of_pos (hδ.trans_le ht.1) _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ ht.1 (by linarith)) hc.le
    simpa [Real.dist_eq] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt) hbound (convex_Icc δ 1) hb ha
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact (hg_lip (max x δ) ⟨le_max_right x δ, max_le hx.2 hδ1.le⟩
    (max y δ) ⟨le_max_right y δ, max_le hy.2 hδ1.le⟩).trans
    (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs x y δ) (by positivity))
private lemma collarProfile_deriv_ae (A α δ : ℝ) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 1), HasDerivAt (fun t : ℝ ↦ A * ((max t δ) ^ α - 1))
        (if r ≤ δ then 0 else (A * α) * r ^ (α - 1)) r := by
  have hne : ∀ᵐ r ∂volume.restrict (Ioo 0 1), r ≠ δ :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton δ))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with r hr hrδ
  rcases lt_or_gt_of_ne hrδ with hlt | hgt
  · simp only [hlt.le, ↓reduceIte]
    refine (hasDerivAt_const r (A * (δ ^ α - 1))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s (hs : s < δ) using by simp [max_eq_right hs.le]
  · simp only [not_le.mpr hgt, ↓reduceIte]
    refine ((((Real.hasDerivAt_rpow_const (p := α) (Or.inl hr.1.ne')).sub_const 1).const_mul
      A).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s (hs : δ < s) using by simp [max_eq_left hs.le]
private lemma exists_collarTrunc_w1p0 {n : ℕ} (hn : 0 < n) {p q ε δ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hq1 : 1 ≤ q) (hqn : q < (n : ℝ) / p)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ u : W1p0 volume (euclideanUnitBall n) (ENNReal.ofReal p),
      (W1p.value (u : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p))
        =ᵐ[volume.restrict (euclideanUnitBall n)] fun x ↦
          sharpnessCoeff n p q ε * ((max ‖x‖ δ) ^ sharpnessExp n p q ε - 1)) ∧
      (W1p.gradient (u : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p))
        =ᵐ[volume.restrict (euclideanUnitBall n)] fun x ↦
          if ‖x‖ ≤ δ then 0 else sharpnessGrad n p q ε x) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hA : sharpnessCoeff n p q ε < 0 := sharpnessCoeff_neg hp1 hq1 hqn hε
  have hα : sharpnessExp n p q ε < 0 := sharpnessExp_neg hp1 hq0 hqn hε
  have hzero : sharpnessCoeff n p q ε * ((max (1 : ℝ) δ) ^ sharpnessExp n p q ε - 1) = 0 := by
    rw [max_eq_left hδ1.le, Real.one_rpow, sub_self, mul_zero]
  let u : W1p0 volume (euclideanUnitBall n) (ENNReal.ofReal p) :=
    radialW1p0OfLipschitz hn zero_lt_one ENNReal.ofReal_ne_top
      (collarProfile_lipschitzOn hA hα hδ hδ1) hzero
      (collarProfile_deriv_ae (sharpnessCoeff n p q ε) (sharpnessExp n p q ε) δ)
  have hval : W1p.value (u : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p))
      =ᵐ[volume.restrict (euclideanUnitBall n)] _ :=
    value_radialW1p0OfLipschitz_ae hn zero_lt_one ENNReal.ofReal_ne_top _ _ _
  have hgrad0 : W1p.gradient (u : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p))
      =ᵐ[volume.restrict (euclideanUnitBall n)] _ :=
    gradient_radialW1p0OfLipschitz_ae hn zero_lt_one ENNReal.ofReal_ne_top
      (collarProfile_lipschitzOn hA hα hδ hδ1) hzero
      (collarProfile_deriv_ae (sharpnessCoeff n p q ε) (sharpnessExp n p q ε) δ)
  have h0_ae : ∀ᵐ x ∂volume.restrict (euclideanUnitBall n : Set (EuclideanSpace ℝ (Fin n))),
      x ≠ 0 := by simpa only [coe_euclideanUnitBall] using ae_ne_zero_unitBall hn
  refine ⟨u, hval, ?_⟩
  filter_upwards [hgrad0, h0_ae] with x hxg hx0
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0; rw [hxg]; by_cases hle : ‖x‖ ≤ δ
  · simp [hle]
  · simp only [hle, ↓reduceIte, sharpnessGrad_def, hx0]
    congr 1; rw [mul_div_assoc, ← Real.rpow_sub_one hnx.ne']; congr 2; ring
private lemma tendsto_Lp_of_ae_tendsto_of_ae_norm_le {α_sp F : Type*} [MeasurableSpace α_sp]
    [NormedAddCommGroup F] {μ : Measure α_sp} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp0 : 0 < p) {seq : ℕ → Lp F (ENNReal.ofReal p) μ} {lim : α_sp → F}
    (hlim : MemLp lim (ENNReal.ofReal p) μ) (hdom : ∀ k, ∀ᵐ x ∂μ, ‖seq k x - lim x‖ ≤ ‖lim x‖)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ seq k x) atTop (𝓝 (lim x))) :
    Tendsto seq atTop (𝓝 (hlim.toLp lim)) := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm seq lim hlim]
  have heq : ∀ k : ℕ, eLpNorm (⇑(seq k) - lim) (ENNReal.ofReal p) μ =
      ENNReal.ofReal ((∫ x, ‖(⇑(seq k) - lim) x‖ ^ p ∂μ) ^ p⁻¹) := fun k ↦ by
    rw [((Lp.memLp (seq k)).sub hlim).eLpNorm_eq_integral_rpow_norm hq0 hq_top, hq_toReal]
  simp_rw [heq]
  have hint_dom : Integrable (fun x ↦ ‖lim x‖ ^ p) μ :=
    hq_toReal ▸ hlim.integrable_norm_rpow hq0 hq_top
  have hint_lim : Tendsto (fun k ↦ ∫ x, ‖(⇑(seq k) - lim) x‖ ^ p ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : α_sp, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖lim x‖ ^ p)
      (fun k ↦ (((Lp.aestronglyMeasurable (seq k)).sub
        hlim.aestronglyMeasurable).norm.aemeasurable.pow_const p).aestronglyMeasurable)
      hint_dom (fun k ↦ (hdom k).mono fun x hx ↦ ?_) (hae.mono fun x hx ↦ ?_)
    · dsimp only [Pi.sub_apply]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact Real.rpow_le_rpow (norm_nonneg _) hx hp0.le
    · dsimp only [Pi.sub_apply]
      simpa only [sub_self, norm_zero, Real.zero_rpow hp0.ne'] using
        ((hx.sub_const (lim x)).norm.rpow_const (Or.inr hp0.le))
  have hrpow_lim : Tendsto (fun k ↦ (∫ x, ‖(⇑(seq k) - lim) x‖ ^ p ∂μ) ^ p⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, Real.zero_rpow (inv_pos.mpr hp0).ne'] using
      (continuousAt_id.rpow_const (Or.inr (inv_pos.mpr hp0).le)).tendsto.comp hint_lim
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hrpow_lim
private lemma exists_w1p0_of_tendsto_value_gradient {n : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {u_lim : EuclideanSpace ℝ (Fin n) → ℝ}
    {g_lim : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_mem : MemLp u_lim (ENNReal.ofReal p) (volume.restrict (euclideanUnitBall n)))
    (hg_mem : MemLp g_lim (ENNReal.ofReal p) (volume.restrict (euclideanUnitBall n)))
    (uk : ℕ → W1p0 volume (euclideanUnitBall n) (ENNReal.ofReal p))
    (hval : Tendsto (fun k ↦ W1p.value (uk k : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p)))
      atTop (𝓝 (hu_mem.toLp u_lim))) (hgrad : Tendsto (fun k ↦ W1p.gradient
      (uk k : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p)))
      atTop (𝓝 (hg_mem.toLp g_lim))) : ∃ u : W1p0 volume (euclideanUnitBall n) (ENNReal.ofReal p),
      (W1p.value (u : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p))
        =ᵐ[volume.restrict (euclideanUnitBall n)] u_lim) ∧
      (W1p.gradient (u : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p))
        =ᵐ[volume.restrict (euclideanUnitBall n)] g_lim) := by
  have hmem_graph : (hu_mem.toLp u_lim, hg_mem.toLp g_lim) ∈
      (weakGradientPMap volume (euclideanUnitBall n) (ENNReal.ofReal p)).graph :=
    (isClosed_weakGradientPMap (mu := volume) (Omega := euclideanUnitBall n)
      (p := ENNReal.ofReal p)).mem_of_tendsto (hval.prodMk_nhds hgrad)
      (Eventually.of_forall fun k ↦
        mem_graph_weakGradientPMap_iff.mpr ⟨(uk k : W1p _ _ _), rfl, rfl⟩)
  obtain ⟨u_w1p, hu_val_eq, hu_grad_eq⟩ := mem_graph_weakGradientPMap_iff.mp hmem_graph
  dsimp only at hu_val_eq hu_grad_eq
  have huk_tend_w1p : Tendsto
      (fun k ↦ (uk k : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p))) atTop (𝓝 u_w1p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hval_sub : Tendsto (fun k ↦ ‖W1p.value ((uk k : W1p _ _ _) - u_w1p)‖) atTop (𝓝 0) := by
      refine (tendsto_iff_norm_sub_tendsto_zero.mp (hu_val_eq.symm ▸ hval)).congr fun k ↦ ?_
      rw [← W1p.valueL_apply (_ - _), map_sub, W1p.valueL_apply, W1p.valueL_apply]
    have hgrad_sub : Tendsto (fun k ↦ ‖W1p.gradient ((uk k : W1p _ _ _) - u_w1p)‖) atTop (𝓝 0) := by
      refine (tendsto_iff_norm_sub_tendsto_zero.mp (hu_grad_eq.symm ▸ hgrad)).congr fun k ↦ ?_
      rw [← W1p.gradientL_apply (_ - _), map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun _ ↦ W1p.norm_le_norm_value_add_norm_gradient _) (by simpa using hval_sub.add hgrad_sub)
  refine ⟨⟨u_w1p, (w1p0Submodule volume (euclideanUnitBall n)
    (ENNReal.ofReal p)).isClosed.mem_of_tendsto huk_tend_w1p
      (Eventually.of_forall fun k ↦ (uk k).2)⟩, ?_, ?_⟩
  · change W1p.value u_w1p =ᵐ[_] _; rw [hu_val_eq]; exact hu_mem.coeFn_toLp
  · change W1p.gradient u_w1p =ᵐ[_] _; rw [hu_grad_eq]; exact hg_mem.coeFn_toLp
/-- **Collar-truncation lifting of `sharpnessProfile` to `W^{1,p}_0(B(0, 1))`.** Whenever `1 <
p`, `1 ≤ q < n / p`, `0 < ε`, and `sobolevConjugateExp n p < pPoissonCritExponent n p q + ε`,
there exists `u ∈ W^{1,p}_0(B(0, 1))` with value `sharpnessProfile`, weak gradient
`sharpnessGrad`, solving the weak `p`-Poisson problem for `sharpnessSource`, and failing to
belong to `L^{pPoissonCritExponent n p q + ε}(B(0, 1))`. -/
theorem exists_sharpnessSol_w1p0 {n : ℕ} {p q ε : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hq1 : 1 ≤ q) (hqn : q < (n : ℝ) / p) (hε : 0 < ε)
    (hsob : sobolevConjugateExp n p < pPoissonCritExponent n p q + ε) :
    ∃ u : W1p0 volume (euclideanUnitBall n) (ENNReal.ofReal p),
      (W1p.value (u : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p))
        =ᵐ[volume.restrict (euclideanUnitBall n)] sharpnessProfile n p q ε) ∧
      (W1p.gradient (u : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p))
        =ᵐ[volume.restrict (euclideanUnitBall n)] sharpnessGrad n p q ε) ∧
      IsWeakPPoissonSol (euclideanUnitBall n) (ENNReal.ofReal p) (sharpnessSource n p q ε) u ∧
      ¬ MemLp (W1p.value (u : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p)))
        (ENNReal.ofReal (pPoissonCritExponent n p q + ε))
        (volume.restrict (euclideanUnitBall n)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨-, -, -, hn, -⟩ := subcritical_param_bounds hp1 hq0 hqn
  have hA : sharpnessCoeff n p q ε < 0 := sharpnessCoeff_neg hp1 hq1 hqn hε
  have hα : sharpnessExp n p q ε < 0 := sharpnessExp_neg hp1 hq0 hqn hε
  have hu_mem := memLp_sharpnessProfile_of_sob hp1 hq1 hqn hε hsob
  have hg_mem := (memLp_sharpnessGrad_iff hp1 hq1 hqn hε).mpr hsob
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hδ_lt1 : ∀ k, δ k < 1 := fun k ↦ by
    dsimp only [δ]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp only [Function.comp_apply, δ]; push_cast; ring
  choose uk huk using fun k ↦ exists_collarTrunc_w1p0 hn hp1 hq1 hqn hε (hδ_pos k) (hδ_lt1 k)
  have h0_ae : ∀ᵐ x ∂volume.restrict (euclideanUnitBall n : Set (EuclideanSpace ℝ (Fin n))),
      x ≠ 0 := by simpa only [coe_euclideanUnitBall] using ae_ne_zero_unitBall hn
  have hball_ae : ∀ᵐ x ∂volume.restrict (euclideanUnitBall n : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simpa only [coe_euclideanUnitBall] using
      (ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin n)) 1)))
  have hval_tend : Tendsto
      (fun k ↦ W1p.value (uk k : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p))) atTop
      (𝓝 (hu_mem.toLp (sharpnessProfile n p q ε))) := by
    refine tendsto_Lp_of_ae_tendsto_of_ae_norm_le hp0 hu_mem (fun k ↦ ?_) ?_
    · filter_upwards [(huk k).1, h0_ae, hball_ae] with x hval hx0 hxball
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hm1 : max ‖x‖ (δ k) ≤ 1 := max_le (mem_ball_zero_iff.mp hxball).le (hδ_lt1 k).le
      have h1_le_m : 1 ≤ (max ‖x‖ (δ k)) ^ sharpnessExp n p q ε := by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow_of_nonpos (hnx.trans_le (le_max_left _ _)) hm1 hα.le
      have hm_le_x : (max ‖x‖ (δ k)) ^ sharpnessExp n p q ε ≤ ‖x‖ ^ sharpnessExp n p q ε :=
        Real.rpow_le_rpow_of_nonpos hnx (le_max_left _ _) hα.le
      have hfk_np : sharpnessCoeff n p q ε * ((max ‖x‖ (δ k)) ^ sharpnessExp n p q ε - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.mpr h1_le_m)
      have hf_le_fk : sharpnessCoeff n p q ε * (‖x‖ ^ sharpnessExp n p q ε - 1) ≤
          sharpnessCoeff n p q ε * ((max ‖x‖ (δ k)) ^ sharpnessExp n p q ε - 1) :=
        mul_le_mul_of_nonpos_left (sub_le_sub_right hm_le_x 1) hA.le
      rw [hval]; simp only [sharpnessProfile_def, hx0, ↓reduceIte]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hf_le_fk),
        abs_of_nonpos (hf_le_fk.trans hfk_np)]; linarith
    · filter_upwards [ae_all_iff.mpr fun k ↦ (huk k).1, h0_ae] with x hval hx0
      simp only [sharpnessProfile_def, hx0, ↓reduceIte]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.mp hδ_tend).2 ‖x‖ (norm_pos_iff.mpr hx0),
        Eventually.of_forall hval] with k hk hvk using by rw [hvk, max_eq_left hk.le]
  have hgrad_tend : Tendsto
      (fun k ↦ W1p.gradient (uk k : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p))) atTop
      (𝓝 (hg_mem.toLp (sharpnessGrad n p q ε))) := by
    refine tendsto_Lp_of_ae_tendsto_of_ae_norm_le hp0 hg_mem (fun k ↦ ?_) ?_
    · filter_upwards [(huk k).2] with x hgk; rw [hgk]; by_cases hle : ‖x‖ ≤ δ k <;> simp [hle]
    · filter_upwards [ae_all_iff.mpr fun k ↦ (huk k).2, h0_ae] with x hgk hx0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.mp hδ_tend).2 ‖x‖ (norm_pos_iff.mpr hx0),
        Eventually.of_forall hgk] with k hk hgkk
      have hnot_le : ¬ ‖x‖ ≤ δ k := not_le.mpr hk; simp only [hgkk, hnot_le, ↓reduceIte]
  obtain ⟨u, hu_val_ae, hu_grad_ae⟩ :=
    exists_w1p0_of_tendsto_value_gradient hu_mem hg_mem uk hval_tend hgrad_tend
  refine ⟨u, hu_val_ae, hu_grad_ae, ?_, ?_⟩
  · rw [isWeakPPoissonSol_def]; intro φ
    refine (integral_congr_ae ?_).trans (integral_pLaplaceVec_sharpnessGrad_eq hp1 hq1 hqn hε φ)
    filter_upwards [hu_grad_ae] with x hx
    change ⟪pLaplaceVec (ENNReal.ofReal p).toReal
      (W1p.gradient (u : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p)) x),
      ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = _
    rw [ENNReal.toReal_ofReal hp0.le, hx]
  · exact fun hmem_u ↦ not_memLp_sharpnessProfile hp1 hq1 hqn hε (hmem_u.ae_eq hu_val_ae)
/-- **Sharpness above `max (sobolevConjugateExp n p) (pPoissonCritExponent n p q)`.** For `1 <
p`, `1 ≤ q < n / p`, and `max (sobolevConjugateExp n p) (pPoissonCritExponent n p q) < r`, there
exist `f ∈ L^q(B(0, 1))` and a weak `p`-Poisson solution `u ∈ W^{1,p}_0(B(0, 1))` such that `u ∉
L^r(B(0, 1))`. -/
theorem exists_unitBall_weakSol_not_memLp_of_lt {n : ℕ} {p q r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hq1 : 1 ≤ q) (hqn : q < (n : ℝ) / p)
    (hr : max (sobolevConjugateExp n p) (pPoissonCritExponent n p q) < r) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (u : W1p0 volume (euclideanUnitBall n) (ENNReal.ofReal p)),
      MemLp f (ENNReal.ofReal q) (volume.restrict (euclideanUnitBall n)) ∧
      IsWeakPPoissonSol (euclideanUnitBall n) (ENNReal.ofReal p) f u ∧
      ¬ MemLp (W1p.value (u : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict (euclideanUnitBall n)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨hsob_lt, hcrit_lt⟩ := max_lt_iff.mp hr
  set ε : ℝ := r - pPoissonCritExponent n p q; have hε : 0 < ε := sub_pos.mpr hcrit_lt
  have hr_eq : pPoissonCritExponent n p q + ε = r := add_sub_cancel _ _
  obtain ⟨u, -, -, hsol, hnot_mem⟩ := exists_sharpnessSol_w1p0 hp1 hq1 hqn hε (hr_eq.symm ▸ hsob_lt)
  rw [hr_eq] at hnot_mem
  exact ⟨sharpnessSource n p q ε, u, memLp_sharpnessSource hp1 hq0 hqn hε, hsol, hnot_mem⟩
private lemma lt_nat_of_sobolevDualExponent_le_lt_div {n : ℕ} {p q : ℝ} (hp1 : 1 < p)
    (hq_dual : sobolevDualExponent n p ≤ q) (hqn : q < (n : ℝ) / p) : p < (n : ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hden : 0 < (n : ℝ) * p - (n : ℝ) + p := by
    rw [show (n : ℝ) * p - (n : ℝ) + p = (n : ℝ) * (p - 1) + p by ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp1.le)) hp0
  have hlt : sobolevDualExponent n p < (n : ℝ) / p := hq_dual.trans_lt hqn
  rw [sobolevDualExponent_def, div_lt_div_iff₀ hden hp0] at hlt
  have hprod : 0 < (n : ℝ) * (p - 1) * ((n : ℝ) - p) := by nlinarith
  have hn_pos : 0 < (n : ℝ) := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (Nat.cast_nonneg n)] at hprod; norm_num at hprod
  linarith [pos_of_mul_pos_right hprod (mul_pos hn_pos (sub_pos.mpr hp1)).le]
/-- **Sharpness of the critical `p`-Poisson exponent in the dual-admissible source regime.**
Whenever `1 < p`, `sobolevDualExponent n p ≤ q < n / p`, and `pPoissonCritExponent n p q < r`,
there exist `f ∈ L^q(B(0, 1))` and a weak `p`-Poisson solution `u ∈ W^{1,p}_0(B(0, 1))` such
that `u ∉ L^r(B(0, 1))`. -/
theorem exists_unitBall_weakSol_not_memLp {n : ℕ} {p q r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hq_dual : sobolevDualExponent n p ≤ q)
    (hqn : q < (n : ℝ) / p) (hr : pPoissonCritExponent n p q < r) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (u : W1p0 volume (euclideanUnitBall n) (ENNReal.ofReal p)),
      MemLp f (ENNReal.ofReal q) (volume.restrict (euclideanUnitBall n)) ∧
      IsWeakPPoissonSol (euclideanUnitBall n) (ENNReal.ofReal p) f u ∧
      ¬ MemLp (W1p.value (u : W1p volume (euclideanUnitBall n) (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict (euclideanUnitBall n)) := by
  have hpn : p < (n : ℝ) := lt_nat_of_sobolevDualExponent_le_lt_div hp1 hq_dual hqn
  have hq1 : 1 ≤ q := (one_lt_sobolevDualExponent hp1.le hpn).le.trans hq_dual
  have hsob_le := (sobolevConjugateExp_le_pPoissonCritExponent_iff hp1 hpn hqn).mpr hq_dual
  exact exists_unitBall_weakSol_not_memLp_of_lt hp1 hq1 hqn (max_lt (hsob_le.trans_lt hr) hr)
end W1p0Lifting

/-! ### 5. Sobolev obstruction and concrete `ℝ^3` benchmarks -/
section ObstructionAndBenchmarks
/-- **Sobolev `L^r(Ω)` inclusion up to the Sobolev conjugate exponent.** On any bounded open set
`Ω` in a finite-dimensional real inner product space `E` with `1 ≤ p < dim E`, every `u ∈
W^{1,p}_0(Ω)` belongs to `L^r(Ω)` for every `r ≤ sobolevConjugateExp (dim E) p`. -/
theorem memLp_value_of_le_sobolevConjugateExp {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {Ω : Opens E} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hpn : p < (finrank ℝ E : ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set E)) {r : ℝ}
    (hr : r ≤ sobolevConjugateExp (finrank ℝ E) p) (u : W1p0 volume Ω (ENNReal.ofReal p)) :
    MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
      (ENNReal.ofReal r) (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  exact (memLp_value_sobolevConjugateExp_ofReal hpn u).mono_exponent (ENNReal.ofReal_le_ofReal hr)
/-- **Sobolev obstruction below the conjugate exponent.** On any bounded open set `Ω` with `1 ≤
p < dim E` and `r ≤ sobolevConjugateExp (dim E) p`, no source `f ∈ L^q(Ω)` and weak `p`-Poisson
solution `u ∈ W^{1,p}_0(Ω)` can satisfy `u ∉ L^r(Ω)`. -/
theorem not_exists_weakSol_not_memLp_of_le_sobolevConjugateExp {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {Ω : Opens E} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hpn : p < (finrank ℝ E : ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set E)) (q : ℝ) {r : ℝ}
    (hr : r ≤ sobolevConjugateExp (finrank ℝ E) p) :
    ¬ ∃ (f : E → ℝ) (u : W1p0 volume Ω (ENNReal.ofReal p)),
      MemLp f (ENNReal.ofReal q) (volume.restrict Ω) ∧ IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u ∧
      ¬ MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict Ω) := by
  rintro ⟨_, u, -, -, hnot⟩
  exact hnot (memLp_value_of_le_sobolevConjugateExp hpn hΩ hr u)

private lemma ofReal_two_prop (P : ∀ (pe : ℝ≥0∞) [Fact (1 ≤ pe)], Prop)
    (h : ∀ [Fact (1 ≤ ENNReal.ofReal (2 : ℝ))], P (ENNReal.ofReal (2 : ℝ))) : P 2 := by
  have key : ∀ (pe : ℝ≥0∞) [Fact (1 ≤ pe)], pe = ENNReal.ofReal (2 : ℝ) → P pe := by
    rintro _ _ rfl; exact h
  exact key 2 (by simp)
/-- **Concrete `3`D sub-dual counterexample (`n = 3, p = 2, q = 11 / 10, r = 5`).** On `B(0, 1)
⊆ ℝ^3` for Poisson's equation (`p = 2`), `q = 11 / 10` satisfies `1 < q < 3 / 2` and
`pPoissonCritExponent 3 2 (11 / 10) = 33 / 8 < 5`, yet `sharpnessGrad 3 2 (11 / 10) (7 / 8)`
fails to belong to `L^2(B(0, 1))` and no `f ∈ L^{11 / 10}(B(0, 1))` and weak solution `u ∈
W^{1,2}_0(B(0, 1))` can satisfy `u ∉ L^5(B(0, 1))`. -/
theorem counterexample_unitBallR3_subdual_sharpness :
    (1 : ℝ) < 11 / 10 ∧ (11 / 10 : ℝ) < (3 : ℝ) / 2 ∧ pPoissonCritExponent 3 2 (11 / 10) < 5 ∧
    ¬ MemLp (sharpnessGrad 3 2 (11 / 10) (7 / 8)) 2 (volume.restrict (euclideanUnitBall 3)) ∧
    ¬ ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (u : W1p0 volume (euclideanUnitBall 3) 2),
      MemLp f (ENNReal.ofReal (11 / 10)) (volume.restrict (euclideanUnitBall 3)) ∧
      IsWeakPPoissonSol (euclideanUnitBall 3) 2 f u ∧
      ¬ MemLp (W1p.value (u : W1p volume (euclideanUnitBall 3) 2))
        (ENNReal.ofReal 5) (volume.restrict (euclideanUnitBall 3)) := by
  have hcrit : pPoissonCritExponent 3 2 (11 / 10) = 33 / 8 := by
    rw [pPoissonCritExponent_def]; norm_num
  have hsob : sobolevConjugateExp 3 2 = 6 := by rw [sobolevConjugateExp_def]; norm_num
  refine ⟨by norm_num, by norm_num, by linarith, ?_, ?_⟩
  · have hgrad_not : ¬ MemLp (sharpnessGrad 3 2 (11 / 10) (7 / 8)) (ENNReal.ofReal 2)
        (volume.restrict (euclideanUnitBall 3)) := by
      rw [memLp_sharpnessGrad_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hsob, hcrit]; norm_num
    have : IsFiniteMeasure (volume.restrict (euclideanUnitBall 3 :
        Set (EuclideanSpace ℝ (Fin 3)))) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact fun h ↦ hgrad_not (h.mono_exponent (by simp))
  · refine ofReal_two_prop (fun pe _ ↦ ¬ ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (u : W1p0 volume (euclideanUnitBall 3) pe),
        MemLp f (ENNReal.ofReal (11 / 10)) (volume.restrict (euclideanUnitBall 3)) ∧
        IsWeakPPoissonSol (euclideanUnitBall 3) pe f u ∧
        ¬ MemLp (W1p.value (u : W1p volume (euclideanUnitBall 3) pe))
          (ENNReal.ofReal 5) (volume.restrict (euclideanUnitBall 3))) ?_
    intro _
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    exact not_exists_weakSol_not_memLp_of_le_sobolevConjugateExp
      (E := EuclideanSpace ℝ (Fin 3)) (Ω := euclideanUnitBall 3) (p := 2)
      (by rw [hfin]; norm_num) (isBounded_euclideanUnitBall 3) (11 / 10)
      (r := 5) (by rw [hfin, hsob]; norm_num)
/-- **Concrete `3`D super-Sobolev singular solution witness (`n = 3, p = 2, q = 5 / 4, r =
13`).** On `B(0, 1) ⊆ ℝ^3` for Poisson's equation (`p = 2`), at `q = 5 / 4 ∈ [6 / 5, 3 / 2)` and
`r = 13 > pPoissonCritExponent 3 2 (5 / 4) = 15 / 2`, there exist `f ∈ L^{5 / 4}(B(0, 1))` and a
weak solution `u ∈ W^{1,2}_0(B(0, 1))` such that `u ∉ L^{13}(B(0, 1))`. -/
theorem witness_unitBallR3_superSobolev_singular_sol :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (u : W1p0 volume (euclideanUnitBall 3) 2),
      MemLp f (ENNReal.ofReal (5 / 4)) (volume.restrict (euclideanUnitBall 3)) ∧
      IsWeakPPoissonSol (euclideanUnitBall 3) 2 f u ∧
      ¬ MemLp (W1p.value (u : W1p volume (euclideanUnitBall 3) 2))
        (ENNReal.ofReal 13) (volume.restrict (euclideanUnitBall 3)) := by
  refine ofReal_two_prop (fun pe _ ↦ ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : W1p0 volume (euclideanUnitBall 3) pe),
      MemLp f (ENNReal.ofReal (5 / 4)) (volume.restrict (euclideanUnitBall 3)) ∧
      IsWeakPPoissonSol (euclideanUnitBall 3) pe f u ∧
      ¬ MemLp (W1p.value (u : W1p volume (euclideanUnitBall 3) pe))
        (ENNReal.ofReal 13) (volume.restrict (euclideanUnitBall 3))) ?_
  intro _
  have hdual : sobolevDualExponent 3 2 ≤ 5 / 4 := by rw [sobolevDualExponent_def]; norm_num
  have hcrit : pPoissonCritExponent 3 2 (5 / 4) < 13 := by rw [pPoissonCritExponent_def]; norm_num
  exact exists_unitBall_weakSol_not_memLp (n := 3) (p := 2) (q := 5 / 4) (r := 13)
    (by norm_num) hdual (by norm_num) hcrit
end ObstructionAndBenchmarks
end Papers.arxiv_2309_07274

end
