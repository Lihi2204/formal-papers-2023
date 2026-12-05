module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Bolbot, Dimitrios Mitsotakis,
   Athanasios E. Tzavaras, "Dispersive shocks in diffusive-dispersive approximations of
   elasticity and quantum-hydrodynamics", arXiv:2301.00197v1, https://arxiv.org/abs/2301.00197.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00197.Existence
public import Papers.arxiv_2301_00197.PeriodEstimates

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abstract Bistable Forcing Interface, Canonical Stress Embedding, and Rescaled Shock Bounds

This module formalizes the abstract bistable forcing hypotheses `(H_{φ0})`–`(H_{φ3})` of
Proposition 6 for second-order damped Hamiltonian ODEs `u'' + c u' + φ(u) = 0`,
constructs the exact canonical stress embedding `(phiSpeed, phiStress, phiVelRight)` into the
elasticity shock/potential framework of `Preliminaries`, `Existence`, and `PeriodEstimates`,
proves the converse equivalence for elasticity forcing `twForce`, provides the reflected
arrangement `u_s < uᵣ < uₗ` (`HasReflectedBistableForceHyp`) and state-reflection symmetry
needed for quantum hydrodynamics and negative-speed shocks, and establishes quantitative pointwise
and `L^p_loc(ℝ)` shock-convergence estimates from two-sided exponential profile envelopes under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_00197.HasBistableForceHyp`: Proposition 6 forcing hypotheses `(H_{φ0})`–
  `(H_{φ3})` on `[uₗ, u_s]` (`uₗ < uᵣ < u_s`).
* `Papers.arxiv_2301_00197.bistablePotential`, `Papers.arxiv_2301_00197.bistableEnergy`,
  `Papers.arxiv_2301_00197.bistableCritDamping`, `Papers.arxiv_2301_00197.bistableMaxEnergy`:
  normalized potential `Φ(u) = ∫_{uᵣ}^u φ(z) dz`, mechanical energy, critical threshold
  `c* = 2 √(φ'(uᵣ))`, and homoclinic energy `E_max = Φ(uₗ)`.
* `Papers.arxiv_2301_00197.phiSpeed`, `Papers.arxiv_2301_00197.phiStress`,
  `Papers.arxiv_2301_00197.phiVelRight`: canonical elasticity stress embedding satisfying
  `twForce = φ`, `twPotential = bistablePotential`, `IsRankineHugoniot`, `HasLaxTwoShockCond`,
  `HasStrictWendroffE`, and `HasOuterPotentialBarrier`, plus `hasBistableForceHyp_twForce`.
* `Papers.arxiv_2301_00197.exists_unique_bistable_heteroclinic`,
  `Papers.arxiv_2301_00197.HasReflectedBistableForceHyp`,
  `Papers.arxiv_2301_00197.exists_unique_reflected_bistable_heteroclinic`: heteroclinic
  existence and shift uniqueness for `uₗ < uᵣ < u_s` and reflected `u_s < uᵣ < uₗ`.
* `Papers.arxiv_2301_00197.lp_loc_rescaled_shock_le`,
  `Papers.arxiv_2301_00197.pointwise_rescaled_shock_le`: quantitative `L^p_loc` and pointwise
  error bounds between a rescaled profile `u((x - s t) / √δ)` and `elShockWave aₗ aᵣ s x t`.

## Source correspondence

* Source: `mod-disp.tex` (Section 3.2 lines 1136–1179, Section 3.3
  lines 1180–1205).
* `(H_{φ0})`, `(H_{φ1})`, `(H_{φ2})`, `(H_{φ3})`: `HasBistableForceHyp`,
  `HasBistableForceHyp.eq_zero_iff_and_potential_bounds`, `hasBistableForceHyp_twForce`,
  `HasReflectedBistableForceHyp`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-! ### 1. Abstract Bistable Forcing Hypotheses (`(H_{φ0})`–`(H_{φ3})`) -/

section BistableHypotheses

/-- Abstract bistable forcing hypotheses `(H_{φ0})`–`(H_{φ3})` of Proposition 6 (`propsize`) on
`[uₗ, u_s]` (`uₗ < uᵣ < u_s`): `φ(uₗ) = φ(uᵣ) = 0`, `φ < 0` on `(uₗ, uᵣ)`, `φ > 0` on
`(uᵣ, u_s]`, `φ'(uₗ) < 0 < φ'(uᵣ)`, and equal barrier potential `∫_{uᵣ}^{u_s} φ = ∫_{uᵣ}^{uₗ} φ`. -/
def HasBistableForceHyp (φ : ℝ → ℝ) (uₗ uᵣ u_s : ℝ) : Prop :=
  uₗ < uᵣ ∧ uᵣ < u_s ∧ φ uₗ = 0 ∧ φ uᵣ = 0 ∧
    (∀ u ∈ Set.Ioo uₗ uᵣ, φ u < 0) ∧
    (∀ u ∈ Set.Ioc uᵣ u_s, 0 < φ u) ∧
    deriv φ uₗ < 0 ∧ 0 < deriv φ uᵣ ∧
    ∫ z in uᵣ..u_s, φ z = ∫ z in uᵣ..uₗ, φ z

theorem hasBistableForceHyp_def (φ : ℝ → ℝ) (uₗ uᵣ u_s : ℝ) :
    HasBistableForceHyp φ uₗ uᵣ u_s =
      (uₗ < uᵣ ∧ uᵣ < u_s ∧ φ uₗ = 0 ∧ φ uᵣ = 0 ∧
        (∀ u ∈ Set.Ioo uₗ uᵣ, φ u < 0) ∧
        (∀ u ∈ Set.Ioc uᵣ u_s, 0 < φ u) ∧
        deriv φ uₗ < 0 ∧ 0 < deriv φ uᵣ ∧
        ∫ z in uᵣ..u_s, φ z = ∫ z in uᵣ..uₗ, φ z) := by rfl

@[simp, grind =]
theorem hasBistableForceHyp_iff {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ} :
    HasBistableForceHyp φ uₗ uᵣ u_s ↔
      uₗ < uᵣ ∧ uᵣ < u_s ∧ φ uₗ = 0 ∧ φ uᵣ = 0 ∧
        (∀ u ∈ Set.Ioo uₗ uᵣ, φ u < 0) ∧
        (∀ u ∈ Set.Ioc uᵣ u_s, 0 < φ u) ∧
        deriv φ uₗ < 0 ∧ 0 < deriv φ uᵣ ∧
        ∫ z in uᵣ..u_s, φ z = ∫ z in uᵣ..uₗ, φ z := by rfl

theorem HasBistableForceHyp.lt_mid {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) : uₗ < uᵣ := by exact h.1

theorem HasBistableForceHyp.lt_barrier {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) : uᵣ < u_s := by exact h.2.1

theorem HasBistableForceHyp.lt_outer {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) : uₗ < u_s := by exact h.1.trans h.2.1

theorem HasBistableForceHyp.left_zero {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) : φ uₗ = 0 := by exact h.2.2.1

theorem HasBistableForceHyp.right_zero {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) : φ uᵣ = 0 := by exact h.2.2.2.1

theorem HasBistableForceHyp.neg_on_Ioo {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) : ∀ u ∈ Set.Ioo uₗ uᵣ, φ u < 0 := by exact h.2.2.2.2.1

theorem HasBistableForceHyp.pos_on_Ioc {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) : ∀ u ∈ Set.Ioc uᵣ u_s, 0 < φ u := by
  exact h.2.2.2.2.2.1

theorem HasBistableForceHyp.pos_barrier {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) : 0 < φ u_s := by
  exact h.pos_on_Ioc u_s ⟨h.lt_barrier, le_rfl⟩

theorem HasBistableForceHyp.deriv_left_neg {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) : deriv φ uₗ < 0 := by exact h.2.2.2.2.2.2.1

theorem HasBistableForceHyp.deriv_right_pos {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) : 0 < deriv φ uᵣ := by exact h.2.2.2.2.2.2.2.1

theorem HasBistableForceHyp.integral_eq {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) :
    ∫ z in uᵣ..u_s, φ z = ∫ z in uᵣ..uₗ, φ z := by exact h.2.2.2.2.2.2.2.2

/-- Normalized bistable potential `Φ(u) = ∫_{uᵣ}^u φ(z) dz` vanishing at `uᵣ`. -/
def bistablePotential (φ : ℝ → ℝ) (uᵣ u : ℝ) : ℝ := ∫ z in uᵣ..u, φ z

theorem bistablePotential_def (φ : ℝ → ℝ) (uᵣ : ℝ) :
    bistablePotential φ uᵣ = fun u ↦ ∫ z in uᵣ..u, φ z := by rfl

@[simp, grind =]
theorem bistablePotential_apply (φ : ℝ → ℝ) (uᵣ u : ℝ) :
    bistablePotential φ uᵣ u = ∫ z in uᵣ..u, φ z := by rfl

theorem bistablePotential_right (φ : ℝ → ℝ) (uᵣ : ℝ) :
    bistablePotential φ uᵣ uᵣ = 0 := by simp [bistablePotential_apply]

/-- Mechanical energy `E(u, w) = w² / 2 + Φ(u)` for `u'' + c u' + φ(u) = 0`. -/
def bistableEnergy (φ : ℝ → ℝ) (uᵣ u w : ℝ) : ℝ := w ^ 2 / 2 + bistablePotential φ uᵣ u

theorem bistableEnergy_def (φ : ℝ → ℝ) (uᵣ u : ℝ) :
    bistableEnergy φ uᵣ u = fun w ↦ w ^ 2 / 2 + bistablePotential φ uᵣ u := by rfl

@[simp, grind =]
theorem bistableEnergy_apply (φ : ℝ → ℝ) (uᵣ u w : ℝ) :
    bistableEnergy φ uᵣ u w = w ^ 2 / 2 + bistablePotential φ uᵣ u := by rfl

theorem bistableEnergy_right (φ : ℝ → ℝ) (uᵣ : ℝ) : bistableEnergy φ uᵣ uᵣ 0 = 0 := by
  simp [bistableEnergy_apply]

/-- Critical weak-friction damping threshold `c* = 2 √(φ'(uᵣ))` for `u'' + c u' + φ(u) = 0`. -/
def bistableCritDamping (φ : ℝ → ℝ) (uᵣ : ℝ) : ℝ := 2 * Real.sqrt (deriv φ uᵣ)

theorem bistableCritDamping_def (φ : ℝ → ℝ) :
    bistableCritDamping φ = fun uᵣ ↦ 2 * Real.sqrt (deriv φ uᵣ) := by rfl

@[simp, grind =]
theorem bistableCritDamping_apply (φ : ℝ → ℝ) (uᵣ : ℝ) :
    bistableCritDamping φ uᵣ = 2 * Real.sqrt (deriv φ uᵣ) := by rfl

/-- Homoclinic saddle potential energy `E_max = Φ(uₗ)`. -/
def bistableMaxEnergy (φ : ℝ → ℝ) (uₗ uᵣ : ℝ) : ℝ := bistablePotential φ uᵣ uₗ

theorem bistableMaxEnergy_def (φ : ℝ → ℝ) (uₗ : ℝ) :
    bistableMaxEnergy φ uₗ = fun uᵣ ↦ bistablePotential φ uᵣ uₗ := by rfl

@[simp, grind =]
theorem bistableMaxEnergy_apply (φ : ℝ → ℝ) (uₗ uᵣ : ℝ) :
    bistableMaxEnergy φ uₗ uᵣ = bistablePotential φ uᵣ uₗ := by rfl

end BistableHypotheses

/-! ### 2. Canonical Stress Embedding into Elasticity Shock Theory -/

section StressEmbedding

/-- Canonical wave speed `s₀ = √(φ'(uᵣ) + 1)` embedding a bistable forcing `φ` into elasticity. -/
def phiSpeed (φ : ℝ → ℝ) (uᵣ : ℝ) : ℝ := Real.sqrt (deriv φ uᵣ + 1)

theorem phiSpeed_def (φ : ℝ → ℝ) : phiSpeed φ = fun uᵣ ↦ Real.sqrt (deriv φ uᵣ + 1) := by rfl

@[simp, grind =]
theorem phiSpeed_apply (φ : ℝ → ℝ) (uᵣ : ℝ) : phiSpeed φ uᵣ = Real.sqrt (deriv φ uᵣ + 1) := by
  rfl

/-- Canonical stress `σ_φ(u) = s₀² (u - uₗ) - (φ(u) - φ(uₗ))` recovering `twForce = φ`. -/
def phiStress (φ : ℝ → ℝ) (uₗ uᵣ u : ℝ) : ℝ :=
  (phiSpeed φ uᵣ) ^ 2 * (u - uₗ) - (φ u - φ uₗ)

theorem phiStress_def (φ : ℝ → ℝ) (uₗ uᵣ : ℝ) :
    phiStress φ uₗ uᵣ = fun u ↦ (phiSpeed φ uᵣ) ^ 2 * (u - uₗ) - (φ u - φ uₗ) := by rfl

@[simp, grind =]
theorem phiStress_apply (φ : ℝ → ℝ) (uₗ uᵣ u : ℝ) :
    phiStress φ uₗ uᵣ u = (phiSpeed φ uᵣ) ^ 2 * (u - uₗ) - (φ u - φ uₗ) := by rfl

/-- Canonical right velocity `vᵣ = -s₀ (uᵣ - uₗ)` paired with `vₗ = 0`. -/
def phiVelRight (φ : ℝ → ℝ) (uₗ uᵣ : ℝ) : ℝ := -phiSpeed φ uᵣ * (uᵣ - uₗ)

theorem phiVelRight_def (φ : ℝ → ℝ) (uₗ : ℝ) :
    phiVelRight φ uₗ = fun uᵣ ↦ -phiSpeed φ uᵣ * (uᵣ - uₗ) := by rfl

@[simp, grind =]
theorem phiVelRight_apply (φ : ℝ → ℝ) (uₗ uᵣ : ℝ) :
    phiVelRight φ uₗ uᵣ = -phiSpeed φ uᵣ * (uᵣ - uₗ) := by rfl

theorem phiSpeed_pos {φ : ℝ → ℝ} {uᵣ : ℝ} (h : 0 ≤ deriv φ uᵣ) : 0 < phiSpeed φ uᵣ := by
  rw [phiSpeed_apply]; exact Real.sqrt_pos.mpr (by linarith)

theorem sq_phiSpeed {φ : ℝ → ℝ} {uᵣ : ℝ} (h : -1 ≤ deriv φ uᵣ) :
    (phiSpeed φ uᵣ) ^ 2 = deriv φ uᵣ + 1 := by
  rw [phiSpeed_apply]; exact Real.sq_sqrt (by linarith)

theorem phiStress_left (φ : ℝ → ℝ) (uₗ uᵣ : ℝ) : phiStress φ uₗ uᵣ uₗ = 0 := by
  simp [phiStress_apply]

theorem twForce_phiStress_apply {φ : ℝ → ℝ} {uₗ : ℝ} (h0 : φ uₗ = 0) (uᵣ u : ℝ) :
    twForce (phiStress φ uₗ uᵣ) uₗ (phiSpeed φ uᵣ) u = φ u := by
  simp [twForce_apply, phiStress_apply, h0]

theorem twForce_phiStress {φ : ℝ → ℝ} {uₗ : ℝ} (h0 : φ uₗ = 0) (uᵣ : ℝ) :
    twForce (phiStress φ uₗ uᵣ) uₗ (phiSpeed φ uᵣ) = φ := by
  exact funext (twForce_phiStress_apply h0 uᵣ)

theorem twPotential_phiStress {φ : ℝ → ℝ} {uₗ : ℝ} (h0 : φ uₗ = 0) (uᵣ u : ℝ) :
    twPotential (phiStress φ uₗ uᵣ) uₗ uᵣ (phiSpeed φ uᵣ) u = bistablePotential φ uᵣ u := by
  rw [twPotential_eq_integral_twForce, twForce_phiStress h0, bistablePotential_apply]

theorem twEnergy_phiStress {φ : ℝ → ℝ} {uₗ : ℝ} (h0 : φ uₗ = 0) (uᵣ u w : ℝ) :
    twEnergy (phiStress φ uₗ uᵣ) uₗ uᵣ (phiSpeed φ uᵣ) u w = bistableEnergy φ uᵣ u w := by
  rw [twEnergy_apply, twPotential_phiStress h0, bistableEnergy_apply]

theorem deriv_phiStress {φ : ℝ → ℝ} {uₗ uᵣ u : ℝ} (hφ : DifferentiableAt ℝ φ u) :
    deriv (phiStress φ uₗ uᵣ) u = (phiSpeed φ uᵣ) ^ 2 - deriv φ u := by
  have hd1 : HasDerivAt (fun x ↦ (phiSpeed φ uᵣ) ^ 2 * (x - uₗ)) ((phiSpeed φ uᵣ) ^ 2) u := by
    simpa using ((hasDerivAt_id u).sub_const uₗ).const_mul ((phiSpeed φ uᵣ) ^ 2)
  have hd2 : HasDerivAt (fun x ↦ φ x - φ uₗ) (deriv φ u) u := hφ.hasDerivAt.sub_const (φ uₗ)
  exact (HasDerivAt.sub hd1 hd2).deriv

theorem contDiffOn_phiStress {φ : ℝ → ℝ} {U : Set ℝ} {n : WithTop ℕ∞} (uₗ uᵣ : ℝ)
    (hφ : ContDiffOn ℝ n φ U) : ContDiffOn ℝ n (phiStress φ uₗ uᵣ) U := by
  exact (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)).sub (hφ.sub contDiffOn_const)

theorem weakFrictionCrit_phiStress {φ : ℝ → ℝ} {uₗ uᵣ : ℝ} (hd : 0 < deriv φ uᵣ) :
    weakFrictionCrit (phiStress φ uₗ uᵣ) uᵣ (phiSpeed φ uᵣ) = bistableCritDamping φ uᵣ := by
  have hdiff : DifferentiableAt ℝ φ uᵣ := differentiableAt_of_deriv_ne_zero hd.ne'
  rw [weakFrictionCrit_apply, deriv_phiStress hdiff, bistableCritDamping_apply]; ring_nf

theorem potentialMaxEnergy_phiStress {φ : ℝ → ℝ} {uₗ : ℝ} (h0 : φ uₗ = 0) (uᵣ : ℝ) :
    potentialMaxEnergy (phiStress φ uₗ uᵣ) uₗ uᵣ (phiSpeed φ uᵣ) = bistableMaxEnergy φ uₗ uᵣ := by
  rw [potentialMaxEnergy_apply, twPotential_phiStress h0, bistableMaxEnergy_apply]

/-- Full embedding theorem: any `HasBistableForceHyp φ uₗ uᵣ u_s` satisfies all elasticity
2-shock hypotheses via `(phiStress φ uₗ uᵣ, phiSpeed φ uᵣ, phiVelRight φ uₗ uᵣ)`. -/
theorem HasBistableForceHyp.elasticity_embedding {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) :
    IsRankineHugoniot (phiStress φ uₗ uᵣ) uₗ 0 uᵣ (phiVelRight φ uₗ uᵣ) (phiSpeed φ uᵣ) ∧
      HasLaxTwoShockCond (phiStress φ uₗ uᵣ) uₗ uᵣ (phiSpeed φ uᵣ) ∧
      HasStrictWendroffE (phiStress φ uₗ uᵣ) uₗ uᵣ (phiSpeed φ uᵣ) ∧
      HasOuterPotentialBarrier (phiStress φ uₗ uᵣ) uₗ uᵣ u_s (phiSpeed φ uᵣ) ∧
      0 < twForce (phiStress φ uₗ uᵣ) uₗ (phiSpeed φ uᵣ) u_s := by
  have hs_pos : 0 < phiSpeed φ uᵣ := phiSpeed_pos h.deriv_right_pos.le
  have hs_sq : (phiSpeed φ uᵣ) ^ 2 = deriv φ uᵣ + 1 := sq_phiSpeed (by linarith [h.deriv_right_pos])
  have hd_r : deriv (phiStress φ uₗ uᵣ) uᵣ = 1 := by
    rw [deriv_phiStress (differentiableAt_of_deriv_ne_zero h.deriv_right_pos.ne'), hs_sq]; ring
  have hd_l : deriv (phiStress φ uₗ uᵣ) uₗ = deriv φ uᵣ + 1 - deriv φ uₗ := by
    rw [deriv_phiStress (differentiableAt_of_deriv_ne_zero h.deriv_left_neg.ne), hs_sq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isRankineHugoniot_iff, phiVelRight_apply, phiStress_apply, phiStress_left,
      h.left_zero, h.right_zero]
    exact ⟨by ring, by ring⟩
  · rw [hasLaxTwoShockCond_iff, hd_r, hd_l, Real.sqrt_one]
    refine ⟨hs_pos, one_pos, ?_, ?_⟩
    · calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < phiSpeed φ uᵣ := by
          rw [phiSpeed_apply]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [h.deriv_right_pos])
    · rw [phiSpeed_apply]
      exact Real.sqrt_lt_sqrt (by linarith [h.deriv_right_pos]) (by linarith [h.deriv_left_neg])
  · rw [hasStrictWendroffE_iff]; intro u hu
    simp only [phiStress_apply, h.left_zero, sub_zero]
    linarith [h.neg_on_Ioo u hu]
  · rw [hasOuterPotentialBarrier_iff, twPotential_phiStress h.left_zero,
      twPotential_phiStress h.left_zero]
    refine ⟨h.lt_barrier, h.integral_eq, fun u hu ↦ ?_⟩
    simp only [phiStress_apply, h.left_zero, h.right_zero, sub_zero]
    linarith [h.pos_on_Ioc u ⟨hu.1, hu.2.le⟩]
  · rw [twForce_phiStress_apply h.left_zero]; exact h.pos_barrier

/-- Converse bridge: any elasticity 2-shock with `0 < twForce σ uₗ s u_s` satisfies
`HasBistableForceHyp (twForce σ uₗ s) uₗ uᵣ u_s`. Requiring `hpos_s : 0 < twForce σ uₗ s u_s`
at the closed right endpoint `u_s` is sharp because `(H_{oE})` alone permits `φ(u_s) = 0`
(`erratum_outer_barrier_endpoint_disproof` in `Errata.lean`), whereas `(H_{φ2})` of
Proposition 6 assumes `0 < φ` on `(u_+, u_s]`. -/
theorem hasBistableForceHyp_twForce {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hlu : uₗ < uᵣ) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hL : HasLaxTwoShockCond σ uₗ uᵣ s) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s) (hpos_s : 0 < twForce σ uₗ s u_s) :
    HasBistableForceHyp (twForce σ uₗ s) uₗ uᵣ u_s := by
  rw [hasBistableForceHyp_iff]
  refine ⟨hlu, hoE.1, twForce_left σ uₗ s, twForce_right_of_rh hrh,
    fun u hu ↦ hsE.twForce_neg_of_mem_Ioo hu, fun u hu ↦ ?_,
    hL.deriv_twForce_left_neg, hL.deriv_twForce_right_pos, ?_⟩
  · rcases lt_or_eq_of_le hu.2 with hlt | rfl
    · exact hoE.twForce_pos_of_mem_Ioo hrh ⟨hu.1, hlt⟩
    · exact hpos_s
  · simpa [twPotential_eq_integral_twForce] using hoE.2.1

/-- Zero-set uniqueness `(H_{φ0})` part 1 and strict potential positivity `(H_{φ0})` part 2
derived from `HasBistableForceHyp`. -/
theorem HasBistableForceHyp.eq_zero_iff_and_potential_bounds {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hφ : ContinuousOn φ (Set.Icc uₗ u_s)) :
    (∀ u ∈ Set.Icc uₗ u_s, φ u = 0 ↔ u = uₗ ∨ u = uᵣ) ∧
      (∀ u ∈ Set.Ioo uₗ u_s, u ≠ uᵣ → 0 < bistablePotential φ uᵣ u) ∧
      (∀ u ∈ Set.Ioo uₗ u_s, bistablePotential φ uᵣ u < bistableMaxEnergy φ uₗ uᵣ) := by
  obtain ⟨hrh, _, hsE, hoE, _⟩ := h.elasticity_embedding
  have hσ_cont : ContinuousOn (phiStress φ uₗ uᵣ) (Set.Icc uₗ u_s) :=
    ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub
      (hφ.sub continuousOn_const))
  refine ⟨fun u hu ↦ ⟨fun hz ↦ ?_, fun hor ↦ hor.elim (· ▸ h.left_zero) (· ▸ h.right_zero)⟩,
    fun u hu hne ↦ ?_, fun u hu ↦ ?_⟩
  · rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · exact Or.inl rfl
    · rcases lt_trichotomy u uᵣ with hlt | rfl | hgt2
      · exact False.elim ((h.neg_on_Ioo u ⟨hgt, hlt⟩).ne hz)
      · exact Or.inr rfl
      · exact False.elim ((h.pos_on_Ioc u ⟨hgt2, hu.2⟩).ne' hz)
  · rw [← twPotential_phiStress h.left_zero]
    exact twPotential_pos_of_mem_Icc_ne h.lt_mid hsE hoE hrh hσ_cont
      (Set.Ioo_subset_Icc_self hu) hne
  · rw [← twPotential_phiStress h.left_zero, ← potentialMaxEnergy_phiStress h.left_zero]
    exact twPotential_lt_max_of_mem_Ioo h.lt_mid hsE hoE hrh hσ_cont hu

/-- Existence and shift uniqueness of heteroclinic solutions `u'' + c u' + φ(u) = 0` (`c > 0`)
under `HasBistableForceHyp`. -/
theorem exists_unique_bistable_heteroclinic {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c : ℝ}
    (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 < c) :
    ∃ u : ℝ → ℝ, ODE.IsDampedSecondOrderSolution φ c u ∧
      (∀ τ, u τ ∈ Set.Ioo uₗ u_s) ∧ Tendsto u atBot (𝓝 uₗ) ∧ Tendsto u atTop (𝓝 uᵣ) ∧
      Tendsto (deriv u) atBot (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv u)) atBot (𝓝 0) ∧ Tendsto (deriv (deriv u)) atTop (𝓝 0) ∧
      ∀ w : ℝ → ℝ, ODE.IsDampedSecondOrderSolution φ c w →
        (∀ τ, w τ ∈ Set.Icc uₗ u_s) → Tendsto w atBot (𝓝 uₗ) → Tendsto w atTop (𝓝 uᵣ) →
        ∃! τ₀ : ℝ, ∀ τ, w τ = u (τ + τ₀) := by
  obtain ⟨hrh, hL, hsE, hoE, _⟩ := h.elasticity_embedding
  rw [← twForce_phiStress h.left_zero uᵣ]
  exact exists_unique_heteroclinic_ode_twoShock hU_open hU_sub (contDiffOn_phiStress uₗ uᵣ hφ)
    h.lt_mid hrh hL hsE hoE hc

end StressEmbedding

/-! ### 3. Reflected Arrangement `u_s < uᵣ < uₗ` and State Reflection `u ↦ -u` -/

section ReflectedArrangement

/-- Reflected bistable forcing hypotheses on `[u_s, uₗ]` with `u_s < uᵣ < uₗ` (used in Proposition 6
remarks at lines 1175–1179 and QHD 2-shocks in Section 4): `φ(uₗ) = φ(uᵣ) = 0`, `φ > 0` on
`(uᵣ, uₗ)`, `φ < 0` on `[u_s, uᵣ)`, `φ'(uₗ) < 0 < φ'(uᵣ)`, and `∫_{uᵣ}^{u_s} φ = ∫_{uᵣ}^{uₗ} φ`. -/
def HasReflectedBistableForceHyp (φ : ℝ → ℝ) (u_s uᵣ uₗ : ℝ) : Prop :=
  u_s < uᵣ ∧ uᵣ < uₗ ∧ φ uₗ = 0 ∧ φ uᵣ = 0 ∧
    (∀ u ∈ Set.Ioo uᵣ uₗ, 0 < φ u) ∧
    (∀ u ∈ Set.Ico u_s uᵣ, φ u < 0) ∧
    deriv φ uₗ < 0 ∧ 0 < deriv φ uᵣ ∧
    ∫ z in uᵣ..u_s, φ z = ∫ z in uᵣ..uₗ, φ z

theorem hasReflectedBistableForceHyp_def (φ : ℝ → ℝ) (u_s uᵣ uₗ : ℝ) :
    HasReflectedBistableForceHyp φ u_s uᵣ uₗ =
      (u_s < uᵣ ∧ uᵣ < uₗ ∧ φ uₗ = 0 ∧ φ uᵣ = 0 ∧
        (∀ u ∈ Set.Ioo uᵣ uₗ, 0 < φ u) ∧
        (∀ u ∈ Set.Ico u_s uᵣ, φ u < 0) ∧
        deriv φ uₗ < 0 ∧ 0 < deriv φ uᵣ ∧
        ∫ z in uᵣ..u_s, φ z = ∫ z in uᵣ..uₗ, φ z) := by rfl

@[simp, grind =]
theorem hasReflectedBistableForceHyp_iff {φ : ℝ → ℝ} {u_s uᵣ uₗ : ℝ} :
    HasReflectedBistableForceHyp φ u_s uᵣ uₗ ↔
      u_s < uᵣ ∧ uᵣ < uₗ ∧ φ uₗ = 0 ∧ φ uᵣ = 0 ∧
        (∀ u ∈ Set.Ioo uᵣ uₗ, 0 < φ u) ∧
        (∀ u ∈ Set.Ico u_s uᵣ, φ u < 0) ∧
        deriv φ uₗ < 0 ∧ 0 < deriv φ uᵣ ∧
        ∫ z in uᵣ..u_s, φ z = ∫ z in uᵣ..uₗ, φ z := by rfl

private lemma deriv_neg_comp_neg (φ : ℝ → ℝ) (z : ℝ) :
    deriv (fun y ↦ -φ (-y)) z = deriv φ (-z) := by
  by_cases h : DifferentiableAt ℝ φ (-z)
  · exact (((h.hasDerivAt.comp z (hasDerivAt_id z).neg).neg).congr_deriv (by ring)).deriv
  · have h2 : ¬ DifferentiableAt ℝ (fun y ↦ -φ (-y)) z := fun hd ↦ h (by
      have hd' : DifferentiableAt ℝ (fun y ↦ -(-φ (-y))) (-(-z)) := by
        rw [neg_neg]; exact hd.hasDerivAt.neg.differentiableAt
      have hcomp := hd'.comp (-z) (hasDerivAt_id (-z)).neg.differentiableAt
      simpa [Function.comp_def] using hcomp)
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h2]

/-- Exact equivalence between `HasReflectedBistableForceHyp φ u_s uᵣ uₗ` and
`HasBistableForceHyp (fun z ↦ -φ (-z)) (-uₗ) (-uᵣ) (-u_s)`. -/
theorem hasReflectedBistableForceHyp_iff_neg {φ : ℝ → ℝ} {u_s uᵣ uₗ : ℝ} :
    HasReflectedBistableForceHyp φ u_s uᵣ uₗ ↔
      HasBistableForceHyp (fun z ↦ -φ (-z)) (-uₗ) (-uᵣ) (-u_s) := by
  rw [hasReflectedBistableForceHyp_iff, hasBistableForceHyp_iff]
  have hint : ∀ a b : ℝ, (∫ z in (-a)..(-b), -φ (-z)) = ∫ w in a..b, φ w := fun a b ↦ by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_neg, neg_neg,
      intervalIntegral.integral_symm, neg_neg]
  simp only [neg_lt_neg_iff, neg_neg, neg_eq_zero, deriv_neg_comp_neg, hint]
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦
      ⟨h2, h1, h3, h4, fun z hz ↦ neg_neg_of_pos (h5 (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩),
        fun z hz ↦ neg_pos.mpr (h6 (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩), h7, h8, h9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦
      ⟨h2, h1, h3, h4, fun u hu ↦ by
          have hneg := h5 (-u) ⟨neg_lt_neg hu.2, neg_lt_neg hu.1⟩
          simp only [neg_neg] at hneg; linarith,
        fun u hu ↦ by
          have hpos := h6 (-u) ⟨neg_lt_neg hu.2, neg_le_neg hu.1⟩
          simp only [neg_neg] at hpos; linarith,
        h7, h8, h9⟩⟩

/-- State reflection `u ↦ -u` conjugates `u'' + c u' + φ(u) = 0` to `w'' + c w' - φ(-w) = 0`. -/
theorem isDampedSecondOrderSolution_neg_state_iff {φ : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ} :
    ODE.IsDampedSecondOrderSolution (fun z ↦ -φ (-z)) c (fun τ ↦ -u τ) ↔
      ODE.IsDampedSecondOrderSolution φ c u := by
  have mp : ∀ (g : ℝ → ℝ) (v : ℝ → ℝ), ODE.IsDampedSecondOrderSolution g c v →
      ODE.IsDampedSecondOrderSolution (fun z ↦ -g (-z)) c (fun τ ↦ -v τ) := fun g v hv ↦ by
    have hd : deriv (fun τ ↦ -v τ) = fun τ ↦ -deriv v τ :=
      funext fun τ ↦ (hv.hasDerivAt τ).neg.deriv
    intro τ; refine ⟨by rw [hd]; exact (hv.hasDerivAt τ).neg, ?_⟩
    rw [hd]; exact ((hv.hasDerivAt_deriv τ).neg).congr_deriv (by simp only [neg_neg]; ring)
  exact ⟨fun h ↦ by simpa using mp _ _ h, mp φ u⟩

/-- Existence and shift uniqueness of heteroclinic solutions `u'' + c u' + φ(u) = 0` (`c > 0`)
connecting `uₗ` at `-∞` to `uᵣ` at `+∞` inside `(u_s, uₗ)` under `HasReflectedBistableForceHyp`. -/
theorem exists_unique_reflected_bistable_heteroclinic {φ : ℝ → ℝ} {U : Set ℝ} {u_s uᵣ uₗ c : ℝ}
    (hU_open : IsOpen U) (hU_sub : Set.Icc u_s uₗ ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasReflectedBistableForceHyp φ u_s uᵣ uₗ) (hc : 0 < c) :
    ∃ u : ℝ → ℝ, ODE.IsDampedSecondOrderSolution φ c u ∧
      (∀ τ, u τ ∈ Set.Ioo u_s uₗ) ∧ Tendsto u atBot (𝓝 uₗ) ∧ Tendsto u atTop (𝓝 uᵣ) ∧
      Tendsto (deriv u) atBot (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv u)) atBot (𝓝 0) ∧ Tendsto (deriv (deriv u)) atTop (𝓝 0) ∧
      ∀ w : ℝ → ℝ, ODE.IsDampedSecondOrderSolution φ c w →
        (∀ τ, w τ ∈ Set.Icc u_s uₗ) → Tendsto w atBot (𝓝 uₗ) → Tendsto w atTop (𝓝 uᵣ) →
        ∃! τ₀ : ℝ, ∀ τ, w τ = u (τ + τ₀) := by
  let V : Set ℝ := (fun z ↦ -z) ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage continuous_neg
  have hV_sub : Set.Icc (-uₗ) (-u_s) ⊆ V := fun z hz ↦ hU_sub ⟨le_neg.mp hz.2, neg_le.mp hz.1⟩
  have hφV : ContDiffOn ℝ 1 (fun z ↦ -φ (-z)) V :=
    (hφ.comp contDiff_neg.contDiffOn fun z hz ↦ hz).neg
  obtain ⟨y, hy_sol, hy_Ioo, hy_bot, hy_top, hdy_bot, hdy_top, hddy_bot, hddy_top, huniq⟩ :=
    exists_unique_bistable_heteroclinic hV_open hV_sub hφV
      (hasReflectedBistableForceHyp_iff_neg.mp h) hc
  let u : ℝ → ℝ := fun τ ↦ -y τ
  have hu_sol : ODE.IsDampedSecondOrderSolution φ c u :=
    (isDampedSecondOrderSolution_neg_state_iff (φ := φ) (c := c) (u := u)).mp
      (by simpa [u] using hy_sol)
  have hdu : deriv u = fun τ ↦ -deriv y τ := funext fun τ ↦ (hy_sol.hasDerivAt τ).neg.deriv
  have hddu : deriv (deriv u) = fun τ ↦ -deriv (deriv y) τ :=
    funext fun τ ↦ by rw [hdu]; exact ((hy_sol.differentiable_deriv τ).hasDerivAt.neg).deriv
  refine ⟨u, hu_sol, fun τ ↦ ⟨lt_neg.mp (hy_Ioo τ).2, neg_lt.mp (hy_Ioo τ).1⟩,
    by simpa using hy_bot.neg, by simpa using hy_top.neg,
    by rw [hdu]; simpa using hdy_bot.neg, by rw [hdu]; simpa using hdy_top.neg,
    by rw [hddu]; simpa using hddy_bot.neg, by rw [hddu]; simpa using hddy_top.neg,
    fun w hw_sol hw_icc hw_bot hw_top ↦ ?_⟩
  obtain ⟨τ₀, hτ₀, huniq₀⟩ := huniq (fun τ ↦ -w τ)
    (isDampedSecondOrderSolution_neg_state_iff.mpr hw_sol)
    (fun τ ↦ ⟨neg_le_neg (hw_icc τ).2, neg_le_neg (hw_icc τ).1⟩) hw_bot.neg hw_top.neg
  exact ⟨τ₀, fun τ ↦ by have h := hτ₀ τ; dsimp [u]; linarith,
    fun τ₀' hτ₀' ↦ huniq₀ τ₀' fun τ ↦ by simp [u, hτ₀' τ]⟩

end ReflectedArrangement

/-! ### 4. Quantitative Pointwise and `L^p_loc` Rescaled Shock-Convergence Bounds -/

section ShockConvergenceBounds

private lemma integral_exp_neg_mul_le {a b k : ℝ} (hk : 0 < k) :
    ∫ x in a..b, Real.exp (-k * x) ≤ k⁻¹ * Real.exp (-k * a) := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun z ↦ -k⁻¹ * Real.exp (-k * z)) (Real.exp (-k * x)) x := fun x _ ↦ by
    refine (((hasDerivAt_id x).const_mul (-k)).exp.const_mul (-k⁻¹)).congr_deriv ?_
    simp only [id_eq]; field_simp [hk.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
  have hle : Real.exp (-k * b) ≥ 0 := (Real.exp_pos _).le
  have hinv : 0 ≤ k⁻¹ := inv_nonneg.mpr hk.le
  nlinarith

/-- Quantitative pointwise error bound for a rescaled profile `u((x - s t) / r)` (`r > 0`)
whose unscaled profile `u` satisfies two-sided exponential decay with rates `αₗ, αᵣ > 0`. -/
theorem pointwise_rescaled_shock_le {u : ℝ → ℝ} {aₗ aᵣ s r C αₗ αᵣ x t : ℝ}
    (hr : 0 < r) (hleft : ∀ τ ≤ 0, |u τ - aₗ| ≤ C * Real.exp (αₗ * τ))
    (hright : ∀ τ ≥ 0, |u τ - aᵣ| ≤ C * Real.exp (-αᵣ * τ)) :
    (|u ((x - s * t) / r) - elShockWave aₗ aᵣ s x t| ≤
      if x < s * t then C * Real.exp (αₗ * (x - s * t) / r)
      else C * Real.exp (-αᵣ * (x - s * t) / r)) := by
  split_ifs with hlt
  · rw [elShockWave_of_lt hlt]
    have h := hleft ((x - s * t) / r) (div_nonpos_of_nonpos_of_nonneg (sub_neg.mpr hlt).le hr.le)
    rwa [← mul_div_assoc] at h
  · rw [elShockWave_of_ge (not_lt.mp hlt)]
    have h := hright ((x - s * t) / r) (div_nonneg (sub_nonneg.mpr (not_lt.mp hlt)) hr.le)
    rwa [← mul_div_assoc] at h

/-- Quantitative `L^p_loc(ℝ)` error bound (`1 ≤ p < ∞`) on any compact interval `[a, b]` (`a ≤ b`)
between a rescaled traveling-wave profile `u((x - s t) / r)` and `elShockWave aₗ aᵣ s x t`. -/
theorem lp_loc_rescaled_shock_le {u : ℝ → ℝ} {aₗ aᵣ s r C αₗ αᵣ p a b t : ℝ}
    (hu_cont : Continuous u) (hr : 0 < r) (hC : 0 ≤ C) (hαₗ : 0 < αₗ) (hαᵣ : 0 < αᵣ)
    (hp : 1 ≤ p) (hab : a ≤ b)
    (hleft : ∀ τ ≤ 0, |u τ - aₗ| ≤ C * Real.exp (αₗ * τ))
    (hright : ∀ τ ≥ 0, |u τ - aᵣ| ≤ C * Real.exp (-αᵣ * τ)) :
    ∫ x in a..b, |u ((x - s * t) / r) - elShockWave aₗ aᵣ s x t| ^ p ≤
      C ^ p * (r / (p * αₗ) + r / (p * αᵣ)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let f : ℝ → ℝ := fun x ↦ |u ((x - s * t) / r) - elShockWave aₗ aᵣ s x t| ^ p
  let g : ℝ → ℝ := fun x ↦ if x < s * t
    then C ^ p * Real.exp ((p * αₗ / r) * (x - s * t))
    else C ^ p * Real.exp (-(p * αᵣ / r) * (x - s * t))
  have hfg : ∀ x, f x ≤ g x := fun x ↦ by
    have hpt := pointwise_rescaled_shock_le (s := s) (x := x) (t := t) hr hleft hright
    dsimp [f, g]; split_ifs at hpt ⊢ with hlt
    · calc |u ((x - s * t) / r) - elShockWave aₗ aᵣ s x t| ^ p
          ≤ (C * Real.exp (αₗ * (x - s * t) / r)) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) hpt hp_pos.le
        _ = C ^ p * Real.exp ((p * αₗ / r) * (x - s * t)) := by
            rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
    · calc |u ((x - s * t) / r) - elShockWave aₗ aᵣ s x t| ^ p
          ≤ (C * Real.exp (-αᵣ * (x - s * t) / r)) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) hpt hp_pos.le
        _ = C ^ p * Real.exp (-(p * αᵣ / r) * (x - s * t)) := by
            rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
  let A : ℝ := min a (s * t); let B : ℝ := max b (s * t)
  have hA_le_a : A ≤ a := min_le_left _ _; have hA_le_st : A ≤ s * t := min_le_right _ _
  have hb_le_B : b ≤ B := le_max_left _ _; have hst_le_B : s * t ≤ B := le_max_right _ _
  have sub_AB : ∀ c d, A ≤ c → c ≤ d → d ≤ B → Set.uIcc c d ⊆ Set.uIcc A B :=
    fun c d h1 h2 h3 ↦ by
      rw [Set.uIcc_of_le h2, Set.uIcc_of_le (h1.trans (h2.trans h3))]
      exact Set.Icc_subset_Icc h1 h3
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc A B)) :=
    (((continuous_abs.measurable.comp
      ((hu_cont.comp ((continuous_id.sub continuous_const).div_const r)).measurable.sub
        (measurable_elShockWave aₗ aᵣ s t))).pow_const p).aestronglyMeasurable).restrict
  have hf_bdd : ∀ x, f x ≤ C ^ p := fun x ↦ by
    refine (hfg x).trans ?_; dsimp [g]; split_ifs with hlt
    · exact mul_le_of_le_one_right (Real.rpow_nonneg hC p) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_neg.mpr hlt).le))
    · exact mul_le_of_le_one_right (Real.rpow_nonneg hC p) (Real.exp_le_one_iff.mpr
        (by nlinarith [not_lt.mp hlt, div_pos (mul_pos hp_pos hαᵣ) hr]))
  have hint_f_AB : IntervalIntegrable f volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hA_le_st.trans hst_le_B)]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C ^ p)).mono' hf_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]; exact hf_bdd x
  have hint_f_ab : IntervalIntegrable f volume a b :=
    hint_f_AB.mono_set (sub_AB a b hA_le_a hab hb_le_B)
  have hle_AB : ∫ x in a..b, f x ≤ ∫ x in A..B, f x := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_f_AB.mono_set (sub_AB A a le_rfl hA_le_a (hab.trans hb_le_B))) hint_f_ab
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_f_AB.mono_set (sub_AB A b le_rfl (hA_le_a.trans hab) hb_le_B))
      (hint_f_AB.mono_set (sub_AB b B (hA_le_a.trans hab) hb_le_B le_rfl))
    have hnn1 := intervalIntegral.integral_nonneg (μ := volume) (f := f) hA_le_a
      fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hnn2 := intervalIntegral.integral_nonneg (μ := volume) (f := f) hb_le_B
      fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    linarith
  have hsplit_AB := intervalIntegral.integral_add_adjacent_intervals
    (hint_f_AB.mono_set (sub_AB A (s * t) le_rfl hA_le_st hst_le_B))
    (hint_f_AB.mono_set (sub_AB (s * t) B hA_le_st hst_le_B le_rfl))
  let kₗ : ℝ := p * αₗ / r; let kᵣ : ℝ := p * αᵣ / r
  have hkₗ : 0 < kₗ := div_pos (mul_pos hp_pos hαₗ) hr
  have hkᵣ : 0 < kᵣ := div_pos (mul_pos hp_pos hαᵣ) hr
  have hleft_int : ∫ x in A..(s * t), f x ≤ C ^ p * (r / (p * αₗ)) := by
    have hint_rhs : IntervalIntegrable (fun x ↦ C ^ p * Real.exp (kₗ * (x - s * t)))
        volume A (s * t) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable A (s * t))
    have hmono : ∫ x in A..(s * t), f x ≤
        ∫ x in A..(s * t), C ^ p * Real.exp (kₗ * (x - s * t)) := by
      refine intervalIntegral.integral_mono_ae_restrict hA_le_st
        (hint_f_AB.mono_set (sub_AB A (s * t) le_rfl hA_le_st hst_le_B)) hint_rhs ?_
      have hne : ∀ᵐ x ∂(volume.restrict (Set.Icc A (s * t))), x ≠ s * t := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with x hx hne'
      have hlt : x < s * t := lt_of_le_of_ne hx.2 hne'
      have h := hfg x; dsimp [g] at h; simp only [hlt, ↓reduceIte] at h; exact h
    have heq_sub : ∫ x in A..(s * t), Real.exp (kₗ * (x - s * t)) =
        ∫ y in (0 : ℝ)..(s * t - A), Real.exp (-kₗ * y) := by
      have heq_fn : (fun x ↦ Real.exp (kₗ * (x - s * t))) =
          fun x ↦ Real.exp (-kₗ * (s * t - x)) := funext fun x ↦ by ring_nf
      rw [heq_fn, intervalIntegral.integral_comp_sub_left (fun y ↦ Real.exp (-kₗ * y)) (s * t),
        sub_self]
    calc ∫ x in A..(s * t), f x
        ≤ C ^ p * ∫ x in A..(s * t), Real.exp (kₗ * (x - s * t)) := by
          rwa [intervalIntegral.integral_const_mul] at hmono
      _ = C ^ p * ∫ y in (0 : ℝ)..(s * t - A), Real.exp (-kₗ * y) := by rw [heq_sub]
      _ ≤ C ^ p * (kₗ⁻¹ * Real.exp (-kₗ * 0)) := mul_le_mul_of_nonneg_left
          (integral_exp_neg_mul_le hkₗ) (Real.rpow_nonneg hC p)
      _ = C ^ p * (r / (p * αₗ)) := by dsimp [kₗ]; simp [inv_div]
  have hright_int : ∫ x in (s * t)..B, f x ≤ C ^ p * (r / (p * αᵣ)) := by
    have hint_rhs : IntervalIntegrable (fun x ↦ C ^ p * Real.exp (-kᵣ * (x - s * t)))
        volume (s * t) B :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable (s * t) B)
    have hmono : ∫ x in (s * t)..B, f x ≤
        ∫ x in (s * t)..B, C ^ p * Real.exp (-kᵣ * (x - s * t)) := by
      refine intervalIntegral.integral_mono_on hst_le_B
        (hint_f_AB.mono_set (sub_AB (s * t) B hA_le_st hst_le_B le_rfl)) hint_rhs
        fun x hx ↦ ?_
      have hnl : ¬ x < s * t := not_lt.mpr hx.1
      have h := hfg x; dsimp [g] at h; simp only [hnl, ↓reduceIte] at h; exact h
    have heq_sub : ∫ x in (s * t)..B, Real.exp (-kᵣ * (x - s * t)) =
        ∫ y in (0 : ℝ)..(B - s * t), Real.exp (-kᵣ * y) := by
      simpa [sub_self] using intervalIntegral.integral_comp_sub_right
        (fun y ↦ Real.exp (-kᵣ * y)) (s * t) (a := s * t) (b := B)
    calc ∫ x in (s * t)..B, f x
        ≤ C ^ p * ∫ x in (s * t)..B, Real.exp (-kᵣ * (x - s * t)) := by
          rwa [intervalIntegral.integral_const_mul] at hmono
      _ = C ^ p * ∫ y in (0 : ℝ)..(B - s * t), Real.exp (-kᵣ * y) := by rw [heq_sub]
      _ ≤ C ^ p * (kᵣ⁻¹ * Real.exp (-kᵣ * 0)) := mul_le_mul_of_nonneg_left
          (integral_exp_neg_mul_le hkᵣ) (Real.rpow_nonneg hC p)
      _ = C ^ p * (r / (p * αᵣ)) := by dsimp [kᵣ]; simp [inv_div]
  linarith

end ShockConvergenceBounds

end Papers.arxiv_2301_00197
