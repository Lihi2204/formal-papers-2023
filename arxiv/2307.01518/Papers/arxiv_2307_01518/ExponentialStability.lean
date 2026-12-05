module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemdar Hasanov, "Exponential stability of
   Euler-Bernoulli beam under boundary controls in rotation and angular velocity",
   arXiv:2307.01518 (v1), https://arxiv.org/abs/2307.01518v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2307_01518.LyapunovBounds

/-!
# Exponential Stability Estimate and Parameter Dependence (`Section 3`)

This module proves the Lyapunov equivalence inequalities, the differential inequality for the
perturbed Lyapunov functional `ℒ(t) = ℰ(t) + λ 𝒥(t)`, the uniform exponential energy decay
estimate `ℰ(t) ≤ M e^{-σ t} ℰ(0)` (`Theorem-2`), and the parameter monotonicity properties
(`Remark-1`, `Remark-4`) for `arXiv:2307.01518v1`.

## Main declarations

* `Papers.arxiv_2307_01518.lyapunov_equivalence`: two-sided energy equivalence
  `(1 - β₀ λ) ℰ(t) ≤ ℒ(t) ≤ (1 + β₁ λ) ℰ(t)`.
* `Papers.arxiv_2307_01518.lyapunov_deriv`: exact time derivative `dℒ(t)/dt` along a regular
  solution of `(1)` (`(23)`).
* `Papers.arxiv_2307_01518.lyapunov_exp_decay`: exponential decay `ℒ(t) ≤ e^{-σ t} ℒ(0)` of the
  Lyapunov functional.
* `Papers.arxiv_2307_01518.exponential_stability`: main uniform exponential stability estimate
  `ℰ(t) ≤ M e^{-σ t} ℰ(0)` (`Theorem-2`, `(20)`–`(21)`).
* `Papers.arxiv_2307_01518.betaOne_mono_ka`, `Papers.arxiv_2307_01518.decayRate_anti_betaOne`:
  dependence of `β₁` and the guaranteed decay rate `σ` on boundary damping parameters
  (`Remark-4`).

## Source correspondence

* Section 3: `Theorem-2` (`(18)`–`(24)`), `Remark-4`.
* Section 2: `Remark-1` (monotonicity with respect to boundary spring and damper gains).

## Formalization Notes

* In the proof of `Theorem-2` (`AH-arXiv-Decay2023_F3_.tex`, lines 454–460), `γ₁` appears as a
  typographical misprint for `β₁`, and the intermediate bound `ℒ(t) ≤ e^{-σ t} ℰ(0)` omits the
  factor `1 + β₁ λ` from `ℒ(0) ≤ (1 + β₁ λ) ℰ(0)`; dividing `ℒ(t) ≤ (1 + β₁ λ) e^{-σ t} ℰ(0)`
  by `1 - β₀ λ > 0` recovers the exact stated estimate `(20)` with `M = (1 + β₁ λ) / (1 - β₀ λ)`.
-/

@[expose] public section

namespace Papers.arxiv_2307_01518

open MeasureTheory Set Filter Function
open scoped Topology Interval

/-- Two-sided equivalence `(1 - β₀ λ) ℰ(t) ≤ ℒ(t) ≤ (1 + β₁ λ) ℰ(t)` between the perturbed
Lyapunov functional `ℒ(t) = ℰ(t) + λ 𝒥(t)` and the total energy `ℰ(t)` for `0 ≤ λ < 1 / β₀`. -/
theorem lyapunov_equivalence {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    {lam : ℝ} (hlam_nn : 0 ≤ lam) (hlam_lt : lam < 1 / betaZero B)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < 1 - betaZero B * lam ∧
    0 < 1 + betaOne B * lam ∧
    (1 - betaZero B * lam) * totalEnergy B u t ≤ lyapunovFunctional B lam u t ∧
    lyapunovFunctional B lam u t ≤ (1 + betaOne B * lam) * totalEnergy B u t := by
  obtain ⟨hlow, hupp⟩ := auxFunctional_bounds hsol ht
  have hβ0 : 0 < betaZero B := betaZero_pos B
  have hβ1 : 0 < betaOne B := betaOne_pos B
  have h1 : 0 < 1 - betaZero B * lam := by
    have hmul : betaZero B * lam < 1 := by
      have := (lt_div_iff₀' hβ0).1 hlam_lt
      linarith
    linarith
  have h2 : 0 < 1 + betaOne B * lam := by positivity
  have h3 : (1 - betaZero B * lam) * totalEnergy B u t ≤ lyapunovFunctional B lam u t := by
    rw [lyapunovFunctional_def]
    have hmul : lam * (-betaZero B * totalEnergy B u t) ≤ lam * auxFunctional B u t :=
      mul_le_mul_of_nonneg_left hlow hlam_nn
    linarith
  have h4 : lyapunovFunctional B lam u t ≤ (1 + betaOne B * lam) * totalEnergy B u t := by
    rw [lyapunovFunctional_def]
    have hmul : lam * auxFunctional B u t ≤ lam * (betaOne B * totalEnergy B u t) :=
      mul_le_mul_of_nonneg_left hupp hlam_nn
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-- Exact time derivative `(23)` of the Lyapunov functional `ℒ(t) = ℰ(t) + λ 𝒥(t)` along a
regular solution of `(1)` for `t ∈ [0, T]`. -/
theorem lyapunov_deriv {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    (lam : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (lyapunovFunctional B lam u)
      (-(∫ x in (0 : ℝ)..B.len, (B.damping x - 2 * lam * B.mass x) * (dt u x t) ^ 2) -
        2 * lam * totalEnergy B u t -
        B.kaLeft * (dxt u 0 t) ^ 2 -
        B.kaRight * (dxt u B.len t) ^ 2) t := by
  have hu : ContDiff ℝ 4 (uncurry u) := hsol.2.1
  have hdE := energy_deriv hsol ht
  have hdJ := auxFunctional_deriv hsol ht
  have hcomb := hdE.add (hdJ.const_mul lam)
  have hi1 : IntervalIntegrable (fun x ↦ B.damping x * (dt u x t) ^ 2) volume 0 B.len :=
    (B.damping_contDiff.continuous.mul
      ((contDiff_left (contDiff_dt hu) t).continuous.pow 2)).intervalIntegrable 0 B.len
  have hi2 : IntervalIntegrable (fun x ↦ (2 * lam) * (B.mass x * (dt u x t) ^ 2))
      volume 0 B.len :=
    (continuous_const.mul (B.mass_contDiff.continuous.mul
      ((contDiff_left (contDiff_dt hu) t).continuous.pow 2))).intervalIntegrable 0 B.len
  have hint_sub :
      (∫ x in (0 : ℝ)..B.len, (B.damping x - 2 * lam * B.mass x) * (dt u x t) ^ 2) =
      (∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x t) ^ 2) -
        2 * lam * (∫ x in (0 : ℝ)..B.len, B.mass x * (dt u x t) ^ 2) := by
    have hpt :
        (∫ x in (0 : ℝ)..B.len, (B.damping x - 2 * lam * B.mass x) * (dt u x t) ^ 2) =
        ∫ x in (0 : ℝ)..B.len,
          (B.damping x * (dt u x t) ^ 2 - (2 * lam) * (B.mass x * (dt u x t) ^ 2)) :=
      intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hpt, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  convert hcomb using 1
  · ext s; rfl
  · rw [hint_sub]
    ring

/-- Differential inequality `dℒ(t)/dt + σ ℒ(t) ≤ 0` on `[0, T]` when
`0 < λ < 1 / β₀` and `λ ≤ γ m₀ / (2 m₁)` (`(24)`). -/
theorem lyapunov_deriv_add_decayRate_mul_nonpos {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / betaZero B)
    (hlam_damp : lam ≤ B.gamma * B.massMin / (2 * B.massMax))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ L' : ℝ,
      HasDerivAt (lyapunovFunctional B lam u) L' t ∧
      L' + decayRate B lam * lyapunovFunctional B lam u t ≤ 0 := by
  let L' :=
    -(∫ x in (0 : ℝ)..B.len, (B.damping x - 2 * lam * B.mass x) * (dt u x t) ^ 2) -
      2 * lam * totalEnergy B u t -
      B.kaLeft * (dxt u 0 t) ^ 2 -
      B.kaRight * (dxt u B.len t) ^ 2
  refine ⟨L', lyapunov_deriv hsol lam ht, ?_⟩
  have h2lam_le_gamma : 2 * lam ≤ B.gamma := by
    have hm1 : 0 < B.massMax := B.massMax_pos
    have hm0 : 0 < B.massMin := B.massMin_pos
    have h0 : (0 : ℝ) ∈ Icc 0 B.len := ⟨le_rfl, B.len_pos.le⟩
    have hm0_le_m1 : B.massMin ≤ B.massMax :=
      (B.mass_bounds 0 h0).1.trans (B.mass_bounds 0 h0).2
    have hmul : lam * (2 * B.massMax) ≤ B.gamma * B.massMin :=
      (le_div_iff₀ (by positivity)).1 hlam_damp
    have hgamma_nn : 0 ≤ B.gamma := B.gamma_nonneg
    nlinarith
  have hdamp_int_nn :
      0 ≤ ∫ x in (0 : ℝ)..B.len, (B.damping x - 2 * lam * B.mass x) * (dt u x t) ^ 2 := by
    apply intervalIntegral.integral_nonneg B.len_pos.le
    intro x hx
    have hm_nn : 0 ≤ B.mass x := B.mass_nonneg hx
    have hμ_eq : B.damping x = B.gamma * B.mass x := B.damping_eq x hx
    have hcoef : 0 ≤ B.damping x - 2 * lam * B.mass x := by
      rw [hμ_eq]
      nlinarith
    exact mul_nonneg hcoef (sq_nonneg _)
  have hkaL_nn : 0 ≤ B.kaLeft * (dxt u 0 t) ^ 2 :=
    mul_nonneg B.kaLeft_nonneg (sq_nonneg _)
  have hkaR_nn : 0 ≤ B.kaRight * (dxt u B.len t) ^ 2 :=
    mul_nonneg B.kaRight_nonneg (sq_nonneg _)
  have hstep1 : L' + 2 * lam * totalEnergy B u t ≤ 0 := by
    dsimp only [L']
    linarith
  obtain ⟨_, hden_pos, _, hL_upper⟩ := lyapunov_equivalence hsol hlam_pos.le hlam_lt ht
  have hσ_mul : decayRate B lam * lyapunovFunctional B lam u t ≤ 2 * lam * totalEnergy B u t := by
    rw [decayRate_def]
    have hσ_nn : 0 ≤ (2 * lam) / (1 + betaOne B * lam) :=
      div_nonneg (by positivity) hden_pos.le
    calc
      ((2 * lam) / (1 + betaOne B * lam)) * lyapunovFunctional B lam u t
        ≤ ((2 * lam) / (1 + betaOne B * lam)) * ((1 + betaOne B * lam) * totalEnergy B u t) :=
          mul_le_mul_of_nonneg_left hL_upper hσ_nn
      _ = 2 * lam * totalEnergy B u t := by
          have hne : 1 + betaOne B * lam ≠ 0 := hden_pos.ne'
          rw [div_mul_eq_mul_div, ← mul_assoc, mul_comm (2 * lam), mul_assoc,
            mul_div_cancel_left₀ _ hne]
  linarith

/-- Exponential decay `ℒ(t) ≤ e^{-σ t} ℒ(0)` of the perturbed Lyapunov functional on `[0, T]`. -/
theorem lyapunov_exp_decay {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / betaZero B)
    (hlam_damp : lam ≤ B.gamma * B.massMin / (2 * B.massMax))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    lyapunovFunctional B lam u t ≤
      Real.exp (-decayRate B lam * t) * lyapunovFunctional B lam u 0 := by
  let σ := decayRate B lam
  let g : ℝ → ℝ := fun s ↦ Real.exp (σ * s) * lyapunovFunctional B lam u s
  have hg_hasDeriv : ∀ s ∈ Icc 0 T,
      ∃ g' : ℝ, HasDerivAt g g' s ∧ g' ≤ 0 := by
    intro s hs
    obtain ⟨L', hL', hL'_ineq⟩ :=
      lyapunov_deriv_add_decayRate_mul_nonpos hsol hlam_pos hlam_lt hlam_damp hs
    have hexp : HasDerivAt (fun τ ↦ Real.exp (σ * τ)) (Real.exp (σ * s) * σ) s := by
      have hlin : HasDerivAt (fun τ ↦ σ * τ) σ s := by
        simpa using (hasDerivAt_id s).const_mul σ
      simpa [mul_comm] using hlin.exp
    have hprod : HasDerivAt g
        ((Real.exp (σ * s) * σ) * lyapunovFunctional B lam u s + Real.exp (σ * s) * L') s :=
      hexp.mul hL'
    refine ⟨(Real.exp (σ * s) * σ) * lyapunovFunctional B lam u s + Real.exp (σ * s) * L',
      hprod, ?_⟩
    have hfac : (Real.exp (σ * s) * σ) * lyapunovFunctional B lam u s + Real.exp (σ * s) * L' =
        Real.exp (σ * s) * (L' + σ * lyapunovFunctional B lam u s) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hL'_ineq
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    intro s hs
    obtain ⟨g', hg', _⟩ := hg_hasDeriv s hs
    exact hg'.continuousAt.continuousWithinAt
  have hg_anti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv g) (convex_Icc 0 T) hg_cont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨g', hg', _⟩ := hg_hasDeriv s (Ioo_subset_Icc_self hs)
      rw [hg'.deriv]
      exact hg'.hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨_, hg', hg'_le⟩ := hg_hasDeriv s (Ioo_subset_Icc_self hs)
      rw [hg'.deriv]
      exact hg'_le
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.1.le⟩
  have hgt_le : g t ≤ g 0 := hg_anti h0 ht ht.1
  have hg0 : g 0 = lyapunovFunctional B lam u 0 := by
    dsimp only [g]
    simp
  rw [hg0] at hgt_le
  have hexp_pos : 0 < Real.exp (-σ * t) := Real.exp_pos _
  calc
    lyapunovFunctional B lam u t
      = Real.exp (-σ * t) * (Real.exp (σ * t) * lyapunovFunctional B lam u t) := by
          rw [← mul_assoc, ← Real.exp_add]
          have hzero : -σ * t + σ * t = 0 := by ring
          rw [hzero, Real.exp_zero, one_mul]
    _ = Real.exp (-σ * t) * g t := rfl
    _ ≤ Real.exp (-σ * t) * lyapunovFunctional B lam u 0 :=
          mul_le_mul_of_nonneg_left hgt_le hexp_pos.le

/-- Positivity of the viscous damping proportionality constant `γ > 0` implied by the penalty
interval `0 < λ < γ m₀ / (2 m₁)` in `(21)`. -/
theorem gamma_pos_of_lam_lt {B : EulerBernoulliBeam} {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < B.gamma * B.massMin / (2 * B.massMax)) :
    0 < B.gamma := by
  have hm1 : 0 < B.massMax := B.massMax_pos
  have hm0 : 0 < B.massMin := B.massMin_pos
  have hmul : lam * (2 * B.massMax) < B.gamma * B.massMin :=
    (lt_div_iff₀ (by positivity)).1 hlam_lt
  have hprod : 0 < B.gamma * B.massMin := by
    have : 0 < lam * (2 * B.massMax) := by positivity
    linarith
  exact pos_of_mul_pos_left hprod hm0.le

/-- **Theorem 2** (`Theorem-2`, `(20)`–`(21)`): Uniform exponential stability of the
non-homogeneous Euler-Bernoulli beam `(1)` under rotational spring and angular-velocity damper
boundary controls:
`ℰ(t) ≤ M e^{-σ t} ℰ(0)` for all `t ∈ [0, T]`, where
`M = (1 + β₁ λ) / (1 - β₀ λ) > 0`, `σ = 2 λ / (1 + β₁ λ) > 0`, and
`0 < λ < min(1 / β₀, γ m₀ / (2 m₁))`. -/
theorem exponential_stability {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_lt : lam < min (1 / betaZero B) (B.gamma * B.massMin / (2 * B.massMax)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    totalEnergy B u t ≤
      decayAmplitude B lam * Real.exp (-decayRate B lam * t) * initialEnergy B u₀ u₁ := by
  have hlam_β0 : lam < 1 / betaZero B := (lt_min_iff.1 hlam_lt).1
  have hlam_damp : lam ≤ B.gamma * B.massMin / (2 * B.massMax) := (lt_min_iff.1 hlam_lt).2.le
  obtain ⟨hlow_pos, hupp_pos, hL_low_t, _⟩ := lyapunov_equivalence hsol hlam_pos.le hlam_β0 ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.1.le⟩
  obtain ⟨_, _, _, hL_upp_0⟩ := lyapunov_equivalence hsol hlam_pos.le hlam_β0 h0
  have hdec := lyapunov_exp_decay hsol hlam_pos hlam_β0 hlam_damp ht
  rw [totalEnergy_zero hsol] at hL_upp_0
  have hexp_nn : 0 ≤ Real.exp (-decayRate B lam * t) := (Real.exp_pos _).le
  have h1 : (1 - betaZero B * lam) * totalEnergy B u t ≤
      (1 + betaOne B * lam) * Real.exp (-decayRate B lam * t) * initialEnergy B u₀ u₁ := by
    calc
      (1 - betaZero B * lam) * totalEnergy B u t
        ≤ lyapunovFunctional B lam u t := hL_low_t
      _ ≤ Real.exp (-decayRate B lam * t) * lyapunovFunctional B lam u 0 := hdec
      _ ≤ Real.exp (-decayRate B lam * t) *
            ((1 + betaOne B * lam) * initialEnergy B u₀ u₁) :=
          mul_le_mul_of_nonneg_left hL_upp_0 hexp_nn
      _ = (1 + betaOne B * lam) * Real.exp (-decayRate B lam * t) * initialEnergy B u₀ u₁ := by
          ring
  have hdiv := (div_le_div_iff_of_pos_right hlow_pos).2 h1
  have hcancel : (1 - betaZero B * lam) * totalEnergy B u t / (1 - betaZero B * lam) =
      totalEnergy B u t :=
    mul_div_cancel_left₀ _ hlow_pos.ne'
  rw [hcancel] at hdiv
  rw [decayAmplitude_def]
  calc
    totalEnergy B u t
      ≤ ((1 + betaOne B * lam) * Real.exp (-decayRate B lam * t) * initialEnergy B u₀ u₁) /
          (1 - betaZero B * lam) := hdiv
    _ = (1 + betaOne B * lam) / (1 - betaZero B * lam) *
          Real.exp (-decayRate B lam * t) * initialEnergy B u₀ u₁ := by ring

/-- **Remark 1 (spring monotonicity)** (`Remark-1`): Increasing the boundary torsional spring
constants `k_r⁻, k_r⁺` increases the total energy `ℰ(t)` for a fixed beam state `(u, t)`. -/
theorem totalEnergy_mono_kr {B₁ B₂ : EulerBernoulliBeam}
    (hlen : B₁.len = B₂.len) (hm : B₁.mass = B₂.mass) (hr : B₁.rigidity = B₂.rigidity)
    (hkl : B₁.krLeft ≤ B₂.krLeft) (hkr : B₁.krRight ≤ B₂.krRight)
    (u : ℝ → ℝ → ℝ) (t : ℝ) :
    totalEnergy B₁ u t ≤ totalEnergy B₂ u t := by
  rw [totalEnergy_def, totalEnergy_def, hlen, hm, hr]
  have h1 : (1 / 2 : ℝ) * B₁.krLeft * (dx u 0 t) ^ 2 ≤
      (1 / 2 : ℝ) * B₂.krLeft * (dx u 0 t) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkl (by norm_num)) (sq_nonneg _)
  have h2 : (1 / 2 : ℝ) * B₁.krRight * (dx u B₂.len t) ^ 2 ≤
      (1 / 2 : ℝ) * B₂.krRight * (dx u B₂.len t) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkr (by norm_num)) (sq_nonneg _)
  linarith

/-- **Remark 4 (monotonicity of `β₁` in damper gains)** (`Remark-4`): When geometric and
mass/rigidity bounds coincide, increasing `μ₁, k_a⁻, k_a⁺` increases the upper equivalence
constant `β₁`. -/
theorem betaOne_mono_damping {B₁ B₂ : EulerBernoulliBeam}
    (hlen : B₁.len = B₂.len) (hm1 : B₁.massMax = B₂.massMax)
    (hr0 : B₁.rigidityMin = B₂.rigidityMin)
    (hμ : B₁.dampingMax ≤ B₂.dampingMax)
    (hkal : B₁.kaLeft ≤ B₂.kaLeft) (hkar : B₁.kaRight ≤ B₂.kaRight) :
    betaOne B₁ ≤ betaOne B₂ := by
  have hβ0 : betaZero B₁ = betaZero B₂ := by
    rw [betaZero_def, betaZero_def, hlen, hm1, hr0]
  rw [betaOne_def, betaOne_def, hβ0, hlen, hm1, hr0]
  have hβ0_nn : 0 ≤ betaZero B₂ := (betaZero_pos B₂).le
  have hsqrt_nn : 0 ≤ 1 / Real.sqrt (B₂.massMax * B₂.rigidityMin) := by positivity
  have hlen_sq_nn : 0 ≤ B₂.len ^ 2 := sq_nonneg _
  have htwo_len_nn : 0 ≤ 2 / B₂.len := div_nonneg (by norm_num) B₂.len_pos.le
  have h1 : B₂.len ^ 2 * B₁.dampingMax ≤ B₂.len ^ 2 * B₂.dampingMax :=
    mul_le_mul_of_nonneg_left hμ hlen_sq_nn
  have h2 : (2 / B₂.len) * (B₁.kaLeft + B₁.kaRight) ≤
      (2 / B₂.len) * (B₂.kaLeft + B₂.kaRight) :=
    mul_le_mul_of_nonneg_left (add_le_add hkal hkar) htwo_len_nn
  have h3 : (1 / Real.sqrt (B₂.massMax * B₂.rigidityMin)) *
      (B₂.len ^ 2 * B₁.dampingMax + (2 / B₂.len) * (B₁.kaLeft + B₁.kaRight)) ≤
      (1 / Real.sqrt (B₂.massMax * B₂.rigidityMin)) *
      (B₂.len ^ 2 * B₂.dampingMax + (2 / B₂.len) * (B₂.kaLeft + B₂.kaRight)) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) hsqrt_nn
  exact mul_le_mul_of_nonneg_left (add_le_add_right h3 1) hβ0_nn

/-- **Remark 4 (antitonicity of guaranteed decay rate `σ` in `β₁`)** (`Remark-4`, Section 4):
For a fixed penalty parameter `λ > 0`, larger `β₁` yields a smaller guaranteed decay rate
`σ = 2 λ / (1 + β₁ λ)`. -/
theorem decayRate_anti_betaOne {B₁ B₂ : EulerBernoulliBeam}
    (hβ : betaOne B₁ ≤ betaOne B₂) {lam : ℝ} (hlam_pos : 0 < lam) :
    decayRate B₂ lam ≤ decayRate B₁ lam := by
  rw [decayRate_def, decayRate_def]
  have hden1 : 0 < 1 + betaOne B₁ * lam := by
    have := betaOne_pos B₁
    positivity
  have hle : 1 + betaOne B₁ * lam ≤ 1 + betaOne B₂ * lam := by
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) hden1 hle

end Papers.arxiv_2307_01518
