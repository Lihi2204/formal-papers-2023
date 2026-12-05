module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.ContinuousTravellingWaves

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Discrete Wave Travelling Waves and Fourier Travelling-Wave Locator

This module formalizes the travelling-wave dispersion analysis of the 5-point discrete wave
equation (`SymmetricCriticality.tex` `rem:DiscreteWaveTW`) and the discrete truncated Fourier
travelling-wave locator ansatz and $L^2$ unit-normalization penalty (`NumericalExperiments.tex`
Section 6.1, `eq:fTWFinder`).

## Main declarations

* `Papers.arxiv_2308_05082.discreteWaveOperator`,
  `Papers.arxiv_2308_05082.discreteWaveOperator_waveFourierProfile`,
  `Papers.arxiv_2308_05082.discreteWaveTravellingWave_solves`,
  `Papers.arxiv_2308_05082.discreteWaveTravellingWave_iff`,
  `Papers.arxiv_2308_05082.discreteWaveTravellingWave_exists`: exact dispersion relation and
  non-vacuity witness for the 5-point discrete wave equation (`rem:DiscreteWaveTW`).
* `Papers.arxiv_2308_05082.twLocatorProfile`,
  `Papers.arxiv_2308_05082.twLocatorProfile_periodic`,
  `Papers.arxiv_2308_05082.twLocatorProfile_real_eq_sum_cos`,
  `Papers.arxiv_2308_05082.discreteTWL2NormSq`,
  `Papers.arxiv_2308_05082.discreteTWUnitPenalty_eq_zero_iff`,
  `Papers.arxiv_2308_05082.discreteTWL2NormSq_ne_zero_of_unit`: truncated Fourier travelling-wave
  locator ansatz and $L^2$ normalization penalty (`eq:fTWFinder`).

## Source correspondence

* `SymmetricCriticality.tex`: `rem:DiscreteWaveTW` (lines 75–92).
* `NumericalExperiments.tex`: Section 6.1 (`eq:fTWFinder`, lines 77–87).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_05082

/-! ### 1. Discrete Wave Equation Travelling Waves (`rem:DiscreteWaveTW`) -/

section DiscreteWaveEquation

/-- The 5-point discrete linear wave operator of `eq:DELWave2d` with quadratic potential
$V(u) = \frac{1}{2} u^2$:
$\frac{u(t-\Delta t, x) - 2 u(t, x) + u(t+\Delta t, x)}{\Delta t^2} -
\frac{u(t, x-\Delta x) - 2 u(t, x) + u(t, x+\Delta x)}{\Delta x^2} + u(t, x)$. -/
noncomputable def discreteWaveOperator (dt dx : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (u (t - dt) x - 2 * u t x + u (t + dt) x) / dt ^ 2 -
    (u t (x - dx) - 2 * u t x + u t (x + dx)) / dx ^ 2 + u t x

theorem discreteWaveOperator_def (dt dx : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    discreteWaveOperator dt dx u t x =
      (u (t - dt) x - 2 * u t x + u (t + dt) x) / dt ^ 2 -
        (u t (x - dx) - 2 * u t x + u t (x + dx)) / dx ^ 2 + u t x :=
  rfl

private theorem waveFourierProfile_second_diff (κ α₁ α₂ ξ δ : ℝ) :
    waveFourierProfile κ α₁ α₂ (ξ - δ) - 2 * waveFourierProfile κ α₁ α₂ ξ +
        waveFourierProfile κ α₁ α₂ (ξ + δ) =
      2 * (Real.cos (κ * δ) - 1) * waveFourierProfile κ α₁ α₂ ξ := by
  rw [waveFourierProfile_def, waveFourierProfile_def, waveFourierProfile_def]
  have h1 : κ * (ξ - δ) = κ * ξ - κ * δ := by ring
  have h2 : κ * (ξ + δ) = κ * ξ + κ * δ := by ring
  rw [h1, h2, Real.sin_sub, Real.sin_add, Real.cos_sub, Real.cos_add]
  ring

/-- Action of the 5-point discrete wave operator on a Fourier travelling wave
$u(t, x) = f(x - c t)$: it scales $u(t, x)$ by the discrete dispersion symbol. -/
theorem discreteWaveOperator_waveFourierProfile (dt dx κ c α₁ α₂ t x : ℝ) :
    discreteWaveOperator dt dx (fun τ y ↦ waveFourierProfile κ α₁ α₂ (y - c * τ)) t x =
      (2 * (Real.cos (κ * c * dt) - 1) / dt ^ 2 -
        2 * (Real.cos (κ * dx) - 1) / dx ^ 2 + 1) *
        waveFourierProfile κ α₁ α₂ (x - c * t) := by
  rw [discreteWaveOperator_def]
  have ht1 : x - c * (t - dt) = (x - c * t) + c * dt := by ring
  have ht2 : x - c * (t + dt) = (x - c * t) - c * dt := by ring
  have hx1 : (x - dx) - c * t = (x - c * t) - dx := by ring
  have hx2 : (x + dx) - c * t = (x - c * t) + dx := by ring
  rw [ht1, ht2, hx1, hx2]
  have htd : waveFourierProfile κ α₁ α₂ (x - c * t + c * dt) -
        2 * waveFourierProfile κ α₁ α₂ (x - c * t) +
        waveFourierProfile κ α₁ α₂ (x - c * t - c * dt) =
      2 * (Real.cos (κ * c * dt) - 1) * waveFourierProfile κ α₁ α₂ (x - c * t) := by
    have h := waveFourierProfile_second_diff κ α₁ α₂ (x - c * t) (c * dt)
    have hmul : κ * (c * dt) = κ * c * dt := by ring
    rw [hmul] at h
    linarith
  have hxd := waveFourierProfile_second_diff κ α₁ α₂ (x - c * t) dx
  rw [htd, hxd]
  ring

/-- Exact discrete wave travelling-wave sufficiency (`rem:DiscreteWaveTW`): if $\Delta t,
\Delta x > 0$, $b > 0$, $m \in \mathbb{Z} \setminus \{0\}$, $\kappa = 2\pi m / b$, and
$\cos(\kappa c \Delta t) = 1 - \frac{\Delta t^2}{2} +
\frac{\Delta t^2}{\Delta x^2}(\cos(\kappa \Delta x) - 1)$, then
$u(t, x) = \alpha_1 \sin(\kappa(x - c t)) + \alpha_2 \cos(\kappa(x - c t))$ solves the
5-point discrete wave equation identically for all $t, x \in \mathbb{R}$. -/
theorem discreteWaveTravellingWave_solves {dt dx b c : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (m : ℤ) (α₁ α₂ : ℝ)
    (hdisp : Real.cos (2 * Real.pi * (m : ℝ) / b * c * dt) =
      1 - dt ^ 2 / 2 + dt ^ 2 / dx ^ 2 * (Real.cos (2 * Real.pi * (m : ℝ) / b * dx) - 1))
    (t x : ℝ) :
    discreteWaveOperator dt dx
      (fun τ y ↦ waveFourierProfile (2 * Real.pi * (m : ℝ) / b) α₁ α₂ (y - c * τ)) t x = 0 := by
  rw [discreteWaveOperator_waveFourierProfile]
  have hsym : 2 * (Real.cos (2 * Real.pi * (m : ℝ) / b * c * dt) - 1) / dt ^ 2 -
      2 * (Real.cos (2 * Real.pi * (m : ℝ) / b * dx) - 1) / dx ^ 2 + 1 = 0 := by
    rw [hdisp]
    field_simp [hdt.ne', hdx.ne']
    ring
  rw [hsym, zero_mul]

/-- Necessary and sufficient dispersion relation for `rem:DiscreteWaveTW`: for a nontrivial
Fourier profile $(\alpha_1, \alpha_2) \neq (0, 0)$, $\Delta t, \Delta x, b > 0$,
$m \in \mathbb{Z} \setminus \{0\}$, $u(t, x) = \alpha_1 \sin(\kappa(x - c t)) +
\alpha_2 \cos(\kappa(x - c t))$ solves the 5-point discrete wave equation for all
$t, x \in \mathbb{R}$ if and only if
$\cos(\kappa c \Delta t) = 1 - \frac{\Delta t^2}{2} +
\frac{\Delta t^2}{\Delta x^2}(\cos(\kappa \Delta x) - 1)$. -/
theorem discreteWaveTravellingWave_iff {dt dx b c : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (hb : 0 < b) {m : ℤ} (hm : m ≠ 0) {α₁ α₂ : ℝ} (hα : α₁ ≠ 0 ∨ α₂ ≠ 0) :
    (∀ t x : ℝ, discreteWaveOperator dt dx
        (fun τ y ↦ waveFourierProfile (2 * Real.pi * (m : ℝ) / b) α₁ α₂ (y - c * τ)) t x = 0) ↔
      Real.cos (2 * Real.pi * (m : ℝ) / b * c * dt) =
        1 - dt ^ 2 / 2 + dt ^ 2 / dx ^ 2 * (Real.cos (2 * Real.pi * (m : ℝ) / b * dx) - 1) := by
  refine ⟨fun h ↦ ?_, fun hdisp t x ↦ discreteWaveTravellingWave_solves hdt hdx m α₁ α₂ hdisp t x⟩
  set κ : ℝ := 2 * Real.pi * (m : ℝ) / b
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hκ : κ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmR) hb.ne'
  have hsym : 2 * (Real.cos (κ * c * dt) - 1) / dt ^ 2 -
      2 * (Real.cos (κ * dx) - 1) / dx ^ 2 + 1 = 0 := by
    rcases hα with h1 | h2
    · have hval := h 0 (Real.pi / (2 * κ))
      rw [discreteWaveOperator_waveFourierProfile, waveFourierProfile_def] at hval
      have harg : κ * (Real.pi / (2 * κ) - c * 0) = Real.pi / 2 := by
        field_simp [hκ]
        ring
      rw [harg, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, add_zero] at hval
      exact (mul_eq_zero.mp hval).resolve_right h1
    · have hval := h 0 0
      rw [discreteWaveOperator_waveFourierProfile, waveFourierProfile_def] at hval
      simp only [mul_zero, sub_self, Real.sin_zero, Real.cos_zero, mul_one, zero_add] at hval
      exact (mul_eq_zero.mp hval).resolve_right h2
  field_simp [hdt.ne', hdx.ne'] at hsym ⊢
  linarith

/-- Non-vacuity witness for `rem:DiscreteWaveTW`: whenever the dispersion RHS
$r = 1 - \frac{\Delta t^2}{2} + \frac{\Delta t^2}{\Delta x^2}(\cos(\kappa \Delta x) - 1)$ lies
in $[-1, 1]$, choosing $c = \frac{\arccos r}{\kappa \Delta t}$ produces a genuine travelling-wave
solution to the 5-point discrete wave equation. -/
theorem discreteWaveTravellingWave_exists {dt dx b : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (hb : 0 < b) {m : ℤ} (hm : m ≠ 0)
    (hrange :
      -1 ≤ 1 - dt ^ 2 / 2 + dt ^ 2 / dx ^ 2 *
          (Real.cos (2 * Real.pi * (m : ℝ) / b * dx) - 1) ∧
        1 - dt ^ 2 / 2 + dt ^ 2 / dx ^ 2 *
          (Real.cos (2 * Real.pi * (m : ℝ) / b * dx) - 1) ≤ 1) :
    ∃ c : ℝ, ∀ (α₁ α₂ t x : ℝ),
      discreteWaveOperator dt dx
        (fun τ y ↦ waveFourierProfile (2 * Real.pi * (m : ℝ) / b) α₁ α₂ (y - c * τ)) t x = 0 := by
  set κ : ℝ := 2 * Real.pi * (m : ℝ) / b
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hκ : κ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmR) hb.ne'
  set r : ℝ := 1 - dt ^ 2 / 2 + dt ^ 2 / dx ^ 2 * (Real.cos (κ * dx) - 1)
  refine ⟨Real.arccos r / (κ * dt), fun α₁ α₂ t x ↦ ?_⟩
  refine discreteWaveTravellingWave_solves hdt hdx m α₁ α₂ ?_ t x
  have harg : κ * (Real.arccos r / (κ * dt)) * dt = Real.arccos r := by
    field_simp [hκ, hdt.ne']
  change Real.cos (κ * (Real.arccos r / (κ * dt)) * dt) = r
  rw [harg, Real.cos_arccos hrange.1 hrange.2]

end DiscreteWaveEquation

/-! ### 2. Discrete Fourier Travelling-Wave Locator Ansatz (`eq:fTWFinder`) -/

section DiscreteTWLocator

/-- Truncated symmetric Fourier travelling-wave ansatz
$f(\xi) = \sum_{m = -K}^{K} \hat{f}_{|m|} e^{2\pi i m \xi / b}$
from `NumericalExperiments.tex` Section 6.1 (`eq:fTWFinder`, $K = 1 + \lfloor M / 2 \rfloor$). -/
noncomputable def twLocatorProfile (K : ℕ) (b : ℝ) (fHat : ℕ → ℂ) (ξ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    fHat m.natAbs * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ξ : ℂ) / (b : ℂ))

theorem twLocatorProfile_def (K : ℕ) (b : ℝ) (fHat : ℕ → ℂ) (ξ : ℝ) :
    twLocatorProfile K b fHat ξ =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        fHat m.natAbs * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ξ : ℂ) / (b : ℂ)) :=
  rfl

/-- The truncated Fourier travelling-wave locator profile is $b$-periodic for $b \neq 0$. -/
theorem twLocatorProfile_periodic (K : ℕ) {b : ℝ} (hb : b ≠ 0) (fHat : ℕ → ℂ) (ξ : ℝ) :
    twLocatorProfile K b fHat (ξ + b) = twLocatorProfile K b fHat ξ := by
  rw [twLocatorProfile_def, twLocatorProfile_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hexp : 2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + b : ℝ) : ℂ) / (b : ℂ) =
      2 * Real.pi * Complex.I * (m : ℂ) * (ξ : ℂ) / (b : ℂ) +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hbC]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- When all coefficients `fHat k` are real, the symmetric sum `twLocatorProfile` equals the
real cosine expansion $f(\xi) = \hat f_0 + \sum_{m=1}^{K} 2 \hat f_m \cos(2\pi m \xi / b)$. -/
theorem twLocatorProfile_real_eq_sum_cos (K : ℕ) (b : ℝ) (c : ℕ → ℝ) (ξ : ℝ) :
    twLocatorProfile K b (fun k ↦ (c k : ℂ)) ξ =
      (c 0 : ℂ) + ∑ m ∈ Finset.Icc 1 K,
        (2 * c m * Real.cos (2 * Real.pi * (m : ℝ) * ξ / b) : ℂ) := by
  rw [twLocatorProfile_def]
  induction K with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k + 1 : ℕ) : ℤ))
          (insert (((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : -((k + 1 : ℕ) : ℤ) ∉
        insert (((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hmem2 : (((k + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih]
    have hnat1 : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 :=
      (Int.natAbs_neg ((k + 1 : ℕ) : ℤ)).trans (Int.natAbs_natCast (k + 1))
    have hnat2 : ((k + 1 : ℕ) : ℤ).natAbs = k + 1 := Int.natAbs_natCast (k + 1)
    rw [hnat1, hnat2, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    set θ : ℝ := 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ξ / b
    have hcast_pos : (((k + 1 : ℕ) : ℤ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
    have hcast_neg : ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) = -((k + 1 : ℕ) : ℂ) := by
      push_cast; rfl
    have hexp_pos : 2 * Real.pi * Complex.I * (((k + 1 : ℕ) : ℤ) : ℂ) * (ξ : ℂ) / (b : ℂ) =
        (θ : ℂ) * Complex.I := by
      rw [hcast_pos]; dsimp [θ]; push_cast; ring
    have hexp_neg : 2 * Real.pi * Complex.I * ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (ξ : ℂ) /
        (b : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
      rw [hcast_neg]; dsimp [θ]; push_cast; ring
    rw [hexp_pos, hexp_neg, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring

/-- The discrete Fourier $L^2$ norm squared
$\|f\|_{L^2}^2 = \Delta x \sum_{m=-K}^{K} |\hat{f}_{|m|}|^2$ and unit-normalization penalty
$\ell_{\mathrm{wave}}^{\mathrm{unit}} = |\|f\|_{L^2}^2 - 1|$ from `NumericalExperiments.tex`
Section 6.1 (line 84). -/
noncomputable def discreteTWL2NormSq (K : ℕ) (dx : ℝ) (fHat : ℕ → ℂ) : ℝ :=
  dx * ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖fHat m.natAbs‖ ^ 2

theorem discreteTWL2NormSq_def (K : ℕ) (dx : ℝ) (fHat : ℕ → ℂ) :
    discreteTWL2NormSq K dx fHat =
      dx * ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖fHat m.natAbs‖ ^ 2 :=
  rfl

/-- The unit-normalization penalty $\ell_{\mathrm{wave}}^{\mathrm{unit}} =
|\|f\|_{L^2}^2 - 1|$ vanishes if and only if $\|f\|_{L^2}^2 = 1$, excluding the zero solution
when $\Delta x > 0$. -/
theorem discreteTWUnitPenalty_eq_zero_iff (K : ℕ) (dx : ℝ) (fHat : ℕ → ℂ) :
    |discreteTWL2NormSq K dx fHat - 1| = 0 ↔ discreteTWL2NormSq K dx fHat = 1 := by
  rw [abs_eq_zero, sub_eq_zero]

theorem discreteTWL2NormSq_ne_zero_of_unit (K : ℕ) {dx : ℝ} {fHat : ℕ → ℂ}
    (hunit : |discreteTWL2NormSq K dx fHat - 1| = 0) :
    ∃ k ≤ K, fHat k ≠ 0 := by
  rw [discreteTWUnitPenalty_eq_zero_iff] at hunit
  by_contra hall
  push Not at hall
  have hzero : discreteTWL2NormSq K dx fHat = 0 := by
    rw [discreteTWL2NormSq_def]
    have hsum : ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖fHat m.natAbs‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmle : m.natAbs ≤ K := by
        simp only [Finset.mem_Icc] at hm
        omega
      simp [hall m.natAbs hmle]
    rw [hsum, mul_zero]
  linarith

end DiscreteTWLocator

end Papers.arxiv_2308_05082
