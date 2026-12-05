module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Nonergodic Brownian
   oscillator: High-frequency response", arXiv:2304.07371 (v1),
   https://arxiv.org/abs/2304.07371, DOI: https://doi.org/10.1103/PhysRevE.107.044107. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Definitions for the Nonergodic Brownian Oscillator

Physical parameters, memory kernel, spectral density, Laplace transforms, Green's function
decomposition, time-domain responses, and averaged generalized Langevin equation from
Alex V. Plyukhin, *"Nonergodic Brownian oscillator: High-frequency response"*,
`arXiv:2304.07371v1` (Phys. Rev. E 107, 044107, 2023).
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2304_07371

/-- Critical oscillator frequency $\omega_c = \omega_0 / \sqrt{2}$. -/
@[expose] def criticalFreq (ω₀ : ℝ) : ℝ := ω₀ / Real.sqrt 2
/-- Unfolds `criticalFreq`. -/
lemma criticalFreq_def (ω₀ : ℝ) : criticalFreq ω₀ = ω₀ / Real.sqrt 2 := rfl

/-- Dimensionless oscillator frequency $\lambda = \omega / \omega_0$. -/
@[expose] def dimlessOscFreq (ω₀ ω : ℝ) : ℝ := ω / ω₀
/-- Unfolds `dimlessOscFreq`. -/
lemma dimlessOscFreq_def (ω₀ ω : ℝ) : dimlessOscFreq ω₀ ω = ω / ω₀ := rfl

/-- Critical dimensionless oscillator frequency $\lambda_c = 1 / \sqrt{2}$. -/
@[expose] def criticalDimlessFreq : ℝ := 1 / Real.sqrt 2
/-- Unfolds `criticalDimlessFreq`. -/
lemma criticalDimlessFreq_def : criticalDimlessFreq = 1 / Real.sqrt 2 := rfl

/-- Dimensionless external driving frequency $\Lambda = \Omega / \omega_0$. -/
@[expose] def dimlessDriveFreq (ω₀ Ω : ℝ) : ℝ := Ω / ω₀
/-- Unfolds `dimlessDriveFreq`. -/
lemma dimlessDriveFreq_def (ω₀ Ω : ℝ) : dimlessDriveFreq ω₀ Ω = Ω / ω₀ := rfl

/-- Rubin-chain dissipation kernel $K(t) = \frac{\omega_0^2}{4}[J_0(\omega_0 t)+J_2(\omega_0 t)]$.
-/
@[expose] def dissipationKernel (ω₀ t : ℝ) : ℝ :=
  ω₀ ^ 2 / 4 * (Real.besselJ 0 (ω₀ * t) + Real.besselJ 2 (ω₀ * t))
/-- Unfolds `dissipationKernel`. -/
lemma dissipationKernel_def (ω₀ t : ℝ) :
    dissipationKernel ω₀ t =
      ω₀ ^ 2 / 4 * (Real.besselJ 0 (ω₀ * t) + Real.besselJ 2 (ω₀ * t)) := rfl
/-- Initial value of the dissipation kernel $K(0) = \omega_0^2 / 4$. -/
theorem dissipationKernel_zero (ω₀ : ℝ) : dissipationKernel ω₀ 0 = ω₀ ^ 2 / 4 := by
  rw [dissipationKernel_def, mul_zero, Real.besselJ_zero_zero, Real.besselJ_zero]; norm_num

/-- Spectral density $\rho(\nu) = \frac{1}{2}\sqrt{\omega_0^2 - \nu^2}\,\theta(\omega_0 - \nu)$. -/
@[expose] def spectralDensity (ω₀ ν : ℝ) : ℝ :=
  if ν ≤ ω₀ then 1 / 2 * Real.sqrt (ω₀ ^ 2 - ν ^ 2) else 0
/-- Unfolds `spectralDensity`. -/
lemma spectralDensity_def (ω₀ ν : ℝ) :
    spectralDensity ω₀ ν = if ν ≤ ω₀ then 1 / 2 * Real.sqrt (ω₀ ^ 2 - ν ^ 2) else 0 := rfl

/-- Laplace transform $\tilde K(s) = \frac{1}{2}(\sqrt{s^2+\omega_0^2}-s)$ of $K(t)$. -/
@[expose] def kernelLaplace (ω₀ s : ℝ) : ℝ := 1 / 2 * (Real.sqrt (s ^ 2 + ω₀ ^ 2) - s)
/-- Unfolds `kernelLaplace`. -/
lemma kernelLaplace_def (ω₀ s : ℝ) :
    kernelLaplace ω₀ s = 1 / 2 * (Real.sqrt (s ^ 2 + ω₀ ^ 2) - s) := rfl

/-- Laplace transform $\tilde G(s) = (s^2 + s\tilde K(s) + \omega^2)^{-1}$ of $G(t)$. -/
@[expose] def greenLaplace (ω₀ ω s : ℝ) : ℝ := 1 / (s ^ 2 + s * kernelLaplace ω₀ s + ω ^ 2)
/-- Unfolds `greenLaplace`. -/
lemma greenLaplace_def (ω₀ ω s : ℝ) :
    greenLaplace ω₀ ω s = 1 / (s ^ 2 + s * kernelLaplace ω₀ s + ω ^ 2) := rfl

/-- Laplace transform $\tilde F_{\mathrm{ex}}(s) = F_0\Omega/(s^2+\Omega^2)$ of driving force. -/
@[expose] def driveLaplace (F₀ Ω s : ℝ) : ℝ := F₀ * (Ω / (s ^ 2 + Ω ^ 2))
/-- Unfolds `driveLaplace`. -/
lemma driveLaplace_def (F₀ Ω s : ℝ) : driveLaplace F₀ Ω s = F₀ * (Ω / (s ^ 2 + Ω ^ 2)) := rfl

/-- Laplace transform $\tilde q(s) = \frac{1}{m}\tilde G(s)\tilde F_{\mathrm{ex}}(s)$ of $q(t)$. -/
@[expose] def responseLaplace (m ω₀ ω F₀ Ω s : ℝ) : ℝ :=
  1 / m * greenLaplace ω₀ ω s * driveLaplace F₀ Ω s
/-- Unfolds `responseLaplace`. -/
lemma responseLaplace_def (m ω₀ ω F₀ Ω s : ℝ) :
    responseLaplace m ω₀ ω F₀ Ω s = 1 / m * greenLaplace ω₀ ω s * driveLaplace F₀ Ω s := rfl

/-- Ergodic component $G_e(t)$ of the Green's function. -/
@[expose] def ergodicGreen (ω₀ ω t : ℝ) : ℝ :=
  let l := ω / ω₀
  4 / (Real.pi * ω₀) * ∫ x in (0 : ℝ)..1,
    Real.sin (x * ω₀ * t) * x * Real.sqrt (1 - x ^ 2) / ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4)
/-- Unfolds `ergodicGreen`. -/
lemma ergodicGreen_def (ω₀ ω t : ℝ) :
    ergodicGreen ω₀ ω t = 4 / (Real.pi * ω₀) * ∫ x in (0 : ℝ)..1,
      Real.sin (x * ω₀ * t) * x * Real.sqrt (1 - x ^ 2) /
        ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4) := rfl
/-- Initial value $G_e(0) = 0$. -/
@[simp] theorem ergodicGreen_zero (ω₀ ω : ℝ) : ergodicGreen ω₀ ω 0 = 0 := by simp [ergodicGreen_def]

/-- Localized mode amplitude $G_0 = \frac{8\lambda^2 - 4}{\omega_0 (4\lambda^2 - 1)^{3/2}}$. -/
@[expose] def locModeAmp (ω₀ ω : ℝ) : ℝ :=
  let l := ω / ω₀
  (8 * l ^ 2 - 4) / (ω₀ * (4 * l ^ 2 - 1) ^ ((3 : ℝ) / 2))
/-- Unfolds `locModeAmp`. -/
lemma locModeAmp_def (ω₀ ω : ℝ) :
    locModeAmp ω₀ ω =
      (8 * (ω / ω₀) ^ 2 - 4) / (ω₀ * (4 * (ω / ω₀) ^ 2 - 1) ^ ((3 : ℝ) / 2)) := rfl

/-- Localized mode frequency $\omega_* = \frac{2\lambda^2}{\sqrt{4\lambda^2 - 1}}\,\omega_0$. -/
@[expose] def locModeFreq (ω₀ ω : ℝ) : ℝ :=
  let l := ω / ω₀
  2 * l ^ 2 / Real.sqrt (4 * l ^ 2 - 1) * ω₀
/-- Unfolds `locModeFreq`. -/
lemma locModeFreq_def (ω₀ ω : ℝ) :
    locModeFreq ω₀ ω = 2 * (ω / ω₀) ^ 2 / Real.sqrt (4 * (ω / ω₀) ^ 2 - 1) * ω₀ := rfl

/-- Full Green's function $G(t)$ in ergodic ($\omega \le \omega_c$) and nonergodic regimes. -/
@[expose] def greenFn (ω₀ ω t : ℝ) : ℝ :=
  if ω ≤ criticalFreq ω₀ then ergodicGreen ω₀ ω t
  else ergodicGreen ω₀ ω t + locModeAmp ω₀ ω * Real.sin (locModeFreq ω₀ ω * t)
/-- Unfolds `greenFn`. -/
lemma greenFn_def (ω₀ ω t : ℝ) :
    greenFn ω₀ ω t = if ω ≤ criticalFreq ω₀ then ergodicGreen ω₀ ω t
      else ergodicGreen ω₀ ω t + locModeAmp ω₀ ω * Real.sin (locModeFreq ω₀ ω * t) := rfl
/-- Initial value $G(0) = 0$. -/
@[simp] theorem greenFn_zero (ω₀ ω : ℝ) : greenFn ω₀ ω 0 = 0 := by simp [greenFn_def]

/-- Ergodic response $q_e(t) = \frac{F_0}{m} \int_0^t G_e(t - \tau)\sin(\Omega \tau)\,d\tau$. -/
@[expose] def ergodicResponse (m ω₀ ω F₀ Ω t : ℝ) : ℝ :=
  F₀ / m * ∫ τ in (0 : ℝ)..t, ergodicGreen ω₀ ω (t - τ) * Real.sin (Ω * τ)
/-- Unfolds `ergodicResponse`. -/
lemma ergodicResponse_def (m ω₀ ω F₀ Ω t : ℝ) :
    ergodicResponse m ω₀ ω F₀ Ω t =
      F₀ / m * ∫ τ in (0 : ℝ)..t, ergodicGreen ω₀ ω (t - τ) * Real.sin (Ω * τ) := rfl
/-- Zero initial ergodic response $q_e(0) = 0$. -/
@[simp] theorem ergodicResponse_zero (m ω₀ ω F₀ Ω : ℝ) : ergodicResponse m ω₀ ω F₀ Ω 0 = 0 := by
  rw [ergodicResponse_def, intervalIntegral.integral_same, mul_zero]

/-- Nonergodic localized-mode response component $q_{ne}(t)$. -/
@[expose] def nonergodicResponse (m ω₀ ω F₀ Ω t : ℝ) : ℝ :=
  F₀ / m * ∫ τ in (0 : ℝ)..t,
    (locModeAmp ω₀ ω * Real.sin (locModeFreq ω₀ ω * (t - τ))) * Real.sin (Ω * τ)
/-- Unfolds `nonergodicResponse`. -/
lemma nonergodicResponse_def (m ω₀ ω F₀ Ω t : ℝ) :
    nonergodicResponse m ω₀ ω F₀ Ω t = F₀ / m * ∫ τ in (0 : ℝ)..t,
      (locModeAmp ω₀ ω * Real.sin (locModeFreq ω₀ ω * (t - τ))) * Real.sin (Ω * τ) := rfl
/-- Zero initial nonergodic response $q_{ne}(0) = 0$. -/
@[simp] theorem nonergodicResponse_zero (m ω₀ ω F₀ Ω : ℝ) :
    nonergodicResponse m ω₀ ω F₀ Ω 0 = 0 := by
  rw [nonergodicResponse_def, intervalIntegral.integral_same, mul_zero]

/-- Average displacement $q(t) = \frac{F_0}{m} \int_0^t G(t - \tau)\sin(\Omega \tau)\,d\tau$. -/
@[expose] def avgDisplacement (m ω₀ ω F₀ Ω t : ℝ) : ℝ :=
  F₀ / m * ∫ τ in (0 : ℝ)..t, greenFn ω₀ ω (t - τ) * Real.sin (Ω * τ)
/-- Unfolds `avgDisplacement`. -/
lemma avgDisplacement_def (m ω₀ ω F₀ Ω t : ℝ) :
    avgDisplacement m ω₀ ω F₀ Ω t =
      F₀ / m * ∫ τ in (0 : ℝ)..t, greenFn ω₀ ω (t - τ) * Real.sin (Ω * τ) := rfl
/-- Zero initial displacement $q(0) = 0$. -/
@[simp] theorem avgDisplacement_zero (m ω₀ ω F₀ Ω : ℝ) : avgDisplacement m ω₀ ω F₀ Ω 0 = 0 := by
  rw [avgDisplacement_def, intervalIntegral.integral_same, mul_zero]

/-- Predicate that $q$ is $C^2$ and solves the averaged generalized Langevin equation with
$q(0) = \dot{q}(0) = 0$. -/
@[expose] def SatisfiesAveragedGLE (m ω₀ ω F₀ Ω : ℝ) (q : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 q ∧ q 0 = 0 ∧ deriv q 0 = 0 ∧ ∀ t : ℝ, deriv (deriv q) t =
    -ω ^ 2 * q t - (∫ τ in (0 : ℝ)..t, dissipationKernel ω₀ (t - τ) * deriv q τ) +
      F₀ / m * Real.sin (Ω * t)
/-- Unfolding characterization of `SatisfiesAveragedGLE`. -/
@[simp, grind =] theorem satisfiesAveragedGLE_iff (m ω₀ ω F₀ Ω : ℝ) (q : ℝ → ℝ) :
    SatisfiesAveragedGLE m ω₀ ω F₀ Ω q ↔ ContDiff ℝ 2 q ∧ q 0 = 0 ∧ deriv q 0 = 0 ∧
      ∀ t : ℝ, deriv (deriv q) t = -ω ^ 2 * q t -
        (∫ τ in (0 : ℝ)..t, dissipationKernel ω₀ (t - τ) * deriv q τ) +
        F₀ / m * Real.sin (Ω * t) := Iff.rfl

/-- Dimensionless steady-state response amplitude $A(\lambda, \Lambda)$. -/
@[expose] def steadyAmplitude (l L : ℝ) : ℝ :=
  4 / Real.pi * ∫ x in (0 : ℝ)..1,
    x ^ 2 * Real.sqrt (1 - x ^ 2) / (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))
/-- Unfolds `steadyAmplitude`. -/
lemma steadyAmplitude_def (l L : ℝ) :
    steadyAmplitude l L = 4 / Real.pi * ∫ x in (0 : ℝ)..1,
      x ^ 2 * Real.sqrt (1 - x ^ 2) / (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)) :=
        rfl

/-- Dimensionless transient response term $\varphi(t)$. -/
@[expose] def transientTerm (ω₀ l L t : ℝ) : ℝ :=
  4 * L / Real.pi * ∫ x in (0 : ℝ)..1, x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
    (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))
/-- Unfolds `transientTerm`. -/
lemma transientTerm_def (ω₀ l L t : ℝ) :
    transientTerm ω₀ l L t = 4 * L / Real.pi * ∫ x in (0 : ℝ)..1,
      x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
        (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)) := rfl
/-- Zero initial value $\varphi(0) = 0$. -/
@[simp] theorem transientTerm_zero (ω₀ l L : ℝ) : transientTerm ω₀ l L 0 = 0 := by
  simp [transientTerm_def]

/-- Dimensionless localized-mode frequency ratio $\Lambda_0(\lambda) = \omega_* / \omega_0$. -/
@[expose] def critDriveRatio (l : ℝ) : ℝ := 2 * l ^ 2 / Real.sqrt (4 * l ^ 2 - 1)
/-- Unfolds `critDriveRatio`. -/
lemma critDriveRatio_def (l : ℝ) : critDriveRatio l = 2 * l ^ 2 / Real.sqrt (4 * l ^ 2 - 1) := rfl

end Papers.arxiv_2304_07371

end
end
