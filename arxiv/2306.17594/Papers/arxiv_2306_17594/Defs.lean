module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "On numerical realizations of Shannon's sampling theorem", arXiv:2306.17594,
   https://arxiv.org/abs/2306.17594, DOI: https://doi.org/10.1007/s43670-024-00087-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PaleyWienerSampling
public import PaperLib.Analysis.SpecialFunctions.SinhWindow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Definitions for Numerical Realizations of Shannon's Sampling Theorem

Shared mathematical definitions and evaluation APIs for the formalization of Kircheis, Potts,
and Tasche, *On numerical realizations of Shannon's sampling theorem* (`arXiv:2306.17594`).

## Main declarations

* Paley–Wiener space: `IsBandlimitedHalfN`, `bandlimitedSubspaceHalfN`
* Classical Shannon sampling sums: `shannonSamplingSum`, `shannonKernelAbsSum`,
  `perturbedSample`, `perturbedShannonCorrection`
* Frequency-domain regularization: `IsFreqWindow`, `freqWindow`, `invFourierWindow`,
  `freqRegPartialSum`, `linFreqWindow`, `linTimeWindow`, `cubFreqWindow`, `cubTimeWindow`,
  `cosFreqWindow`, `cosTimeWindow`, `convFreqWindow`, `convTimeWindow`, `bspline2TimeWindow`,
  `nattererDensity`
* Time-domain regularization: `IsTimeWindow`, `windowBeta`, `sinhWindow`, `cKBWindow`,
  `cKBWindowFT`, `regSincKernel`, `regShannonSum`, `regShannonTruncSum`,
  `errorConstE1`, `errorConstE2`, `testBandlimitedFn`

## Source correspondence (`Shannonsampl.tex`)

* `\label{eq:B_N/2}`: `IsBandlimitedHalfN`, `bandlimitedSubspaceHalfN`
* `\label{eq:ShannonSamplingSum}`, `\label{eq:sT}`: `shannonSamplingSum`, `shannonKernelAbsSum`
* `\label{eq:hatpsi(v)}`, `\label{eq:PTf}`: `IsFreqWindow`, `freqWindow`,
  `invFourierWindow`, `freqRegPartialSum`
* `\label{eq:hatpsilin(v)}`, `\label{eq:psilin}`: `linFreqWindow`, `linTimeWindow`
* `\label{eq:hatpsi3(v)}`, `\label{eq:psi3}`: `cubFreqWindow`, `cubTimeWindow`
* `\label{eq:hatpsi_cos(v)}`, `\label{eq:psi_cos}`: `cosFreqWindow`, `cosTimeWindow`
* `\label{eq:hatpsi_conv}`, `\label{eq:psi_conv2}`: `convFreqWindow`,
  `convTimeWindow`, `bspline2TimeWindow`, `nattererDensity`
* `\label{eq:varphisinh}`, `\label{eq:test_func}`:
  `IsTimeWindow`, `windowBeta`, `sinhWindow`, `cKBWindow`, `cKBWindowFT`,
  `regSincKernel`, `regShannonSum`, `regShannonTruncSum`, `errorConstE1`, `errorConstE2`,
  `testBandlimitedFn`

## Formalization Notes

None in definitions; see `ClassicalShannon.lean` and `README.md#formalization-notes` regarding
`\label{eq:upper_bound}`
for large `T`.
-/

public section
noncomputable section

open MeasureTheory Real Set

namespace Papers.arxiv_2306_17594

/-! ### 1. Paley–Wiener Space of Bandwidth `N / 2` -/

/-- A function `f : ℝ → ℂ` belongs to the Paley–Wiener space `𝓑_{N/2}(ℝ)` of bandwidth `N / 2`
if `f ∈ L²(ℝ, ℂ)` and its ordinary-frequency Fourier transform vanishes a.e. outside
`[-N / 2, N / 2]`. -/
def IsBandlimitedHalfN (N : ℝ) (f : ℝ → ℂ) : Prop :=
  MeasureTheory.IsPaleyWiener (N / 2) f

theorem isBandlimitedHalfN_def (N : ℝ) (f : ℝ → ℂ) :
    IsBandlimitedHalfN N f = MeasureTheory.IsPaleyWiener (N / 2) f := by
  unfold IsBandlimitedHalfN; rfl

@[simp, grind =]
theorem isBandlimitedHalfN_iff {N : ℝ} {f : ℝ → ℂ} :
    IsBandlimitedHalfN N f ↔ MeasureTheory.IsPaleyWiener (N / 2) f := by
  unfold IsBandlimitedHalfN; exact Iff.rfl

/-- The `L²` Paley–Wiener subspace `𝓑_{N/2}(ℝ)` as a complex submodule of `L²(ℝ, ℂ)`. -/
def bandlimitedSubspaceHalfN (N : ℝ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  MeasureTheory.Lp.paleyWienerSubspace (N / 2)

theorem bandlimitedSubspaceHalfN_def (N : ℝ) :
    bandlimitedSubspaceHalfN N = MeasureTheory.Lp.paleyWienerSubspace (N / 2) := by
  unfold bandlimitedSubspaceHalfN; rfl

@[simp, grind =]
theorem mem_bandlimitedSubspaceHalfN {N : ℝ} {f : Lp ℂ 2 (volume : Measure ℝ)} :
    f ∈ bandlimitedSubspaceHalfN N ↔ MeasureTheory.Lp.IsPaleyWiener (N / 2) f := by
  unfold bandlimitedSubspaceHalfN; exact MeasureTheory.Lp.mem_paleyWienerSubspace

/-! ### 2. Classical Shannon Sampling Sums and Perturbations -/

/-- The `T`-th truncated Shannon sampling sum
`(S_T f)(t) = ∑_{k = -T}^{T} f(k / L) sinc(L π t - k π)`. -/
def shannonSamplingSum (L : ℝ) (T : ℕ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
    f ((k : ℝ) / L) * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)

theorem shannonSamplingSum_def (L : ℝ) (T : ℕ) (f : ℝ → ℂ) :
    shannonSamplingSum L T f = fun t : ℝ ↦ ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
      f ((k : ℝ) / L) * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ) := by
  unfold shannonSamplingSum; rfl

@[simp, grind =]
theorem shannonSamplingSum_apply (L : ℝ) (T : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    shannonSamplingSum L T f t = ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
      f ((k : ℝ) / L) * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ) := by
  unfold shannonSamplingSum; rfl

/-- The Lebesgue-type kernel sum `s_T(t) = ∑_{k = -T}^{T} |sinc(L π t - k π)|`. -/
def shannonKernelAbsSum (L : ℝ) (T : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), |Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi)|

theorem shannonKernelAbsSum_def (L : ℝ) (T : ℕ) :
    shannonKernelAbsSum L T = fun t : ℝ ↦
      ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), |Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi)| := by
  unfold shannonKernelAbsSum; rfl

@[simp, grind =]
theorem shannonKernelAbsSum_apply (L : ℝ) (T : ℕ) (t : ℝ) :
    shannonKernelAbsSum L T t =
      ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), |Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi)| := by
  unfold shannonKernelAbsSum; rfl

/-- Sample values `f̃_k` perturbed by `ε_k` on `k ∈ {-T, ..., T}` and exact outside. -/
def perturbedSample (L : ℝ) (T : ℕ) (f : ℝ → ℂ) (ε : ℤ → ℂ) (k : ℤ) : ℂ :=
  if |k| ≤ (T : ℤ) then f ((k : ℝ) / L) + ε k else f ((k : ℝ) / L)

theorem perturbedSample_def (L : ℝ) (T : ℕ) (f : ℝ → ℂ) (ε : ℤ → ℂ) :
    perturbedSample L T f ε = fun k : ℤ ↦
      if |k| ≤ (T : ℤ) then f ((k : ℝ) / L) + ε k else f ((k : ℝ) / L) := by
  unfold perturbedSample; rfl

@[simp, grind =]
theorem perturbedSample_apply (L : ℝ) (T : ℕ) (f : ℝ → ℂ) (ε : ℤ → ℂ) (k : ℤ) :
    perturbedSample L T f ε k =
      if |k| ≤ (T : ℤ) then f ((k : ℝ) / L) + ε k else f ((k : ℝ) / L) := by
  unfold perturbedSample; rfl

/-- The perturbation difference `f̃(t) - f(t) = ∑_{k = -T}^{T} ε_k sinc(L π t - k π)`. -/
def perturbedShannonCorrection (L : ℝ) (T : ℕ) (ε : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
    ε k * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)

theorem perturbedShannonCorrection_def (L : ℝ) (T : ℕ) (ε : ℤ → ℂ) :
    perturbedShannonCorrection L T ε = fun t : ℝ ↦
      ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
        ε k * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ) := by
  unfold perturbedShannonCorrection; rfl

@[simp, grind =]
theorem perturbedShannonCorrection_apply (L : ℝ) (T : ℕ) (ε : ℤ → ℂ) (t : ℝ) :
    perturbedShannonCorrection L T ε t =
      ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
        ε k * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ) := by
  unfold perturbedShannonCorrection; rfl

/-! ### 3. Frequency-Domain Window Regularization -/

/-- Admissibility predicate for a transition profile `χ : [N / 2, L / 2] → [0, 1]` defining a
frequency window function: continuous, antitone on `[N / 2, L / 2]`, with `χ(N / 2) = 1` and
`χ(L / 2) = 0`. -/
def IsFreqWindow (N L : ℝ) (χ : ℝ → ℝ) : Prop :=
  ContinuousOn χ (Icc (N / 2) (L / 2)) ∧
    AntitoneOn χ (Icc (N / 2) (L / 2)) ∧
    χ (N / 2) = 1 ∧
    χ (L / 2) = 0

theorem isFreqWindow_def (N L : ℝ) (χ : ℝ → ℝ) :
    IsFreqWindow N L χ = (ContinuousOn χ (Icc (N / 2) (L / 2)) ∧
      AntitoneOn χ (Icc (N / 2) (L / 2)) ∧ χ (N / 2) = 1 ∧ χ (L / 2) = 0) := by
  unfold IsFreqWindow; rfl

@[simp, grind =]
theorem isFreqWindow_iff {N L : ℝ} {χ : ℝ → ℝ} :
    IsFreqWindow N L χ ↔ ContinuousOn χ (Icc (N / 2) (L / 2)) ∧
      AntitoneOn χ (Icc (N / 2) (L / 2)) ∧ χ (N / 2) = 1 ∧ χ (L / 2) = 0 := by
  unfold IsFreqWindow; exact Iff.rfl

/-- Frequency window function `ψ̂(v)` built from transition profile `χ` on `[N / 2, L / 2]`. -/
def freqWindow (N L : ℝ) (χ : ℝ → ℝ) (v : ℝ) : ℝ :=
  if |v| ≤ N / 2 then 1 else if |v| < L / 2 then χ |v| else 0

theorem freqWindow_def (N L : ℝ) (χ : ℝ → ℝ) :
    freqWindow N L χ = fun v : ℝ ↦
      if |v| ≤ N / 2 then 1 else if |v| < L / 2 then χ |v| else 0 := by
  unfold freqWindow; rfl

@[simp, grind =]
theorem freqWindow_apply (N L : ℝ) (χ : ℝ → ℝ) (v : ℝ) :
    freqWindow N L χ v =
      if |v| ≤ N / 2 then 1 else if |v| < L / 2 then χ |v| else 0 := by
  unfold freqWindow; rfl

/-- Time-domain inverse Fourier transform `ψ(t) = 2 ∫_{0}^{L / 2} ψ̂(v) cos(2 π v t) dv` of an
even frequency window supported in `[-L / 2, L / 2]`. -/
def invFourierWindow (L : ℝ) (ψHat : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * ∫ v in (0 : ℝ)..(L / 2), ψHat v * Real.cos (2 * Real.pi * v * t)

theorem invFourierWindow_def (L : ℝ) (ψHat : ℝ → ℝ) :
    invFourierWindow L ψHat = fun t : ℝ ↦
      2 * ∫ v in (0 : ℝ)..(L / 2), ψHat v * Real.cos (2 * Real.pi * v * t) := by
  unfold invFourierWindow; rfl

@[simp, grind =]
theorem invFourierWindow_apply (L : ℝ) (ψHat : ℝ → ℝ) (t : ℝ) :
    invFourierWindow L ψHat t =
      2 * ∫ v in (0 : ℝ)..(L / 2), ψHat v * Real.cos (2 * Real.pi * v * t) := by
  unfold invFourierWindow; rfl

/-- Truncated frequency-window regularized partial sum
`(P_{ψ, T} f)(t) = ∑_{k = -T}^{T} f(k / L) (1 / L) ψ(t - k / L)`. -/
def freqRegPartialSum (L : ℝ) (T : ℕ) (ψ : ℝ → ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
    f ((k : ℝ) / L) * (((1 / L) * ψ (t - (k : ℝ) / L) : ℝ) : ℂ)

theorem freqRegPartialSum_def (L : ℝ) (T : ℕ) (ψ : ℝ → ℝ) (f : ℝ → ℂ) :
    freqRegPartialSum L T ψ f = fun t : ℝ ↦
      ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
        f ((k : ℝ) / L) * (((1 / L) * ψ (t - (k : ℝ) / L) : ℝ) : ℂ) := by
  unfold freqRegPartialSum; rfl

@[simp, grind =]
theorem freqRegPartialSum_apply (L : ℝ) (T : ℕ) (ψ : ℝ → ℝ) (f : ℝ → ℂ) (t : ℝ) :
    freqRegPartialSum L T ψ f t =
      ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
        f ((k : ℝ) / L) * (((1 / L) * ψ (t - (k : ℝ) / L) : ℝ) : ℂ) := by
  unfold freqRegPartialSum; rfl

/-- Linear (de La Vallée-Poussin) frequency window `ψ̂_lin(v)`. -/
def linFreqWindow (N L v : ℝ) : ℝ :=
  if |v| ≤ N / 2 then 1 else if |v| < L / 2 then 1 - (2 * |v| - N) / (L - N) else 0

theorem linFreqWindow_def (N L : ℝ) :
    linFreqWindow N L = fun v : ℝ ↦
      if |v| ≤ N / 2 then 1 else if |v| < L / 2 then 1 - (2 * |v| - N) / (L - N) else 0 := by
  unfold linFreqWindow; rfl

@[simp, grind =]
theorem linFreqWindow_apply (N L v : ℝ) :
    linFreqWindow N L v =
      if |v| ≤ N / 2 then 1 else if |v| < L / 2 then 1 - (2 * |v| - N) / (L - N) else 0 := by
  unfold linFreqWindow; rfl

/-- Time-domain kernel `ψ_lin(t) = ((N + L) / 2) sinc((N + L) π t / 2) sinc((L - N) π t / 2)`. -/
def linTimeWindow (N L t : ℝ) : ℝ :=
  ((N + L) / 2) * Real.sinc (((N + L) / 2) * Real.pi * t) *
    Real.sinc (((L - N) / 2) * Real.pi * t)

theorem linTimeWindow_def (N L : ℝ) :
    linTimeWindow N L = fun t : ℝ ↦
      ((N + L) / 2) * Real.sinc (((N + L) / 2) * Real.pi * t) *
        Real.sinc (((L - N) / 2) * Real.pi * t) := by
  unfold linTimeWindow; rfl

@[simp, grind =]
theorem linTimeWindow_apply (N L t : ℝ) :
    linTimeWindow N L t =
      ((N + L) / 2) * Real.sinc (((N + L) / 2) * Real.pi * t) *
        Real.sinc (((L - N) / 2) * Real.pi * t) := by
  unfold linTimeWindow; rfl

/-- Cubic Hermite frequency window `ψ̂_cub(v)`. -/
def cubFreqWindow (N L v : ℝ) : ℝ :=
  if |v| ≤ N / 2 then 1
  else if |v| < L / 2 then
    (16 / (L - N) ^ 3) * (|v| - L / 2) ^ 2 * (|v| - (3 * N - L) / 4)
  else 0

theorem cubFreqWindow_def (N L : ℝ) :
    cubFreqWindow N L = fun v : ℝ ↦
      if |v| ≤ N / 2 then 1
      else if |v| < L / 2 then
        (16 / (L - N) ^ 3) * (|v| - L / 2) ^ 2 * (|v| - (3 * N - L) / 4)
      else 0 := by
  unfold cubFreqWindow; rfl

@[simp, grind =]
theorem cubFreqWindow_apply (N L v : ℝ) :
    cubFreqWindow N L v =
      if |v| ≤ N / 2 then 1
      else if |v| < L / 2 then
        (16 / (L - N) ^ 3) * (|v| - L / 2) ^ 2 * (|v| - (3 * N - L) / 4)
      else 0 := by
  unfold cubFreqWindow; rfl

/-- Time-domain kernel `ψ_cub(t)` corresponding to `ψ̂_cub`. -/
def cubTimeWindow (N L t : ℝ) : ℝ :=
  if t = 0 then (L + N) / 2
  else ((L + N) / 2) * Real.sinc (((L + N) / 2) * Real.pi * t) *
    (12 * (Real.sinc (((L - N) / 2) * Real.pi * t) - Real.cos (((L - N) / 2) * Real.pi * t)) /
      (Real.pi ^ 2 * t ^ 2 * (L - N) ^ 2))

theorem cubTimeWindow_def (N L : ℝ) :
    cubTimeWindow N L = fun t : ℝ ↦
      if t = 0 then (L + N) / 2
      else ((L + N) / 2) * Real.sinc (((L + N) / 2) * Real.pi * t) *
        (12 * (Real.sinc (((L - N) / 2) * Real.pi * t) - Real.cos (((L - N) / 2) * Real.pi * t)) /
          (Real.pi ^ 2 * t ^ 2 * (L - N) ^ 2)) := by
  unfold cubTimeWindow; rfl

@[simp, grind =]
theorem cubTimeWindow_apply (N L t : ℝ) :
    cubTimeWindow N L t =
      if t = 0 then (L + N) / 2
      else ((L + N) / 2) * Real.sinc (((L + N) / 2) * Real.pi * t) *
        (12 * (Real.sinc (((L - N) / 2) * Real.pi * t) - Real.cos (((L - N) / 2) * Real.pi * t)) /
          (Real.pi ^ 2 * t ^ 2 * (L - N) ^ 2)) := by
  unfold cubTimeWindow; rfl

/-- Raised cosine frequency window `ψ̂_cos(v)`. -/
def cosFreqWindow (N L v : ℝ) : ℝ :=
  if |v| ≤ N / 2 then 1
  else if |v| < L / 2 then 1 / 2 + (1 / 2) * Real.cos ((2 * |v| - N) / (L - N) * Real.pi)
  else 0

theorem cosFreqWindow_def (N L : ℝ) :
    cosFreqWindow N L = fun v : ℝ ↦
      if |v| ≤ N / 2 then 1
      else if |v| < L / 2 then 1 / 2 + (1 / 2) * Real.cos ((2 * |v| - N) / (L - N) * Real.pi)
      else 0 := by
  unfold cosFreqWindow; rfl

@[simp, grind =]
theorem cosFreqWindow_apply (N L v : ℝ) :
    cosFreqWindow N L v =
      if |v| ≤ N / 2 then 1
      else if |v| < L / 2 then 1 / 2 + (1 / 2) * Real.cos ((2 * |v| - N) / (L - N) * Real.pi)
      else 0 := by
  unfold cosFreqWindow; rfl

/-- Time-domain kernel `ψ_cos(t)` corresponding to `ψ̂_cos`. -/
def cosTimeWindow (N L t : ℝ) : ℝ :=
  if |t| = 1 / (L - N) then ((L - N) / 4) * Real.cos (N * Real.pi / (L - N))
  else ((L + N) / 2) * Real.sinc (((L + N) / 2) * Real.pi * t) *
    (Real.cos (((L - N) / 2) * Real.pi * t) / (1 - t ^ 2 * (L - N) ^ 2))

theorem cosTimeWindow_def (N L : ℝ) :
    cosTimeWindow N L = fun t : ℝ ↦
      if |t| = 1 / (L - N) then ((L - N) / 4) * Real.cos (N * Real.pi / (L - N))
      else ((L + N) / 2) * Real.sinc (((L + N) / 2) * Real.pi * t) *
        (Real.cos (((L - N) / 2) * Real.pi * t) / (1 - t ^ 2 * (L - N) ^ 2)) := by
  unfold cosTimeWindow; rfl

@[simp, grind =]
theorem cosTimeWindow_apply (N L t : ℝ) :
    cosTimeWindow N L t =
      if |t| = 1 / (L - N) then ((L - N) / 4) * Real.cos (N * Real.pi / (L - N))
      else ((L + N) / 2) * Real.sinc (((L + N) / 2) * Real.pi * t) *
        (Real.cos (((L - N) / 2) * Real.pi * t) / (1 - t ^ 2 * (L - N) ^ 2)) := by
  unfold cosTimeWindow; rfl

/-- Convolution-constructed frequency window `(1_{(N+L)/4} * ρ)(v)`. -/
def convFreqWindow (N L : ℝ) (ρ : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ w in (-(N + L) / 4)..((N + L) / 4), ρ (v - w)

theorem convFreqWindow_def (N L : ℝ) (ρ : ℝ → ℝ) :
    convFreqWindow N L ρ = fun v : ℝ ↦
      ∫ w in (-(N + L) / 4)..((N + L) / 4), ρ (v - w) := by
  unfold convFreqWindow; rfl

@[simp, grind =]
theorem convFreqWindow_apply (N L : ℝ) (ρ : ℝ → ℝ) (v : ℝ) :
    convFreqWindow N L ρ v =
      ∫ w in (-(N + L) / 4)..((N + L) / 4), ρ (v - w) := by
  unfold convFreqWindow; rfl

/-- Time-domain kernel `ψ_conv(t) = ((N + L) / 2) sinc((N + L) π t / 2) ρ̌(t)`. -/
def convTimeWindow (N L : ℝ) (ρCheck : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((N + L) / 2) * Real.sinc (((N + L) / 2) * Real.pi * t) * ρCheck t

theorem convTimeWindow_def (N L : ℝ) (ρCheck : ℝ → ℝ) :
    convTimeWindow N L ρCheck = fun t : ℝ ↦
      ((N + L) / 2) * Real.sinc (((N + L) / 2) * Real.pi * t) * ρCheck t := by
  unfold convTimeWindow; rfl

@[simp, grind =]
theorem convTimeWindow_apply (N L : ℝ) (ρCheck : ℝ → ℝ) (t : ℝ) :
    convTimeWindow N L ρCheck t =
      ((N + L) / 2) * Real.sinc (((N + L) / 2) * Real.pi * t) * ρCheck t := by
  unfold convTimeWindow; rfl

/-- Second-order B-spline convolved time-domain kernel `ψ_{conv, 2}(t)`. -/
def bspline2TimeWindow (N L t : ℝ) : ℝ :=
  ((N + L) / 2) * Real.sinc (((N + L) / 2) * Real.pi * t) *
    (Real.sinc (((L - N) / 4) * Real.pi * t)) ^ 2

theorem bspline2TimeWindow_def (N L : ℝ) :
    bspline2TimeWindow N L = fun t : ℝ ↦
      ((N + L) / 2) * Real.sinc (((N + L) / 2) * Real.pi * t) *
        (Real.sinc (((L - N) / 4) * Real.pi * t)) ^ 2 := by
  unfold bspline2TimeWindow; rfl

@[simp, grind =]
theorem bspline2TimeWindow_apply (N L t : ℝ) :
    bspline2TimeWindow N L t =
      ((N + L) / 2) * Real.sinc (((N + L) / 2) * Real.pi * t) *
        (Real.sinc (((L - N) / 4) * Real.pi * t)) ^ 2 := by
  unfold bspline2TimeWindow; rfl

/-- Natterer's infinitely differentiable compactly supported mollifier `ρ_∞(v)`. -/
def nattererDensity (N L v : ℝ) : ℝ :=
  if |v| < (L - N) / 4 then
    (1 / (2 * ∫ u in (0 : ℝ)..((L - N) / 4), Real.exp (((4 * u / (L - N)) ^ 2 - 1)⁻¹))) *
      Real.exp (((4 * v / (L - N)) ^ 2 - 1)⁻¹)
  else 0

theorem nattererDensity_def (N L : ℝ) :
    nattererDensity N L = fun v : ℝ ↦
      if |v| < (L - N) / 4 then
        (1 / (2 * ∫ u in (0 : ℝ)..((L - N) / 4), Real.exp (((4 * u / (L - N)) ^ 2 - 1)⁻¹))) *
          Real.exp (((4 * v / (L - N)) ^ 2 - 1)⁻¹)
      else 0 := by
  unfold nattererDensity; rfl

@[simp, grind =]
theorem nattererDensity_apply (N L v : ℝ) :
    nattererDensity N L v =
      if |v| < (L - N) / 4 then
        (1 / (2 * ∫ u in (0 : ℝ)..((L - N) / 4), Real.exp (((4 * u / (L - N)) ^ 2 - 1)⁻¹))) *
          Real.exp (((4 * v / (L - N)) ^ 2 - 1)⁻¹)
      else 0 := by
  unfold nattererDensity; rfl

/-! ### 4. Time-Domain Window Regularization -/

/-- Membership `φ ∈ Φ_{m/L}` for a compactly supported time window function `φ : ℝ → [0, 1]`. -/
def IsTimeWindow (L : ℝ) (m : ℕ) (φ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, φ t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t : ℝ, (m : ℝ) / L < |t| → φ t = 0) ∧
    Function.Even φ ∧
    ContinuousOn φ (Icc (-((m : ℝ) / L)) ((m : ℝ) / L)) ∧
    AntitoneOn φ (Icc (0 : ℝ) ((m : ℝ) / L)) ∧
    φ 0 = 1

theorem isTimeWindow_def (L : ℝ) (m : ℕ) (φ : ℝ → ℝ) :
    IsTimeWindow L m φ = ((∀ t : ℝ, φ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ, (m : ℝ) / L < |t| → φ t = 0) ∧
      Function.Even φ ∧
      ContinuousOn φ (Icc (-((m : ℝ) / L)) ((m : ℝ) / L)) ∧
      AntitoneOn φ (Icc (0 : ℝ) ((m : ℝ) / L)) ∧
      φ 0 = 1) := by
  unfold IsTimeWindow; rfl

@[simp, grind =]
theorem isTimeWindow_iff {L : ℝ} {m : ℕ} {φ : ℝ → ℝ} :
    IsTimeWindow L m φ ↔ (∀ t : ℝ, φ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ, (m : ℝ) / L < |t| → φ t = 0) ∧
      Function.Even φ ∧
      ContinuousOn φ (Icc (-((m : ℝ) / L)) ((m : ℝ) / L)) ∧
      AntitoneOn φ (Icc (0 : ℝ) ((m : ℝ) / L)) ∧
      φ 0 = 1 := by
  unfold IsTimeWindow; exact Iff.rfl

/-- Shape parameter `β = π m (L - N) / L` for the `sinh`-type and cKB windows. -/
def windowBeta (N L : ℝ) (m : ℕ) : ℝ :=
  Real.pi * (m : ℝ) * (L - N) / L

theorem windowBeta_def (N L : ℝ) (m : ℕ) :
    windowBeta N L m = Real.pi * (m : ℝ) * (L - N) / L := by
  unfold windowBeta; rfl

@[simp, grind =]
theorem windowBeta_apply (N L : ℝ) (m : ℕ) :
    windowBeta N L m = Real.pi * (m : ℝ) * (L - N) / L := by
  unfold windowBeta; rfl

/-- The `sinh`-type time window function
`φ_sinh(t) = Real.sinhWindow (windowBeta N L m) (m / L) t`. -/
def sinhWindow (N L : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  Real.sinhWindow (windowBeta N L m) ((m : ℝ) / L) t

theorem sinhWindow_def (N L : ℝ) (m : ℕ) :
    sinhWindow N L m = fun t : ℝ ↦ Real.sinhWindow (windowBeta N L m) ((m : ℝ) / L) t := by
  unfold sinhWindow; rfl

@[simp, grind =]
theorem sinhWindow_apply (N L : ℝ) (m : ℕ) (t : ℝ) :
    sinhWindow N L m t = Real.sinhWindow (windowBeta N L m) ((m : ℝ) / L) t := by
  unfold sinhWindow; rfl

/-- The continuous Kaiser–Bessel (cKB) time window function `φ_cKB(t)`. -/
def cKBWindow (N L : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  if |t| ≤ (m : ℝ) / L then
    (Real.besselI 0 (windowBeta N L m * Real.sqrt (1 - (L * t / (m : ℝ)) ^ 2)) - 1) /
      (Real.besselI 0 (windowBeta N L m) - 1)
  else 0

theorem cKBWindow_def (N L : ℝ) (m : ℕ) :
    cKBWindow N L m = fun t : ℝ ↦
      if |t| ≤ (m : ℝ) / L then
        (Real.besselI 0 (windowBeta N L m * Real.sqrt (1 - (L * t / (m : ℝ)) ^ 2)) - 1) /
          (Real.besselI 0 (windowBeta N L m) - 1)
      else 0 := by
  unfold cKBWindow; rfl

@[simp, grind =]
theorem cKBWindow_apply (N L : ℝ) (m : ℕ) (t : ℝ) :
    cKBWindow N L m t =
      if |t| ≤ (m : ℝ) / L then
        (Real.besselI 0 (windowBeta N L m * Real.sqrt (1 - (L * t / (m : ℝ)) ^ 2)) - 1) /
          (Real.besselI 0 (windowBeta N L m) - 1)
      else 0 := by
  unfold cKBWindow; rfl

/-- Explicit Fourier transform `φ̂_cKB(v)` of the continuous Kaiser–Bessel window. -/
def cKBWindowFT (N L : ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  let β := windowBeta N L m
  let w := 2 * Real.pi * (m : ℝ) / (β * L) * v
  (2 * (m : ℝ) / ((Real.besselI 0 β - 1) * L)) *
    if |w| < 1 then
      Real.sinh (β * Real.sqrt (1 - w ^ 2)) / (β * Real.sqrt (1 - w ^ 2)) - Real.sinc (β * w)
    else
      Real.sinc (β * Real.sqrt (w ^ 2 - 1)) - Real.sinc (β * w)

theorem cKBWindowFT_def (N L : ℝ) (m : ℕ) :
    cKBWindowFT N L m = fun v : ℝ ↦
      let β := windowBeta N L m
      let w := 2 * Real.pi * (m : ℝ) / (β * L) * v
      (2 * (m : ℝ) / ((Real.besselI 0 β - 1) * L)) *
        if |w| < 1 then
          Real.sinh (β * Real.sqrt (1 - w ^ 2)) / (β * Real.sqrt (1 - w ^ 2)) - Real.sinc (β * w)
        else
          Real.sinc (β * Real.sqrt (w ^ 2 - 1)) - Real.sinc (β * w) := by
  unfold cKBWindowFT; rfl

@[simp, grind =]
theorem cKBWindowFT_apply (N L : ℝ) (m : ℕ) (v : ℝ) :
    cKBWindowFT N L m v =
      let β := windowBeta N L m
      let w := 2 * Real.pi * (m : ℝ) / (β * L) * v
      (2 * (m : ℝ) / ((Real.besselI 0 β - 1) * L)) *
        if |w| < 1 then
          Real.sinh (β * Real.sqrt (1 - w ^ 2)) / (β * Real.sqrt (1 - w ^ 2)) - Real.sinc (β * w)
        else
          Real.sinc (β * Real.sqrt (w ^ 2 - 1)) - Real.sinc (β * w) := by
  unfold cKBWindowFT; rfl

/-- The regularized `sinc` kernel `ξ(t) = sinc(L π t) φ(t)`. -/
def regSincKernel (L : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sinc (L * Real.pi * t) * φ t

theorem regSincKernel_def (L : ℝ) (φ : ℝ → ℝ) :
    regSincKernel L φ = fun t : ℝ ↦ Real.sinc (L * Real.pi * t) * φ t := by
  unfold regSincKernel; rfl

@[simp, grind =]
theorem regSincKernel_apply (L : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    regSincKernel L φ t = Real.sinc (L * Real.pi * t) * φ t := by
  unfold regSincKernel; rfl

/-- The regularized Shannon sampling series `(R_{φ, m} f)(t)`. -/
def regShannonSum (L : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, f ((k : ℝ) / L) * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ)

theorem regShannonSum_def (L : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℂ) :
    regShannonSum L φ f = fun t : ℝ ↦
      ∑' k : ℤ, f ((k : ℝ) / L) * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) := by
  unfold regShannonSum; rfl

@[simp, grind =]
theorem regShannonSum_apply (L : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℂ) (t : ℝ) :
    regShannonSum L φ f t =
      ∑' k : ℤ, f ((k : ℝ) / L) * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) := by
  unfold regShannonSum; rfl

/-- Finite symmetric truncation `∑_{k = -M}^{M} f(k / L) ξ(t - k / L)` of `R_{φ, m} f`. -/
def regShannonTruncSum (L : ℝ) (M : ℕ) (φ : ℝ → ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    f ((k : ℝ) / L) * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ)

theorem regShannonTruncSum_def (L : ℝ) (M : ℕ) (φ : ℝ → ℝ) (f : ℝ → ℂ) :
    regShannonTruncSum L M φ f = fun t : ℝ ↦
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        f ((k : ℝ) / L) * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) := by
  unfold regShannonTruncSum; rfl

@[simp, grind =]
theorem regShannonTruncSum_apply (L : ℝ) (M : ℕ) (φ : ℝ → ℝ) (f : ℝ → ℂ) (t : ℝ) :
    regShannonTruncSum L M φ f t =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        f ((k : ℝ) / L) * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) := by
  unfold regShannonTruncSum; rfl

/-- Aliasing/frequency-truncation error constant `E_1(m, N, L)`. -/
def errorConstE1 (_m : ℕ) (N L : ℝ) (φHat : ℝ → ℝ) : ℝ :=
  Real.sqrt N *
    sSup ((fun v : ℝ ↦ |1 - ∫ u in (v - L / 2)..(v + L / 2), φHat u|) '' Icc (-N / 2) (N / 2))

theorem errorConstE1_def (m : ℕ) (N L : ℝ) (φHat : ℝ → ℝ) :
    errorConstE1 m N L φHat = Real.sqrt N *
      sSup ((fun v : ℝ ↦ |1 - ∫ u in (v - L / 2)..(v + L / 2), φHat u|) ''
        Icc (-N / 2) (N / 2)) := by
  unfold errorConstE1; rfl

/-- Time-truncation boundary error constant `E_2(m, L) = √(2L) / (π m) φ(m / L)`. -/
def errorConstE2 (m : ℕ) (L : ℝ) (φ : ℝ → ℝ) : ℝ :=
  Real.sqrt (2 * L) / (Real.pi * (m : ℝ)) * φ ((m : ℝ) / L)

theorem errorConstE2_def (m : ℕ) (L : ℝ) (φ : ℝ → ℝ) :
    errorConstE2 m L φ = Real.sqrt (2 * L) / (Real.pi * (m : ℝ)) * φ ((m : ℝ) / L) := by
  unfold errorConstE2; rfl

/-- Normalized unit-`L²`-norm bandlimited benchmark function
`f(t) = √(4N/5) [sinc(N π t) + (1/2) sinc(N π (t - 1))]`. -/
def testBandlimitedFn (N : ℝ) (t : ℝ) : ℂ :=
  ((Real.sqrt (4 * N / 5) *
    (Real.sinc (N * Real.pi * t) + (1 / 2) * Real.sinc (N * Real.pi * (t - 1))) : ℝ) : ℂ)

theorem testBandlimitedFn_def (N : ℝ) :
    testBandlimitedFn N = fun t : ℝ ↦
      ((Real.sqrt (4 * N / 5) *
        (Real.sinc (N * Real.pi * t) + (1 / 2) * Real.sinc (N * Real.pi * (t - 1))) : ℝ) : ℂ) := by
  unfold testBandlimitedFn; rfl

@[simp, grind =]
theorem testBandlimitedFn_apply (N : ℝ) (t : ℝ) :
    testBandlimitedFn N t =
      ((Real.sqrt (4 * N / 5) *
        (Real.sinc (N * Real.pi * t) + (1 / 2) * Real.sinc (N * Real.pi * (t - 1))) : ℝ) : ℂ) := by
  unfold testBandlimitedFn; rfl

end Papers.arxiv_2306_17594
