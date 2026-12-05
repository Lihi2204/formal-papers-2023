module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiba Nassar, Krzysztof Podgórski, "Splinets
   1.5.0 -- Periodic Splinets", arXiv:2302.07552v1, https://arxiv.org/abs/2302.07552. Original
   paper copyright (c) 2023 Hiba Nassar and Krzysztof Podgórski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Shared Definitions for Periodic Splinets and Circular Wind Data

This module defines the value-coupled return structure of the `project()` orthogonal splinet
decomposition operator and the four-variate circular wind time-series types and sample-mean
operators for Hiba Nassar and Krzysztof Podgórski, *Splinets 1.5.0 -- Periodic Splinets*
(`arXiv:2302.07552v1`), formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `SplinetProjectResult`, `mkSplinetProjectResult`: value-coupled return structure of
  `project()` (Section 6, lines 376–383).
* `WindDailySample`, `WindTimeSeries`: four-variate daily circular functional time series at
  `10m` and `50m` heights (Section 6, line 352).
* `sampleMean`, `windSampleMean`: empirical `M`-day functional sample mean (Section 6,
  lines 405–411).
-/

public section

namespace Papers.arxiv_2302_07552

open scoped RealInnerProductSpace

/-- Return value of the `project()` orthogonal splinet projection operator (Section 6,
lines 376–383), coupling `coeff` and `sp` to `input` and `basis`. -/
@[ext]
structure SplinetProjectResult (ι H : Type*) [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- Original input element (`onsp$input`). -/
  input : H
  /-- Selected splinet basis (`onsp$basis`). -/
  basis : ι → H
  /-- Decomposition coefficients (`onsp$coeff`) in the basis `basis`. -/
  coeff : ι → ℝ
  /-- Projected element (`onsp$sp`) in the spline space. -/
  sp : H
  /-- Value-coupling equation for coefficients: `coeff i = ⟪input, basis i⟫`. -/
  coeff_eq : ∀ i, coeff i = ⟪input, basis i⟫
  /-- Value-coupling equation for projection: `sp = ∑ i, coeff i • basis i`. -/
  sp_eq : sp = ∑ i, coeff i • basis i

/-- Construct a `SplinetProjectResult` from a basis `ψ : ι → H` and an input element `f : H`. -/
noncomputable def mkSplinetProjectResult {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ψ : ι → H) (f : H) :
    SplinetProjectResult ι H where
  input := f
  basis := ψ
  coeff := fun i ↦ ⟪f, ψ i⟫
  sp := ∑ i : ι, ⟪f, ψ i⟫ • ψ i
  coeff_eq := fun _ ↦ rfl
  sp_eq := rfl

@[simp]
theorem mkSplinetProjectResult_input {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ψ : ι → H) (f : H) :
    (mkSplinetProjectResult ψ f).input = f := by
  unfold mkSplinetProjectResult
  rfl

@[simp]
theorem mkSplinetProjectResult_basis {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ψ : ι → H) (f : H) :
    (mkSplinetProjectResult ψ f).basis = ψ := by
  unfold mkSplinetProjectResult
  rfl

@[simp]
theorem mkSplinetProjectResult_coeff {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ψ : ι → H) (f : H) :
    (mkSplinetProjectResult ψ f).coeff = fun i ↦ ⟪f, ψ i⟫ := by
  unfold mkSplinetProjectResult
  rfl

@[simp]
theorem mkSplinetProjectResult_sp {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ψ : ι → H) (f : H) :
    (mkSplinetProjectResult ψ f).sp = ∑ i : ι, ⟪f, ψ i⟫ • ψ i := by
  unfold mkSplinetProjectResult
  rfl

/-- One daily observation `X_i = (f_i^(10), v_i^(10), f_i^(50), v_i^(50))` of the four-variate
circular functional time series at heights `10m` and `50m` (Section 6, line 352), with direction
densities in `H_f` and wind-speed curves in `H_v`. -/
@[ext]
structure WindDailySample (H_f H_v : Type*) where
  /-- Wind-direction distribution density `f^(10)` at `10m`. -/
  dir10 : H_f
  /-- Wind-speed vs. direction curve `v^(10)` at `10m`. -/
  speed10 : H_v
  /-- Wind-direction distribution density `f^(50)` at `50m`. -/
  dir50 : H_f
  /-- Wind-speed vs. direction curve `v^(50)` at `50m`. -/
  speed50 : H_v

/-- `M`-day circular functional time series `X_1, …, X_M` (in the paper's dataset, `M = 64`). -/
abbrev WindTimeSeries (M : ℕ) (H_f H_v : Type*) :=
  Fin M → WindDailySample H_f H_v

/-- Empirical sample mean `(1 / M) ∑_{i=1}^M g_i` of `M` observations in a real vector space. -/
noncomputable def sampleMean {M : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (g : Fin M → H) : H :=
  ((M : ℝ)⁻¹) • ∑ i : Fin M, g i

/-- Unapplied definitional equality for `sampleMean`. -/
theorem sampleMean_def {M : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H] :
    (sampleMean : (Fin M → H) → H) = fun g ↦ ((M : ℝ)⁻¹) • ∑ i : Fin M, g i := by
  unfold sampleMean
  rfl

/-- Applied definitional equality for `sampleMean`. -/
@[simp]
theorem sampleMean_apply {M : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (g : Fin M → H) :
    sampleMean g = ((M : ℝ)⁻¹) • ∑ i : Fin M, g i := by
  unfold sampleMean
  rfl

/-- Componentwise sample mean of an `M`-day four-variate wind time series (in particular for
`M = 64` days in Figure 10). -/
noncomputable def windSampleMean {M : ℕ} {H_f H_v : Type*} [AddCommMonoid H_f] [Module ℝ H_f]
    [AddCommMonoid H_v] [Module ℝ H_v] (X : WindTimeSeries M H_f H_v) :
    WindDailySample H_f H_v where
  dir10 := sampleMean (fun i ↦ (X i).dir10)
  speed10 := sampleMean (fun i ↦ (X i).speed10)
  dir50 := sampleMean (fun i ↦ (X i).dir50)
  speed50 := sampleMean (fun i ↦ (X i).speed50)

@[simp]
theorem windSampleMean_dir10 {M : ℕ} {H_f H_v : Type*} [AddCommMonoid H_f] [Module ℝ H_f]
    [AddCommMonoid H_v] [Module ℝ H_v] (X : WindTimeSeries M H_f H_v) :
    (windSampleMean X).dir10 = sampleMean (fun i ↦ (X i).dir10) := by
  unfold windSampleMean
  rfl

@[simp]
theorem windSampleMean_speed10 {M : ℕ} {H_f H_v : Type*} [AddCommMonoid H_f] [Module ℝ H_f]
    [AddCommMonoid H_v] [Module ℝ H_v] (X : WindTimeSeries M H_f H_v) :
    (windSampleMean X).speed10 = sampleMean (fun i ↦ (X i).speed10) := by
  unfold windSampleMean
  rfl

@[simp]
theorem windSampleMean_dir50 {M : ℕ} {H_f H_v : Type*} [AddCommMonoid H_f] [Module ℝ H_f]
    [AddCommMonoid H_v] [Module ℝ H_v] (X : WindTimeSeries M H_f H_v) :
    (windSampleMean X).dir50 = sampleMean (fun i ↦ (X i).dir50) := by
  unfold windSampleMean
  rfl

@[simp]
theorem windSampleMean_speed50 {M : ℕ} {H_f H_v : Type*} [AddCommMonoid H_f] [Module ℝ H_f]
    [AddCommMonoid H_v] [Module ℝ H_v] (X : WindTimeSeries M H_f H_v) :
    (windSampleMean X).speed50 = sampleMean (fun i ↦ (X i).speed50) := by
  unfold windSampleMean
  rfl

end Papers.arxiv_2302_07552
