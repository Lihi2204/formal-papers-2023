module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahad Al Basir, Jahangir Chowdhury, Delfim
   F. M. Torres, "Dynamics of a Double-Impulsive Control Model of Integrated Pest Management
   Using Perturbation Methods and Floquet Theory", arXiv:2304.13548 (v1),
   https://arxiv.org/abs/2304.13548, DOI: https://doi.org/10.3390/axioms12040391. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Papers.arxiv_2304_13548.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Extend
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Impulsive Pesticide Subsystems, Ergodic Period Integrals, and Logistic Crop Dynamics

This module formalizes under standard Lean axioms the decoupled impulsive biopesticide and
chemical pesticide subsystems, smooth first-period exponential branches, exact single- and
multi-period integrals, arbitrary-interval ergodic integral bounds, jump-cancelling pesticide
residuals, and the pest-free logistic crop subsystem for the double-impulsive integrated pest
management model of Al Basir, Chowdhury, and Torres (`arXiv:2304.13548v1`).

## Main declarations

- `IPMParams.vStarBranch`, `IPMParams.sStarBranch`, `IPMParams.integral_vStar_zero_τ₁`,
  `IPMParams.integral_sStar_zero_τ₂`, `IPMParams.integral_vStar_add_τ₁`,
  `IPMParams.integral_sStar_add_τ₂`: smooth first-period exponential branches and exact
  single-period integrals `vᵢ / γ` and `sᵢ / μ` of `vStar` and `sStar`.
- `IPMParams.integral_vStar_nat_mul_τ₁`, `IPMParams.integral_sStar_nat_mul_τ₂`,
  `IPMParams.integral_vStar_ge`, `IPMParams.integral_vStar_le`,
  `IPMParams.integral_sStar_ge`, `IPMParams.integral_sStar_le`: exact `N`-period integrals and
  ergodic two-sided bounds on arbitrary compact intervals `[a, b]` (`a ≤ b`) for general
  (not necessarily equal) periods `τ₁` and `τ₂`.
- `IPMParams.bioResidual`, `IPMParams.chemResidual`,
  `IPMParams.IsSolutionFrom.hasDerivAt_bioResidual`,
  `IPMParams.IsSolutionFrom.hasDerivAt_chemResidual`,
  `IPMParams.IsSolutionFrom.chemPesticide_eq`,
  `IPMParams.IsSolutionFrom.biopesticide_eq_of_infectedPest_eq_zero`,
  `IPMParams.IsSolutionFrom.biopesticide_ge_of_infectedPest_nonneg`,
  `IPMParams.IsSolutionFrom.tendsto_bioResidual_atTop_of_tendsto_infectedPest_zero`: jump
  cancellation, global differentiability across impulses on `(0, ∞)`, exact closed-form chemical and
  pest-free biopesticide solutions, lower comparison bounds, and asymptotic decay of `bioResidual`
  whenever `infectedPest` vanishes asymptotically.
- `Papers.arxiv_2304_13548.logisticCropSol`,
  `Papers.arxiv_2304_13548.crop_eq_logisticCropSol_of_pest_zero`,
  `Papers.arxiv_2304_13548.printedLogisticFormula`,
  `Papers.arxiv_2304_13548.not_hasDerivAt_printedLogisticFormula`,
  `Papers.arxiv_2304_13548.tendsto_printedLogisticFormula_zero`: exact solution and uniqueness
  for the pest-free logistic crop ODE together with the standing-assumption disproof of the sign
  misprint in the printed logistic formula.

## Source correspondence

- `\label{subsec3.2}`,
  `\label{mod7}`: `IPMParams.vStarBranch`, `IPMParams.sStarBranch`,
  `IPMParams.integral_vStar_zero_τ₁`, `IPMParams.integral_sStar_zero_τ₂`,
  `IPMParams.integral_vStar_nat_mul_τ₁`, `IPMParams.integral_sStar_nat_mul_τ₂`,
  `IPMParams.integral_vStar_ge`, `IPMParams.integral_vStar_le`,
  `IPMParams.integral_sStar_ge`, `IPMParams.integral_sStar_le`,
  `IPMParams.bioResidual`, `IPMParams.chemResidual`,
  `IPMParams.IsSolutionFrom.chemResidual_eq`, `IPMParams.IsSolutionFrom.chemPesticide_eq`,
  `IPMParams.IsSolutionFrom.biopesticide_eq_of_infectedPest_eq_zero`,
  `IPMParams.IsSolutionFrom.biopesticide_ge_of_infectedPest_nonneg`.
- `\label{subsec3.2}`, `\label{mod9}`: `logisticCropSol`,
  `hasDerivAt_logisticCropSol`, `tendsto_logisticCropSol_atTop`,
  `crop_eq_logisticCropSol_of_pest_zero`, `printedLogisticFormula`,
  `hasDerivAt_printedLogisticFormula`, `not_hasDerivAt_printedLogisticFormula`,
  `tendsto_printedLogisticFormula_zero`.
- `\label{subsec3.3}`, `\label{mod22}`:
  `IPMParams.IsSolutionFrom.eventually_sStar_sub_le_chemPesticide`,
  `IPMParams.IsSolutionFrom.eventually_vStar_sub_le_biopesticide`,
  `IPMParams.IsSolutionFrom.abs_bioResidual_le_of_forall_ge`,
  `IPMParams.IsSolutionFrom.tendsto_bioResidual_atTop_of_tendsto_infectedPest_zero`,
  `IPMParams.IsSolutionFrom.eventually_abs_bioResidual_le_of_tendsto_infectedPest_zero`.

## Formalization Notes

- In `\label{mod9}` of `arXiv:2304.13548v1`, the denominator of the pest-free logistic crop
  formula is printed with $\exp(r t)$ (`printedLogisticFormula`) rather than $\exp(-r t)$
  (`logisticCropSol`). Under the standing parameter assumptions $r > 0$, $k > 0$, and initial
  data $0 < x_0 < k$, `printedLogisticFormula` satisfies the negative-growth equation
  $\dot{x} = -r x (1 - x / k)$ rather than `\label{mod8}` (`not_hasDerivAt_printedLogisticFormula`)
  and decays to $0$ rather than converging to $k$ as $t \to \infty$
  (`tendsto_printedLogisticFormula_zero`). Replacing $\exp(r t)$ by $\exp(-r t)$ in
  `logisticCropSol` yields the unique solution of `\label{mod8}` converging to $k$.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2304_13548

/-! ## 1. Smooth First-Period Branches and Ergodic Period Integrals -/

namespace IPMParams

/-- Smooth exponential branch extending the first-period profile of `vStar` on `(0, τ₁]` to `ℝ`. -/
noncomputable def vStarBranch (p : IPMParams) (t : ℝ) : ℝ :=
  p.vᵢ * Real.exp (-p.γ * t) / (1 - Real.exp (-p.γ * p.τ₁))

/-- Smooth exponential branch extending the first-period profile of `sStar` on `(0, τ₂]` to `ℝ`. -/
noncomputable def sStarBranch (p : IPMParams) (t : ℝ) : ℝ :=
  p.sᵢ * Real.exp (-p.μ * t) / (1 - Real.exp (-p.μ * p.τ₂))

theorem vStarBranch_def (p : IPMParams) (t : ℝ) :
    p.vStarBranch t = p.vᵢ * Real.exp (-p.γ * t) / (1 - Real.exp (-p.γ * p.τ₁)) := rfl

theorem sStarBranch_def (p : IPMParams) (t : ℝ) :
    p.sStarBranch t = p.sᵢ * Real.exp (-p.μ * t) / (1 - Real.exp (-p.μ * p.τ₂)) := rfl

@[simp, grind =] theorem vStarBranch_zero (p : IPMParams) :
    p.vStarBranch 0 = p.vStarZeroPlus := by
  rw [vStarBranch_def, vStarZeroPlus_def, mul_zero, Real.exp_zero, mul_one]

@[simp, grind =] theorem sStarBranch_zero (p : IPMParams) :
    p.sStarBranch 0 = p.sStarZeroPlus := by
  rw [sStarBranch_def, sStarZeroPlus_def, mul_zero, Real.exp_zero, mul_one]

@[simp, grind =] theorem vStarBranch_τ₁ (p : IPMParams) :
    p.vStarBranch p.τ₁ = p.vStarMin := by
  rw [vStarBranch_def, vStarMin_def]

@[simp, grind =] theorem sStarBranch_τ₂ (p : IPMParams) :
    p.sStarBranch p.τ₂ = p.sStarMin := by
  rw [sStarBranch_def, sStarMin_def]

/-- Smoothness (`C^∞`) of the first-period biopesticide branch `vStarBranch` on `ℝ`. -/
@[fun_prop] theorem contDiff_vStarBranch (p : IPMParams) : ContDiff ℝ ⊤ p.vStarBranch := by
  rw [funext p.vStarBranch_def]; fun_prop

/-- Smoothness (`C^∞`) of the first-period chemical pesticide branch `sStarBranch` on `ℝ`. -/
@[fun_prop] theorem contDiff_sStarBranch (p : IPMParams) : ContDiff ℝ ⊤ p.sStarBranch := by
  rw [funext p.sStarBranch_def]; fun_prop

@[fun_prop] theorem continuous_vStarBranch (p : IPMParams) : Continuous p.vStarBranch :=
  p.contDiff_vStarBranch.continuous

@[fun_prop] theorem continuous_sStarBranch (p : IPMParams) : Continuous p.sStarBranch :=
  p.contDiff_sStarBranch.continuous

theorem hasDerivAt_vStarBranch (p : IPMParams) (t : ℝ) :
    HasDerivAt p.vStarBranch (-p.γ * p.vStarBranch t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -p.γ * s) (-p.γ) t := by
    simpa using (hasDerivAt_id t).const_mul (-p.γ)
  have hd := (hlin.exp.const_mul p.vᵢ).div_const (1 - Real.exp (-p.γ * p.τ₁))
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p.vStarBranch_def x).symm))
    |>.congr_deriv (by rw [vStarBranch_def]; ring)

theorem hasDerivAt_sStarBranch (p : IPMParams) (t : ℝ) :
    HasDerivAt p.sStarBranch (-p.μ * p.sStarBranch t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -p.μ * s) (-p.μ) t := by
    simpa using (hasDerivAt_id t).const_mul (-p.μ)
  have hd := (hlin.exp.const_mul p.sᵢ).div_const (1 - Real.exp (-p.μ * p.τ₂))
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p.sStarBranch_def x).symm))
    |>.congr_deriv (by rw [sStarBranch_def]; ring)

/-- On the first half-open period `(0, τ₁]`, `vStar` agrees pointwise with `vStarBranch`. -/
theorem vStar_eq_vStarBranch_of_mem_Ioc {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ}
    (ht : t ∈ Ioc 0 p.τ₁) : p.vStar t = p.vStarBranch t := by
  have ht' : t ∈ Ioc (((0 : ℕ) : ℝ) * p.τ₁) ((((0 : ℕ) : ℝ) + 1) * p.τ₁) := by simpa using ht
  rw [p.vStar_eq_of_mem_Ioc hp 0 ht', vStarBranch_def]
  simp

/-- On the first half-open period `(0, τ₂]`, `sStar` agrees pointwise with `sStarBranch`. -/
theorem sStar_eq_sStarBranch_of_mem_Ioc {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ}
    (ht : t ∈ Ioc 0 p.τ₂) : p.sStar t = p.sStarBranch t := by
  have ht' : t ∈ Ioc (((0 : ℕ) : ℝ) * p.τ₂) ((((0 : ℕ) : ℝ) + 1) * p.τ₂) := by simpa using ht
  rw [p.sStar_eq_of_mem_Ioc hp 0 ht', sStarBranch_def]
  simp

/-- `vStar` is interval-integrable on every compact interval `[a, b]` under standing assumptions. -/
theorem intervalIntegrable_vStar {p : IPMParams} (hp : p.HasStandingAssumptions) (a b : ℝ) :
    IntervalIntegrable p.vStar volume a b := by
  have h0 : IntervalIntegrable p.vStar volume 0 p.τ₁ :=
    (p.continuous_vStarBranch.intervalIntegrable 0 p.τ₁).congr fun t ht ↦
      (p.vStar_eq_vStarBranch_of_mem_Ioc hp (uIoc_of_le hp.τ₁_nonneg ▸ ht)).symm
  exact (p.periodic_vStar hp).intervalIntegrable₀ hp.τ₁_ne_zero h0 a b

/-- `sStar` is interval-integrable on every compact interval `[a, b]` under standing assumptions. -/
theorem intervalIntegrable_sStar {p : IPMParams} (hp : p.HasStandingAssumptions) (a b : ℝ) :
    IntervalIntegrable p.sStar volume a b := by
  have h0 : IntervalIntegrable p.sStar volume 0 p.τ₂ :=
    (p.continuous_sStarBranch.intervalIntegrable 0 p.τ₂).congr fun t ht ↦
      (p.sStar_eq_sStarBranch_of_mem_Ioc hp (uIoc_of_le hp.τ₂_nonneg ▸ ht)).symm
  exact (p.periodic_sStar hp).intervalIntegrable₀ hp.τ₂_ne_zero h0 a b

/-- Exact integral of `vStar` over `[0, τ₁]`: `∫₀^{τ₁} v^*(t) dt = vᵢ / γ`. -/
theorem integral_vStar_zero_τ₁ {p : IPMParams} (hp : p.HasStandingAssumptions) :
    ∫ t in (0 : ℝ)..p.τ₁, p.vStar t = p.vᵢ / p.γ := by
  have hcongr : ∫ t in (0 : ℝ)..p.τ₁, p.vStar t = ∫ t in (0 : ℝ)..p.τ₁, p.vStarBranch t := by
    rw [integral_of_le hp.τ₁_nonneg, integral_of_le hp.τ₁_nonneg]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      p.vStar_eq_vStarBranch_of_mem_Ioc hp ht
  rw [hcongr]
  have hprim : ∀ t ∈ uIcc (0 : ℝ) p.τ₁,
      HasDerivAt (fun s ↦ -(p.vStarBranch s / p.γ)) (p.vStarBranch t) t := fun t _ ↦ by
    convert ((p.hasDerivAt_vStarBranch t).div_const p.γ).neg using 1
    field_simp [hp.γ_ne_zero]
  rw [integral_eq_sub_of_hasDerivAt hprim (p.continuous_vStarBranch.intervalIntegrable 0 p.τ₁),
    vStarBranch_τ₁, vStarBranch_zero]
  have hdiff : p.vStarZeroPlus - p.vStarMin = p.vᵢ := by
    linarith [p.vStarMin_add_vᵢ_eq_vStarZeroPlus hp]
  calc -(p.vStarMin / p.γ) - -(p.vStarZeroPlus / p.γ)
      = (p.vStarZeroPlus - p.vStarMin) / p.γ := by ring
    _ = p.vᵢ / p.γ := by rw [hdiff]

/-- Exact integral of `sStar` over `[0, τ₂]`: `∫₀^{τ₂} s^*(t) dt = sᵢ / μ`. -/
theorem integral_sStar_zero_τ₂ {p : IPMParams} (hp : p.HasStandingAssumptions) :
    ∫ t in (0 : ℝ)..p.τ₂, p.sStar t = p.sᵢ / p.μ := by
  have hcongr : ∫ t in (0 : ℝ)..p.τ₂, p.sStar t = ∫ t in (0 : ℝ)..p.τ₂, p.sStarBranch t := by
    rw [integral_of_le hp.τ₂_nonneg, integral_of_le hp.τ₂_nonneg]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      p.sStar_eq_sStarBranch_of_mem_Ioc hp ht
  rw [hcongr]
  have hprim : ∀ t ∈ uIcc (0 : ℝ) p.τ₂,
      HasDerivAt (fun s ↦ -(p.sStarBranch s / p.μ)) (p.sStarBranch t) t := fun t _ ↦ by
    convert ((p.hasDerivAt_sStarBranch t).div_const p.μ).neg using 1
    field_simp [hp.μ_ne_zero]
  rw [integral_eq_sub_of_hasDerivAt hprim (p.continuous_sStarBranch.intervalIntegrable 0 p.τ₂),
    sStarBranch_τ₂, sStarBranch_zero]
  have hdiff : p.sStarZeroPlus - p.sStarMin = p.sᵢ := by
    linarith [p.sStarMin_add_sᵢ_eq_sStarZeroPlus hp]
  calc -(p.sStarMin / p.μ) - -(p.sStarZeroPlus / p.μ)
      = (p.sStarZeroPlus - p.sStarMin) / p.μ := by ring
    _ = p.sᵢ / p.μ := by rw [hdiff]

/-- Shifted full-period integral of `vStar`: `∫_a^{a + τ₁} v^*(t) dt = vᵢ / γ`. -/
theorem integral_vStar_add_τ₁ {p : IPMParams} (hp : p.HasStandingAssumptions) (a : ℝ) :
    ∫ t in a..(a + p.τ₁), p.vStar t = p.vᵢ / p.γ := by
  rw [(p.periodic_vStar hp).intervalIntegral_add_eq a 0, zero_add, p.integral_vStar_zero_τ₁ hp]

/-- Shifted full-period integral of `sStar`: `∫_a^{a + τ₂} s^*(t) dt = sᵢ / μ`. -/
theorem integral_sStar_add_τ₂ {p : IPMParams} (hp : p.HasStandingAssumptions) (a : ℝ) :
    ∫ t in a..(a + p.τ₂), p.sStar t = p.sᵢ / p.μ := by
  rw [(p.periodic_sStar hp).intervalIntegral_add_eq a 0, zero_add, p.integral_sStar_zero_τ₂ hp]

/-- Exact integral of `vStar` over `N` consecutive periods `[a, a + N * τ₁]`. -/
theorem integral_vStar_nat_mul_τ₁ {p : IPMParams} (hp : p.HasStandingAssumptions) (a : ℝ)
    (N : ℕ) :
    ∫ t in a..(a + (N : ℝ) * p.τ₁), p.vStar t = (N : ℝ) * (p.vᵢ / p.γ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : a + ((N + 1 : ℕ) : ℝ) * p.τ₁ = a + (N : ℝ) * p.τ₁ + p.τ₁ := by
      push_cast; ring
    rw [hsplit, ← integral_add_adjacent_intervals
      (p.intervalIntegrable_vStar hp a (a + (N : ℝ) * p.τ₁))
      (p.intervalIntegrable_vStar hp (a + (N : ℝ) * p.τ₁) (a + (N : ℝ) * p.τ₁ + p.τ₁)),
      ih, p.integral_vStar_add_τ₁ hp (a + (N : ℝ) * p.τ₁)]
    push_cast; ring

/-- Exact integral of `sStar` over `N` consecutive periods `[a, a + N * τ₂]`. -/
theorem integral_sStar_nat_mul_τ₂ {p : IPMParams} (hp : p.HasStandingAssumptions) (a : ℝ)
    (N : ℕ) :
    ∫ t in a..(a + (N : ℝ) * p.τ₂), p.sStar t = (N : ℝ) * (p.sᵢ / p.μ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : a + ((N + 1 : ℕ) : ℝ) * p.τ₂ = a + (N : ℝ) * p.τ₂ + p.τ₂ := by
      push_cast; ring
    rw [hsplit, ← integral_add_adjacent_intervals
      (p.intervalIntegrable_sStar hp a (a + (N : ℝ) * p.τ₂))
      (p.intervalIntegrable_sStar hp (a + (N : ℝ) * p.τ₂) (a + (N : ℝ) * p.τ₂ + p.τ₂)),
      ih, p.integral_sStar_add_τ₂ hp (a + (N : ℝ) * p.τ₂)]
    push_cast; ring

private theorem integral_ge_of_nat_mul_period {f : ℝ → ℝ} {τ I₀ : ℝ} (hτ : 0 < τ)
    (hI₀ : 0 ≤ I₀) (hf_nonneg : ∀ t, 0 ≤ f t)
    (hf_int : ∀ a b, IntervalIntegrable f volume a b)
    (hf_mul : ∀ a (N : ℕ), ∫ t in a..(a + (N : ℝ) * τ), f t = (N : ℝ) * I₀)
    {a b : ℝ} (hab : a ≤ b) :
    (b - a) * (I₀ / τ) - I₀ ≤ ∫ t in a..b, f t := by
  let N : ℕ := ⌊(b - a) / τ⌋₊
  have hdiv_nonneg : 0 ≤ (b - a) / τ := div_nonneg (sub_nonneg.mpr hab) hτ.le
  have hN_le : (N : ℝ) * τ ≤ b - a := (le_div_iff₀ hτ).mp (Nat.floor_le hdiv_nonneg)
  have hlt_N1 : (b - a) / τ - 1 ≤ (N : ℝ) := by
    linarith [Nat.lt_floor_add_one ((b - a) / τ)]
  have haN : a ≤ a + (N : ℝ) * τ :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) hτ.le)
  have hNb : a + (N : ℝ) * τ ≤ b := by linarith
  calc (b - a) * (I₀ / τ) - I₀
      = ((b - a) / τ - 1) * I₀ := by ring
    _ ≤ (N : ℝ) * I₀ := mul_le_mul_of_nonneg_right hlt_N1 hI₀
    _ = ∫ t in a..(a + (N : ℝ) * τ), f t := (hf_mul a N).symm
    _ ≤ ∫ t in a..b, f t :=
        integral_mono_interval le_rfl haN hNb (ae_of_all _ hf_nonneg) (hf_int a b)

private theorem integral_le_of_nat_mul_period {f : ℝ → ℝ} {τ I₀ : ℝ} (hτ : 0 < τ)
    (hI₀ : 0 ≤ I₀) (hf_nonneg : ∀ t, 0 ≤ f t)
    (hf_int : ∀ a b, IntervalIntegrable f volume a b)
    (hf_mul : ∀ a (N : ℕ), ∫ t in a..(a + (N : ℝ) * τ), f t = (N : ℝ) * I₀)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, f t ≤ (b - a) * (I₀ / τ) + I₀ := by
  let N : ℕ := ⌊(b - a) / τ⌋₊
  have hdiv_nonneg : 0 ≤ (b - a) / τ := div_nonneg (sub_nonneg.mpr hab) hτ.le
  have hN_le : (N : ℝ) ≤ (b - a) / τ := Nat.floor_le hdiv_nonneg
  have hb_lt : b - a < ((N + 1 : ℕ) : ℝ) * τ := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one ((b - a) / τ))
  have hbN1 : b ≤ a + ((N + 1 : ℕ) : ℝ) * τ := by linarith
  have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ (b - a) / τ + 1 := by
    rw [Nat.cast_add, Nat.cast_one]; linarith
  calc ∫ t in a..b, f t
      ≤ ∫ t in a..(a + ((N + 1 : ℕ) : ℝ) * τ), f t :=
        integral_mono_interval le_rfl hab hbN1 (ae_of_all _ hf_nonneg)
          (hf_int a (a + ((N + 1 : ℕ) : ℝ) * τ))
    _ = ((N + 1 : ℕ) : ℝ) * I₀ := hf_mul a (N + 1)
    _ ≤ ((b - a) / τ + 1) * I₀ := mul_le_mul_of_nonneg_right hN1_le hI₀
    _ = (b - a) * (I₀ / τ) + I₀ := by ring

/-- Lower ergodic integral bound for `vStar` on any compact interval `[a, b]` (`a ≤ b`). -/
theorem integral_vStar_ge {p : IPMParams} (hp : p.HasStandingAssumptions) {a b : ℝ}
    (hab : a ≤ b) :
    (b - a) * (p.vᵢ / (p.γ * p.τ₁)) - p.vᵢ / p.γ ≤ ∫ t in a..b, p.vStar t := by
  rw [← div_div]
  exact integral_ge_of_nat_mul_period hp.τ₁_pos (div_nonneg hp.vᵢ_nonneg hp.γ_nonneg)
    (p.vStar_nonneg hp) (p.intervalIntegrable_vStar hp) (p.integral_vStar_nat_mul_τ₁ hp) hab

/-- Upper ergodic integral bound for `vStar` on any compact interval `[a, b]` (`a ≤ b`). -/
theorem integral_vStar_le {p : IPMParams} (hp : p.HasStandingAssumptions) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ t in a..b, p.vStar t ≤ (b - a) * (p.vᵢ / (p.γ * p.τ₁)) + p.vᵢ / p.γ := by
  rw [← div_div]
  exact integral_le_of_nat_mul_period hp.τ₁_pos (div_nonneg hp.vᵢ_nonneg hp.γ_nonneg)
    (p.vStar_nonneg hp) (p.intervalIntegrable_vStar hp) (p.integral_vStar_nat_mul_τ₁ hp) hab

/-- Lower ergodic integral bound for `sStar` on any compact interval `[a, b]` (`a ≤ b`). -/
theorem integral_sStar_ge {p : IPMParams} (hp : p.HasStandingAssumptions) {a b : ℝ}
    (hab : a ≤ b) :
    (b - a) * (p.sᵢ / (p.μ * p.τ₂)) - p.sᵢ / p.μ ≤ ∫ t in a..b, p.sStar t := by
  rw [← div_div]
  exact integral_ge_of_nat_mul_period hp.τ₂_pos (div_nonneg hp.sᵢ_nonneg hp.μ_nonneg)
    (p.sStar_nonneg hp) (p.intervalIntegrable_sStar hp) (p.integral_sStar_nat_mul_τ₂ hp) hab

/-- Upper ergodic integral bound for `sStar` on any compact interval `[a, b]` (`a ≤ b`). -/
theorem integral_sStar_le {p : IPMParams} (hp : p.HasStandingAssumptions) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ t in a..b, p.sStar t ≤ (b - a) * (p.sᵢ / (p.μ * p.τ₂)) + p.sᵢ / p.μ := by
  rw [← div_div]
  exact integral_le_of_nat_mul_period hp.τ₂_pos (div_nonneg hp.sᵢ_nonneg hp.μ_nonneg)
    (p.sStar_nonneg hp) (p.intervalIntegrable_sStar hp) (p.integral_sStar_nat_mul_τ₂ hp) hab

/-! ## 2. Jump-Cancelling Pesticide Residuals and Comparison Estimates -/

/-- Biopesticide residual `v(t) - v^*(t)` measuring deviation from the periodic pulse `vStar`. -/
noncomputable def bioResidual (p : IPMParams) (X : ℝ → State) (t : ℝ) : ℝ :=
  biopesticide (X t) - p.vStar t

/-- Chemical pesticide residual `s(t) - s^*(t)` measuring deviation from `sStar`. -/
noncomputable def chemResidual (p : IPMParams) (X : ℝ → State) (t : ℝ) : ℝ :=
  chemPesticide (X t) - p.sStar t

theorem bioResidual_def (p : IPMParams) (X : ℝ → State) (t : ℝ) :
    p.bioResidual X t = biopesticide (X t) - p.vStar t := rfl

theorem chemResidual_def (p : IPMParams) (X : ℝ → State) (t : ℝ) :
    p.chemResidual X t = chemPesticide (X t) - p.sStar t := rfl

theorem biopesticide_eq_bioResidual_add (p : IPMParams) (X : ℝ → State) (t : ℝ) :
    biopesticide (X t) = p.bioResidual X t + p.vStar t := by
  rw [bioResidual_def, sub_add_cancel]

theorem chemPesticide_eq_chemResidual_add (p : IPMParams) (X : ℝ → State) (t : ℝ) :
    chemPesticide (X t) = p.chemResidual X t + p.sStar t := by
  rw [chemResidual_def, sub_add_cancel]

@[simp, grind =] theorem bioResidual_pestFreeOrbit (p : IPMParams) (t : ℝ) :
    p.bioResidual p.pestFreeOrbit t = 0 := by
  rw [bioResidual_def, biopesticide_pestFreeOrbit, sub_self]

@[simp, grind =] theorem chemResidual_pestFreeOrbit (p : IPMParams) (t : ℝ) :
    p.chemResidual p.pestFreeOrbit t = 0 := by
  rw [chemResidual_def, chemPesticide_pestFreeOrbit, sub_self]

@[simp, grind =] theorem bioResidual_trivialPestFreeOrbit (p : IPMParams) (t : ℝ) :
    p.bioResidual p.trivialPestFreeOrbit t = 0 := by
  rw [bioResidual_def, biopesticide_trivialPestFreeOrbit, sub_self]

@[simp, grind =] theorem chemResidual_trivialPestFreeOrbit (p : IPMParams) (t : ℝ) :
    p.chemResidual p.trivialPestFreeOrbit t = 0 := by
  rw [chemResidual_def, chemPesticide_trivialPestFreeOrbit, sub_self]

private theorem hasDerivAt_of_away_from_impulseSet {p : IPMParams} (hp : p.HasStandingAssumptions)
    {f g : ℝ → ℝ} (hfg : ∀ s > 0, s ∉ p.impulseSet → HasDerivAt f (g s) s)
    {t : ℝ} (ht : 0 < t) (hf_cont : ContinuousAt f t) (hg_cont : ContinuousAt g t) :
    HasDerivAt f (g t) t := by
  let S : Set ℝ := Ioi 0 \ p.impulseSet
  have hS_deriv : ∀ s ∈ S, HasDerivAt f (g s) s := fun s hs ↦ hfg s hs.1 hs.2
  have hS_diff : DifferentiableOn ℝ f S := fun s hs ↦
    (hS_deriv s hs).differentiableAt.differentiableWithinAt
  have hS_gt : S ∈ 𝓝[>] t := by
    filter_upwards [Ioo_mem_nhdsGT (p.lt_nextImpulse hp t)] with s hs
    exact ⟨ht.trans hs.1, p.not_mem_impulseSet_of_mem_Ioo_nextImpulse hp t hs⟩
  obtain ⟨k, hk, -⟩ := p.existsUnique_mem_Ioc_impulseTime hp ht
  have hS_lt : S ∈ 𝓝[<] t := by
    filter_upwards [Ioo_mem_nhdsLT hk.1] with s hs
    exact ⟨(p.impulseTime_nonneg hp k).trans_lt hs.1,
      p.disjoint_Ioo_impulseTime_impulseSet hp k ⟨hs.1, hs.2.trans_le hk.2⟩⟩
  have hright : HasDerivWithinAt f (g t) (Ici t) t :=
    hasDerivWithinAt_Ici_of_tendsto_deriv hS_diff hf_cont.continuousWithinAt hS_gt
      ((hg_cont.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [hS_gt] with s hs using (hS_deriv s hs).deriv.symm))
  have hleft : HasDerivWithinAt f (g t) (Iic t) t :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hS_diff hf_cont.continuousWithinAt hS_lt
      ((hg_cont.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [hS_lt] with s hs using (hS_deriv s hs).deriv.symm))
  have hunion : HasDerivWithinAt f (g t) (Iic t ∪ Ici t) t := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

namespace IsSolutionFrom

/-- Right-hand initial limit of `bioResidual` at `t = 0⁺`. -/
theorem tendsto_bioResidual_zero_right {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) :
    Tendsto (p.bioResidual X) (𝓝[>] 0) (𝓝 (biopesticide X₀ - p.vStarZeroPlus)) := by
  rw [funext (p.bioResidual_def X)]
  exact (tendsto_state_iff.mp hX.tendsto_zero_right).2.2.2.1.sub (p.tendsto_vStar_zero_right hp)

/-- Right-hand initial limit of `chemResidual` at `t = 0⁺`. -/
theorem tendsto_chemResidual_zero_right {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) :
    Tendsto (p.chemResidual X) (𝓝[>] 0) (𝓝 (chemPesticide X₀ - p.sStarZeroPlus)) := by
  rw [funext (p.chemResidual_def X)]
  exact (tendsto_state_iff.mp hX.tendsto_zero_right).2.2.2.2.sub (p.tendsto_sStar_zero_right hp)

/-- Because `X` and `vStar` experience identical biopesticide jumps, `bioResidual` has zero jump
and is continuous at every `t > 0`. -/
theorem continuousAt_bioResidual {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (p.bioResidual X) t := by
  have hleft : ContinuousWithinAt (p.bioResidual X) (Iic t) t := by
    rw [funext (p.bioResidual_def X)]
    exact (continuousWithinAt_state_iff.mp (hX.continuousWithinAt_Iic ht)).2.2.2.1.sub
      (p.continuousWithinAt_vStar_Iic hp t)
  have hright_gt : ContinuousWithinAt (p.bioResidual X) (Ioi t) t := by
    change Tendsto (p.bioResidual X) (𝓝[>] t) (𝓝 (p.bioResidual X t))
    have hsub := ((tendsto_state_iff.mp (hX.tendsto_nhdsGT ht)).2.2.2.1).sub
      (p.tendsto_vStar_nhdsGT hp ht)
    rw [biopesticide_add, add_sub_add_right_eq_sub, ← p.bioResidual_def X t] at hsub
    exact hsub.congr fun s ↦ (p.bioResidual_def X s).symm
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨hleft, continuousWithinAt_Ioi_iff_Ici.mp hright_gt⟩

/-- Because `X` and `sStar` experience identical chemical pesticide jumps, `chemResidual` has zero
jump and is continuous at every `t > 0`. -/
theorem continuousAt_chemResidual {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (p.chemResidual X) t := by
  have hleft : ContinuousWithinAt (p.chemResidual X) (Iic t) t := by
    rw [funext (p.chemResidual_def X)]
    exact (continuousWithinAt_state_iff.mp (hX.continuousWithinAt_Iic ht)).2.2.2.2.sub
      (p.continuousWithinAt_sStar_Iic hp t)
  have hright_gt : ContinuousWithinAt (p.chemResidual X) (Ioi t) t := by
    change Tendsto (p.chemResidual X) (𝓝[>] t) (𝓝 (p.chemResidual X t))
    have hsub := ((tendsto_state_iff.mp (hX.tendsto_nhdsGT ht)).2.2.2.2).sub
      (p.tendsto_sStar_nhdsGT hp ht)
    rw [chemPesticide_add, add_sub_add_right_eq_sub, ← p.chemResidual_def X t] at hsub
    exact hsub.congr fun s ↦ (p.chemResidual_def X s).symm
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨hleft, continuousWithinAt_Ioi_iff_Ici.mp hright_gt⟩

/-- `bioResidual` is everywhere differentiable on `(0, ∞)`, including at impulse instants. -/
theorem hasDerivAt_bioResidual {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (p.bioResidual X)
      (p.θ * (p.d + p.δ) * infectedPest (X t) - p.γ * p.bioResidual X t) t := by
  refine hasDerivAt_of_away_from_impulseSet hp (fun s hs himp ↦ ?_) ht
    (hX.continuousAt_bioResidual hp ht)
    ((continuousAt_const.mul (hX.continuousAt_infectedPest ht)).sub
      (continuousAt_const.mul (hX.continuousAt_bioResidual hp ht)))
  have himp' : s ∉ p.bioImpulseSet ∧ s ∉ p.chemImpulseSet := by
    rwa [mem_impulseSet_iff, not_or] at himp
  have hv := (hasDerivAt_state_iff.mp (hX.hasDerivAt hs himp)).2.2.2.1
  rw [biopesticide_ipmDrift] at hv
  refine (hv.sub (p.hasDerivAt_vStar hp hs himp'.1)).congr_deriv ?_
  dsimp only [Pi.sub_apply, Pi.mul_apply]
  rw [p.bioResidual_def X s]; ring

/-- `chemResidual` is everywhere differentiable on `(0, ∞)`, including at impulse instants. -/
theorem hasDerivAt_chemResidual {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (p.chemResidual X) (-p.μ * p.chemResidual X t) t := by
  refine hasDerivAt_of_away_from_impulseSet hp (fun s hs himp ↦ ?_) ht
    (hX.continuousAt_chemResidual hp ht)
    (continuousAt_const.mul (hX.continuousAt_chemResidual hp ht))
  have himp' : s ∉ p.bioImpulseSet ∧ s ∉ p.chemImpulseSet := by
    rwa [mem_impulseSet_iff, not_or] at himp
  have hs_deriv := (hasDerivAt_state_iff.mp (hX.hasDerivAt hs himp)).2.2.2.2
  rw [chemPesticide_ipmDrift] at hs_deriv
  refine (hs_deriv.sub (p.hasDerivAt_sStar hp hs himp'.2)).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [p.chemResidual_def X s]; ring

private theorem eq_mul_exp_neg_of_hasDerivAt_neg_mul {f : ℝ → ℝ} {c f₀ : ℝ}
    (hf₀ : Tendsto f (𝓝[>] 0) (𝓝 f₀))
    (hderiv : ∀ s > 0, HasDerivAt f (-c * f s) s) {t : ℝ} (ht : 0 < t) :
    f t = f₀ * Real.exp (-c * t) := by
  let q : ℝ → ℝ := fun s ↦ f s * Real.exp (c * s)
  have hq_deriv : ∀ s > 0, HasDerivAt q 0 s := fun s hs ↦ by
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
    refine ((hderiv s hs).mul he).congr_deriv ?_
    ring
  have hmono : MonotoneOn q (Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun u hu ↦ (hq_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hq_deriv u (by simpa using hu)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn q (Ioi 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun u hu ↦ (hq_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hq_deriv u (by simpa using hu)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 f₀) := by
    simpa [q] using hf₀.mul
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0).mono_left
        nhdsWithin_le_nhds)
  have hq_const_lim : Tendsto q (𝓝[>] 0) (𝓝 (q t)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      exact (le_antisymm (hmono hs.1 ht hs.2.le) (hanti hs.1 ht hs.2.le)).symm)
  have hqt : f t * Real.exp (c * t) = f₀ := tendsto_nhds_unique hq_const_lim hq_lim
  calc f t = f t * Real.exp (c * t) * Real.exp (-c * t) := by
        rw [mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, mul_one]
    _ = f₀ * Real.exp (-c * t) := by rw [hqt]

/-- Exact closed-form exponential decay of `chemResidual` on `(0, ∞)` for every solution. -/
theorem chemResidual_eq {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    p.chemResidual X t = (chemPesticide X₀ - p.sStarZeroPlus) * Real.exp (-p.μ * t) :=
  eq_mul_exp_neg_of_hasDerivAt_neg_mul (hX.tendsto_chemResidual_zero_right hp)
    (fun _ hs ↦ hX.hasDerivAt_chemResidual hp hs) ht

/-- Exact closed-form formula for `chemPesticide (X t)` on `(0, ∞)` for every solution. -/
theorem chemPesticide_eq {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    chemPesticide (X t) =
      (chemPesticide X₀ - p.sStarZeroPlus) * Real.exp (-p.μ * t) + p.sStar t := by
  rw [p.chemPesticide_eq_chemResidual_add X t, hX.chemResidual_eq hp ht]

/-- Exponential convergence `chemResidual X t → 0` as `t → ∞` for every solution. -/
theorem tendsto_chemResidual_atTop {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) :
    Tendsto (p.chemResidual X) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ (chemPesticide X₀ - p.sStarZeroPlus) * Real.exp (-p.μ * t))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp
        ((tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp.μ_pos))))
  exact hexp.congr' (by filter_upwards [eventually_gt_atTop 0] with t ht using
    (hX.chemResidual_eq hp ht).symm)

/-- Asymptotic lower comparison bound `sStar t - ε ≤ chemPesticide (X t)` for large `t`. -/
theorem eventually_sStar_sub_le_chemPesticide {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∀ t ≥ T, p.sStar t - ε ≤ chemPesticide (X t) := by
  have hev := (tendsto_order.mp (hX.tendsto_chemResidual_atTop hp)).1 (-ε) (neg_lt_zero.mpr hε)
  rw [eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  refine ⟨max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1), fun t ht ↦ ?_⟩
  have hgt := hT₀ t ((le_max_left T₀ 1).trans ht)
  rw [p.chemResidual_def] at hgt
  linarith

/-- Exact closed-form exponential decay of `bioResidual` when `infectedPest` vanishes on
`(0, ∞)`. -/
theorem bioResidual_eq_of_infectedPest_eq_zero {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (hz : ∀ t > 0, infectedPest (X t) = 0) {t : ℝ} (ht : 0 < t) :
    p.bioResidual X t = (biopesticide X₀ - p.vStarZeroPlus) * Real.exp (-p.γ * t) :=
  eq_mul_exp_neg_of_hasDerivAt_neg_mul (hX.tendsto_bioResidual_zero_right hp)
    (fun s hs ↦ by
      simpa [hz s hs, neg_mul] using hX.hasDerivAt_bioResidual hp hs) ht

/-- Exact closed-form formula for `biopesticide (X t)` when `infectedPest` vanishes on `(0, ∞)`. -/
theorem biopesticide_eq_of_infectedPest_eq_zero {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (hz : ∀ t > 0, infectedPest (X t) = 0) {t : ℝ} (ht : 0 < t) :
    biopesticide (X t) =
      (biopesticide X₀ - p.vStarZeroPlus) * Real.exp (-p.γ * t) + p.vStar t := by
  rw [p.biopesticide_eq_bioResidual_add X t, hX.bioResidual_eq_of_infectedPest_eq_zero hp hz ht]

/-- Lower exponential comparison bound on `bioResidual` whenever `0 ≤ infectedPest (X t)` on
`(0, ∞)`. -/
theorem bioResidual_ge_of_infectedPest_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (hz : ∀ t > 0, 0 ≤ infectedPest (X t)) {t : ℝ} (ht : 0 < t) :
    (biopesticide X₀ - p.vStarZeroPlus) * Real.exp (-p.γ * t) ≤ p.bioResidual X t := by
  let q : ℝ → ℝ := fun s ↦ p.bioResidual X s * Real.exp (p.γ * s)
  have hq_deriv : ∀ s > 0,
      HasDerivAt q (p.θ * (p.d + p.δ) * infectedPest (X s) * Real.exp (p.γ * s)) s := fun s hs ↦ by
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (p.γ * u)) (p.γ * Real.exp (p.γ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul p.γ).exp
    refine ((hX.hasDerivAt_bioResidual hp hs).mul he).congr_deriv ?_
    ring
  have hmono : MonotoneOn q (Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun s hs ↦ (hq_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hq_deriv s (by simpa using hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs' : 0 < s := by simpa using hs
        exact mul_nonneg (mul_nonneg (mul_nonneg hp.θ_nonneg hp.d_add_δ_nonneg) (hz s hs'))
          (Real.exp_pos _).le)
  have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 (biopesticide X₀ - p.vStarZeroPlus)) := by
    simpa [q] using (hX.tendsto_bioResidual_zero_right hp).mul
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0).mono_left
        nhdsWithin_le_nhds)
  have hle_qt : biopesticide X₀ - p.vStarZeroPlus ≤ q t :=
    le_of_tendsto hq_lim (by
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs using hmono hs.1 ht hs.2.le)
  have hmul := mul_le_mul_of_nonneg_right hle_qt (Real.exp_pos (-p.γ * t)).le
  rwa [show q t * Real.exp (-p.γ * t) = p.bioResidual X t by
    dsimp [q]
    rw [mul_assoc, ← Real.exp_add, show p.γ * t + -p.γ * t = 0 by ring, Real.exp_zero, mul_one]]
    at hmul

/-- Lower comparison bound `(biopesticide X₀ - vStarZeroPlus) * exp(-γ t) + vStar t ≤
biopesticide (X t)` whenever `0 ≤ infectedPest (X t)` on `(0, ∞)`. -/
theorem biopesticide_ge_of_infectedPest_nonneg {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (hz : ∀ t > 0, 0 ≤ infectedPest (X t)) {t : ℝ} (ht : 0 < t) :
    (biopesticide X₀ - p.vStarZeroPlus) * Real.exp (-p.γ * t) + p.vStar t ≤
      biopesticide (X t) := by
  rw [p.biopesticide_eq_bioResidual_add X t]
  linarith [hX.bioResidual_ge_of_infectedPest_nonneg hp hz ht]

/-- Asymptotic lower comparison bound `vStar t - ε ≤ biopesticide (X t)` for large `t` whenever
`0 ≤ infectedPest (X t)` on `(0, ∞)`. -/
theorem eventually_vStar_sub_le_biopesticide {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (hz : ∀ t > 0, 0 ≤ infectedPest (X t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∀ t ≥ T, p.vStar t - ε ≤ biopesticide (X t) := by
  have hexp : Tendsto (fun t : ℝ ↦ (biopesticide X₀ - p.vStarZeroPlus) * Real.exp (-p.γ * t))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp.γ_pos)))
  have hev := (tendsto_order.mp hexp).1 (-ε) (neg_lt_zero.mpr hε)
  rw [eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  refine ⟨max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans ht)
  linarith [hT₀ t ((le_max_left T₀ 1).trans ht),
    hX.biopesticide_ge_of_infectedPest_nonneg hp hz ht_pos]

/-- Quantitative exponential decay bound on `|bioResidual X t|` over `[T, ∞)` whenever the viral
replication source is bounded in magnitude by `γ * η` on `[T, ∞)`. -/
theorem abs_bioResidual_le_of_forall_ge {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) {T η : ℝ} (hT : 0 < T) (hη : 0 ≤ η)
    (hbound : ∀ s ≥ T, |p.θ * (p.d + p.δ) * infectedPest (X s)| ≤ p.γ * η) {t : ℝ} (ht : T ≤ t) :
    |p.bioResidual X t| ≤ |p.bioResidual X T| * Real.exp (-p.γ * (t - T)) + η := by
  let qU : ℝ → ℝ := fun s ↦ (p.bioResidual X s - η) * Real.exp (p.γ * s)
  let qL : ℝ → ℝ := fun s ↦ (p.bioResidual X s + η) * Real.exp (p.γ * s)
  have hqU_deriv : ∀ s > 0, HasDerivAt qU
      ((p.θ * (p.d + p.δ) * infectedPest (X s) - p.γ * η) * Real.exp (p.γ * s)) s := fun s hs ↦ by
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (p.γ * u)) (p.γ * Real.exp (p.γ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul p.γ).exp
    refine (((hX.hasDerivAt_bioResidual hp hs).sub_const η).mul he).congr_deriv ?_
    ring
  have hqL_deriv : ∀ s > 0, HasDerivAt qL
      ((p.θ * (p.d + p.δ) * infectedPest (X s) + p.γ * η) * Real.exp (p.γ * s)) s := fun s hs ↦ by
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (p.γ * u)) (p.γ * Real.exp (p.γ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul p.γ).exp
    refine (((hX.hasDerivAt_bioResidual hp hs).add_const η).mul he).congr_deriv ?_
    ring
  have hanti : AntitoneOn qU (Ici T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (fun s hs ↦ (hqU_deriv s (hT.trans_le hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hqU_deriv s (hT.trans_le (interior_subset hs))).hasDerivWithinAt)
      (fun s hs ↦ by
        have hle : p.θ * (p.d + p.δ) * infectedPest (X s) - p.γ * η ≤ 0 := by
          linarith [(abs_le.mp (hbound s (interior_subset hs))).2]
        exact mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le)
  have hmono : MonotoneOn qL (Ici T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (fun s hs ↦ (hqL_deriv s (hT.trans_le hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hqL_deriv s (hT.trans_le (interior_subset hs))).hasDerivWithinAt)
      (fun s hs ↦ by
        have hge : 0 ≤ p.θ * (p.d + p.δ) * infectedPest (X s) + p.γ * η := by
          linarith [(abs_le.mp (hbound s (interior_subset hs))).1]
        exact mul_nonneg hge (Real.exp_pos _).le)
  have hU_step := mul_le_mul_of_nonneg_right
    (hanti le_rfl ht ht) (Real.exp_pos (-p.γ * t)).le
  have hL_step := mul_le_mul_of_nonneg_right
    (hmono le_rfl ht ht) (Real.exp_pos (-p.γ * t)).le
  have hexp_cancel : Real.exp (p.γ * t) * Real.exp (-p.γ * t) = 1 := by
    rw [← Real.exp_add, show p.γ * t + -p.γ * t = 0 by ring, Real.exp_zero]
  have hexp_shift : Real.exp (p.γ * T) * Real.exp (-p.γ * t) = Real.exp (-p.γ * (t - T)) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only [qU] at hU_step
  dsimp only [qL] at hL_step
  rw [mul_assoc, hexp_cancel, mul_one, mul_assoc, hexp_shift] at hU_step
  rw [mul_assoc, hexp_shift, mul_assoc, hexp_cancel, mul_one] at hL_step
  have hBT_upper : (p.bioResidual X T - η) * Real.exp (-p.γ * (t - T)) ≤
      |p.bioResidual X T| * Real.exp (-p.γ * (t - T)) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self (p.bioResidual X T)])
      (Real.exp_pos _).le
  have hBT_lower : -(|p.bioResidual X T| * Real.exp (-p.γ * (t - T))) ≤
      (p.bioResidual X T + η) * Real.exp (-p.γ * (t - T)) := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [neg_abs_le (p.bioResidual X T)])
      (Real.exp_pos _).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Whenever `infectedPest (X t) → 0` as `t → ∞`, the biopesticide residual `bioResidual X t`
also converges to `0` as `t → ∞`. -/
theorem tendsto_bioResidual_atTop_of_tendsto_infectedPest_zero {p : IPMParams}
    (hp : p.HasStandingAssumptions) {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (hz : Tendsto (fun t ↦ infectedPest (X t)) atTop (𝓝 0)) :
    Tendsto (p.bioResidual X) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsrc : Tendsto (fun s ↦ p.θ * (p.d + p.δ) * infectedPest (X s)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hz
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hsrc (p.γ * (ε / 2))
    (mul_pos hp.γ_pos (half_pos hε))
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  have hbound : ∀ s ≥ T, |p.θ * (p.d + p.δ) * infectedPest (X s)| ≤ p.γ * (ε / 2) := fun s hs ↦ by
    have hlt := hT₀ s ((le_max_left T₀ 1).trans hs)
    rw [Real.dist_eq, sub_zero] at hlt
    exact hlt.le
  have hdecay : Tendsto (fun t : ℝ ↦ |p.bioResidual X T| * Real.exp (-p.γ * (t - T)))
      atTop (𝓝 0) := by
    have hexp : Tendsto
        (fun t : ℝ ↦ (|p.bioResidual X T| * Real.exp (p.γ * T)) * Real.exp (-p.γ * t))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp.γ_pos)))
    refine hexp.congr fun t ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hev := (tendsto_order.mp hdecay).2 (ε / 2) (half_pos hε)
  rw [eventually_atTop] at hev
  obtain ⟨T₁, hT₁⟩ := hev
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have habs := hX.abs_bioResidual_le_of_forall_ge hp hT_pos (half_pos hε).le hbound
    ((le_max_left T T₁).trans ht)
  have hlt₁ := hT₁ t ((le_max_right T T₁).trans ht)
  rw [Real.dist_eq, sub_zero]
  linarith

/-- Whenever `infectedPest (X t) → 0` as `t → ∞`, for every `ε > 0` there exists `T > 0` such that
`|bioResidual X t| ≤ ε` for all `t ≥ T`. -/
theorem eventually_abs_bioResidual_le_of_tendsto_infectedPest_zero {p : IPMParams}
    (hp : p.HasStandingAssumptions) {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (hz : Tendsto (fun t ↦ infectedPest (X t)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∀ t ≥ T, |p.bioResidual X t| ≤ ε := by
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp
    (hX.tendsto_bioResidual_atTop_of_tendsto_infectedPest_zero hp hz) ε hε
  refine ⟨max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1), fun t ht ↦ ?_⟩
  have hlt := hT₀ t ((le_max_left T₀ 1).trans ht)
  rw [Real.dist_eq, sub_zero] at hlt
  exact hlt.le

end IsSolutionFrom

end IPMParams

/-! ## 3. Pest-Free Logistic Crop Subsystem and Sign-Misprint Disproof -/

/-- Exact logistic crop biomass trajectory `k x₀ / (x₀ + (k - x₀) exp(-r t))` solving
`x' = r x (1 - x / k)` with `x(0) = x₀`. -/
noncomputable def logisticCropSol (r k x₀ t : ℝ) : ℝ :=
  k * x₀ / (x₀ + (k - x₀) * Real.exp (-r * t))

theorem logisticCropSol_def (r k x₀ t : ℝ) :
    logisticCropSol r k x₀ t = k * x₀ / (x₀ + (k - x₀) * Real.exp (-r * t)) := rfl

@[simp, grind =] theorem logisticCropSol_const_zero (r k t : ℝ) :
    logisticCropSol r k 0 t = 0 := by
  simp [logisticCropSol_def]

@[simp, grind =] theorem logisticCropSol_zero_of_ne_zero {r k : ℝ} (hk : k ≠ 0) (x₀ : ℝ) :
    logisticCropSol r k x₀ 0 = x₀ := by
  rw [logisticCropSol_def, mul_zero, Real.exp_zero, mul_one, add_sub_cancel,
    mul_div_cancel_left₀ _ hk]

theorem logisticCropSol_zero {r k x₀ : ℝ} (h : x₀ = 0 ∨ k ≠ 0) :
    logisticCropSol r k x₀ 0 = x₀ := by
  rcases h with rfl | hk
  · exact logisticCropSol_const_zero r k 0
  · exact logisticCropSol_zero_of_ne_zero hk x₀

theorem logisticCropSol_const_k {r k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    logisticCropSol r k k t = k := by
  rw [logisticCropSol_def, sub_self, zero_mul, add_zero, mul_div_cancel_right₀ _ hk]

/-- Strict positivity of the logistic denominator `x₀ + (k - x₀) exp(-r t)` on `[0, ∞)` for all
`r ≥ 0`, `k > 0`, and `x₀ ≥ 0`. -/
theorem logisticCropDenom_pos {r k x₀ t : ℝ} (hr : 0 ≤ r) (hk : 0 < k) (hx₀ : 0 ≤ x₀)
    (ht : 0 ≤ t) : 0 < x₀ + (k - x₀) * Real.exp (-r * t) := by
  have hexp_pos : 0 < Real.exp (-r * t) := Real.exp_pos _
  have hexp_le_one : Real.exp (-r * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hid : x₀ + (k - x₀) * Real.exp (-r * t) =
      k * Real.exp (-r * t) + x₀ * (1 - Real.exp (-r * t)) := by ring
  rw [hid]
  exact add_pos_of_pos_of_nonneg (mul_pos hk hexp_pos)
    (mul_nonneg hx₀ (sub_nonneg.mpr hexp_le_one))

theorem logisticCropSol_nonneg {r k x₀ t : ℝ} (hr : 0 ≤ r) (hk : 0 < k) (hx₀ : 0 ≤ x₀)
    (ht : 0 ≤ t) : 0 ≤ logisticCropSol r k x₀ t :=
  div_nonneg (mul_nonneg hk.le hx₀) (logisticCropDenom_pos hr hk hx₀ ht).le

theorem logisticCropSol_pos {r k x₀ t : ℝ} (hr : 0 ≤ r) (hk : 0 < k) (hx₀ : 0 < x₀)
    (ht : 0 ≤ t) : 0 < logisticCropSol r k x₀ t :=
  div_pos (mul_pos hk hx₀) (logisticCropDenom_pos hr hk hx₀.le ht)

/-- For `r > 0`, `k > 0`, `x₀ ≥ 0`, and `t ≥ 0`, `logisticCropSol r k x₀` has classical derivative
`r * logisticCropSol r k x₀ t * (1 - logisticCropSol r k x₀ t / k)` at `t`. -/
theorem hasDerivAt_logisticCropSol {r k x₀ t : ℝ} (hr : 0 < r) (hk : 0 < k) (hx₀ : 0 ≤ x₀)
    (ht : 0 ≤ t) :
    HasDerivAt (logisticCropSol r k x₀)
      (r * logisticCropSol r k x₀ t * (1 - logisticCropSol r k x₀ t / k)) t := by
  let D : ℝ → ℝ := fun s ↦ x₀ + (k - x₀) * Real.exp (-r * s)
  have hDt : 0 < D t := logisticCropDenom_pos hr.le hk hx₀ ht
  have hD_deriv : HasDerivAt D ((k - x₀) * (-r * Real.exp (-r * t))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -r * s) (-r) t := by
      simpa using (hasDerivAt_id t).const_mul (-r)
    simpa [D, mul_comm (-r)] using (hlin.exp.const_mul (k - x₀)).const_add x₀
  have hquot : HasDerivAt (logisticCropSol r k x₀)
      ((0 * D t - k * x₀ * ((k - x₀) * (-r * Real.exp (-r * t)))) / D t ^ 2) t :=
    ((hasDerivAt_const t (k * x₀)).div hD_deriv hDt.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (logisticCropSol_def r k x₀ s).symm)
  refine hquot.congr_deriv ?_
  have hd_eq : D t = x₀ + (k - x₀) * Real.exp (-r * t) := rfl
  have hDt_ne : D t ≠ 0 := hDt.ne'
  rw [show logisticCropSol r k x₀ t = k * x₀ / D t from rfl]
  generalize D t = d at hd_eq hDt_ne ⊢
  field_simp [hDt_ne, hk.ne']
  subst hd_eq
  ring

/-- For `r > 0`, `x₀ > 0`, and any `k : ℝ`, `logisticCropSol r k x₀ t → k` as `t → ∞`. -/
theorem tendsto_logisticCropSol_atTop {r k x₀ : ℝ} (hr : 0 < r) (hx₀ : 0 < x₀) :
    Tendsto (logisticCropSol r k x₀) atTop (𝓝 k) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr))
  have hden : Tendsto (fun t : ℝ ↦ x₀ + (k - x₀) * Real.exp (-r * t)) atTop (𝓝 x₀) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  have hquot := (tendsto_const_nhds (x := k * x₀)).div hden hx₀.ne'
  rw [mul_div_cancel_right₀ k hx₀.ne'] at hquot
  exact hquot.congr fun t ↦ (logisticCropSol_def r k x₀ t).symm

/-- Uniqueness of the pest-free crop biomass trajectory: any impulsive IPM solution `X` with
`0 ≤ crop X₀` and identically zero susceptible and infected pest populations on `(0, ∞)` satisfies
`crop (X t) = logisticCropSol p.r p.k (crop X₀) t` for all `t > 0`. -/
theorem crop_eq_logisticCropSol_of_pest_zero {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) (hx₀ : 0 ≤ crop X₀)
    (hy : ∀ t > 0, susceptiblePest (X t) = 0) (hz : ∀ t > 0, infectedPest (X t) = 0)
    {t : ℝ} (ht : 0 < t) :
    crop (X t) = logisticCropSol p.r p.k (crop X₀) t := by
  let u : ℝ → ℝ := fun s ↦ if s ≤ 0 then crop X₀ else crop (X s)
  let v : ℝ → ℝ := logisticCropSol p.r p.k (crop X₀)
  have hu_cont : ContinuousOn u (Icc 0 t) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
      change Tendsto u (𝓝[>] 0) (𝓝 (u 0))
      have hu0 : u 0 = crop X₀ := by simp [u]
      rw [hu0]
      exact (tendsto_state_iff.mp hX.tendsto_zero_right).1.congr' (by
        filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
        simp [u, not_le.mpr hτ])
    · refine ((hX.continuousAt_crop hs_pos).congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hs_pos] with τ (hτ : 0 < τ)
      simp [u, not_le.mpr hτ]
  have hv_cont : ContinuousOn v (Icc 0 t) := fun s hs ↦
    (hasDerivAt_logisticCropSol hp.r_pos hp.k_pos hx₀ hs.1).continuousAt.continuousWithinAt
  let E : ℝ → ℝ := fun s ↦ (u s - v s) ^ 2
  let q : ℝ → ℝ := fun s ↦ 2 * p.r * (1 - (u s + v s) / p.k)
  have hq_cont : ContinuousOn q (Icc 0 t) :=
    continuousOn_const.mul (continuousOn_const.sub ((hu_cont.add hv_cont).div_const p.k))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
  have hE_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt E (q s * E s) s := fun s hs ↦ by
    have hu_d : HasDerivAt u (p.r * u s * (1 - u s / p.k)) s := by
      have hd := hX.hasDerivAt_crop hs.1
      rw [p.crop_ipmDrift, hy s hs.1, hz s hs.1, mul_zero, mul_zero, sub_zero, sub_zero] at hd
      have hev : u =ᶠ[𝓝 s] fun τ ↦ crop (X τ) := by
        filter_upwards [Ioi_mem_nhds hs.1] with τ (hτ : 0 < τ) using by simp [u, not_le.mpr hτ]
      have hus : u s = crop (X s) := by simp [u, not_le.mpr hs.1]
      rw [hus]
      exact hd.congr_of_eventuallyEq hev
    have hv_d : HasDerivAt v (p.r * v s * (1 - v s / p.k)) s :=
      hasDerivAt_logisticCropSol hp.r_pos hp.k_pos hx₀ hs.1.le
    refine ((hu_d.sub hv_d).pow 2).congr_deriv ?_
    dsimp [q, E]
    field_simp [hp.k_ne_zero]
    ring
  have hE_cont : ContinuousOn E (Icc 0 t) := (hu_cont.sub hv_cont).pow 2
  have hzero : E t = 0 := TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := C)
    hE_cont
    (fun s hs ↦ (hE_deriv s hs).differentiableAt)
    (by simp [E, u, v, logisticCropSol_zero_of_ne_zero hp.k_ne_zero])
    (fun s _ ↦ sq_nonneg _)
    (fun s hs ↦ by
      rw [(hE_deriv s hs).deriv]
      have hle : q s ≤ C :=
        (le_abs_self (q s)).trans (by simpa using hC s (Ioo_subset_Icc_self hs))
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _))
    ⟨ht.le, le_rfl⟩
  have huv : u t - v t = 0 := sq_eq_zero_iff.mp hzero
  have hut : u t = crop (X t) := by simp [u, not_le.mpr ht]
  dsimp only [v] at huv
  linarith

/-- Literal printed logistic formula `k x₀ / (x₀ + (k - x₀) exp(r t))` with `+r t` in the
exponent. -/
noncomputable def printedLogisticFormula (r k x₀ t : ℝ) : ℝ :=
  k * x₀ / (x₀ + (k - x₀) * Real.exp (r * t))

theorem printedLogisticFormula_def (r k x₀ t : ℝ) :
    printedLogisticFormula r k x₀ t = k * x₀ / (x₀ + (k - x₀) * Real.exp (r * t)) := rfl

theorem printedLogisticFormula_eq_neg_rate (r k x₀ t : ℝ) :
    printedLogisticFormula r k x₀ t = logisticCropSol (-r) k x₀ t := by
  simp [printedLogisticFormula_def, logisticCropSol_def]

/-- For any `r : ℝ`, `0 < x₀ < k`, and `t : ℝ`, `printedLogisticFormula r k x₀` satisfies the
negative-growth ODE `x' = -r x (1 - x / k)` at `t`. -/
theorem hasDerivAt_printedLogisticFormula {r k x₀ : ℝ} (hx₀ : 0 < x₀) (hxk : x₀ < k) (t : ℝ) :
    HasDerivAt (printedLogisticFormula r k x₀)
      (-r * printedLogisticFormula r k x₀ t * (1 - printedLogisticFormula r k x₀ t / k)) t := by
  have hk : 0 < k := hx₀.trans hxk
  let D : ℝ → ℝ := fun s ↦ x₀ + (k - x₀) * Real.exp (r * s)
  have hDt : 0 < D t := add_pos hx₀ (mul_pos (sub_pos.mpr hxk) (Real.exp_pos _))
  have hD_deriv : HasDerivAt D ((k - x₀) * (r * Real.exp (r * t))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ r * s) r t := by
      simpa using (hasDerivAt_id t).const_mul r
    simpa [D, mul_comm r] using (hlin.exp.const_mul (k - x₀)).const_add x₀
  have hquot : HasDerivAt (printedLogisticFormula r k x₀)
      ((0 * D t - k * x₀ * ((k - x₀) * (r * Real.exp (r * t)))) / D t ^ 2) t :=
    ((hasDerivAt_const t (k * x₀)).div hD_deriv hDt.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (printedLogisticFormula_def r k x₀ s).symm)
  refine hquot.congr_deriv ?_
  have hsol : printedLogisticFormula r k x₀ t = k * x₀ / D t := rfl
  rw [hsol]
  have hDt_ne : D t ≠ 0 := hDt.ne'
  have hk_ne : k ≠ 0 := hk.ne'
  field_simp [hDt_ne, hk_ne]
  dsimp only [D]
  ring

/-- Standing-assumption disproof of the printed logistic formula: for every `r > 0`, `0 < x₀ < k`,
and `t : ℝ`, `printedLogisticFormula r k x₀` fails to satisfy `x' = r x (1 - x / k)`. -/
theorem not_hasDerivAt_printedLogisticFormula {r k x₀ : ℝ} (hr : 0 < r) (hx₀ : 0 < x₀)
    (hxk : x₀ < k) (t : ℝ) :
    ¬ HasDerivAt (printedLogisticFormula r k x₀)
      (r * printedLogisticFormula r k x₀ t * (1 - printedLogisticFormula r k x₀ t / k)) t := by
  intro hpos
  have hk : 0 < k := hx₀.trans hxk
  have hneg := hasDerivAt_printedLogisticFormula (r := r) hx₀ hxk t
  have heq := hneg.unique hpos
  have hD_gt : x₀ < x₀ + (k - x₀) * Real.exp (r * t) :=
    lt_add_of_pos_right x₀ (mul_pos (sub_pos.mpr hxk) (Real.exp_pos _))
  have hy_pos : 0 < printedLogisticFormula r k x₀ t := by
    rw [printedLogisticFormula_def]
    exact div_pos (mul_pos hk hx₀) (hx₀.trans hD_gt)
  have hy_lt_k : printedLogisticFormula r k x₀ t < k := by
    rw [printedLogisticFormula_def, div_lt_iff₀ (hx₀.trans hD_gt)]
    exact mul_lt_mul_of_pos_left hD_gt hk
  have h1_pos : 0 < 1 - printedLogisticFormula r k x₀ t / k :=
    sub_pos.mpr ((div_lt_one hk).mpr hy_lt_k)
  have hrhs_pos :
      0 < r * printedLogisticFormula r k x₀ t * (1 - printedLogisticFormula r k x₀ t / k) :=
    mul_pos (mul_pos hr hy_pos) h1_pos
  linarith

/-- For every `r > 0` and `x₀ < k`, `printedLogisticFormula r k x₀ t → 0` as `t → ∞`. -/
theorem tendsto_printedLogisticFormula_zero {r k x₀ : ℝ} (hr : 0 < r) (hxk : x₀ < k) :
    Tendsto (printedLogisticFormula r k x₀) atTop (𝓝 0) := by
  rw [funext (printedLogisticFormula_def r k x₀)]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (r * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr)
  have hmul : Tendsto (fun t : ℝ ↦ (k - x₀) * Real.exp (r * t)) atTop atTop :=
    hexp.const_mul_atTop (sub_pos.mpr hxk)
  have hden : Tendsto (fun t : ℝ ↦ x₀ + (k - x₀) * Real.exp (r * t)) atTop atTop :=
    tendsto_atTop_add_const_left atTop x₀ hmul
  exact tendsto_const_nhds.div_atTop hden

end Papers.arxiv_2304_13548
