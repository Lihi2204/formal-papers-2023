module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, Alon Beck, Yohai Bar-Sinai,
   "Grokking in Linear Estimators -- A Solvable Model that Groks without Understanding",
   arXiv:2310.16441 (v1), https://arxiv.org/abs/2310.16441. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2310_16441.Basic
public import Papers.arxiv_2310_16441.MarchenkoPasturLosses
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Accuracy Mapping, Initialization/Noise Effects, and Late-Time Asymptotics

This module formalizes the error-function accuracy mapping `A(ε, L) = Erf(√(ε / (2 L)))`,
initialization rescaling and label-noise floors for single-output linear estimators, and the
late-time asymptotic expansions of the Marchenko-Pastur training and generalization losses in the
underparameterized regime `0 < λ < 1`.

## Main declarations

- `scalarAccuracy`, `gaussian_accuracy_eq_scalarAccuracy`, `dotProduct_gaussian_hasLaw`,
  `dotProduct_gaussian_accuracy_eq_scalarAccuracy`, `scalarAccuracy_quarter_eps`,
  `accuracy_factor_two_counterexample`: Gaussian accuracy formula `Erf(√(ε / (2 L)))`
  for `z = Dᵀ x`, threshold value `Erf(√2)` at `L = ε / 4`, and counterexample showing
  `P(|Z| ≤ √ε)` has prefactor `1` rather than `2`.
- `expected_sq_rescale_sub`, `expected_quadForm_rescale_sub`,
  `expected_gfTrainLossVec_rescale_init`, `expected_gfGenLossVec_rescale_init`,
  `scalarAccuracy_init_rescale`: initialization rescaling `S ↦ α S` on scalar and vector
  gradient-flow trajectories and equivalent threshold rescaling `ε ↦ 2 ε / (1 + α²)`.
- `labelNoise_expected_sq`, `labelNoise_gaussian_hasLaw`, `labelNoise_accuracy_lt_quarter_eps`,
  `tendsto_labelNoise_accuracy_atTop`: additive variance, sub-threshold accuracy saturation, and
  late-time accuracy limit under independent Gaussian label noise.
- `approxTrainLoss`, `approxGenLossGamma`, `approxGenLossLeading`,
  `hasDerivAt_approxGenLossGamma`, `tendsto_approxGenLossGamma_div_approxGenLossLeading`,
  `tendsto_mpTrainLoss_div_approxTrainLoss`, `tendsto_mpGenLoss_div_approxGenLossLeading`,
  `tendsto_mpGenLoss_div_approxGenLossGamma`: late-time asymptotic approximations and rigorous
  asymptotic equivalences for `0 < λ < 1`.

## Source correspondence

- `arXiv:2310.16441v1`, Section 3.1.2, Section 3.1.3
  (`\label{eq:approx_losses}` and initialization rescaling / label noise), and Appendix B
  (`\label{sec:app_grokking_time_difference}`, Eqs. `\ref{eq:app_ltrain_aprox}` and
  `\ref{eq:app_lgen_aprox}`).

## Formalization notes

- Eq. `\ref{eq:accuracy_as_function_of_loss}` writes `2 Pr(|z| ≤ √ε) = Erf(√(ε / (2 L)))`
  and calls `Dᵀ Σ D = L` the standard deviation rather than the variance of `z`; the true
  identity for `z ~ N(0, L)` is `Pr(|z| ≤ √ε) = Erf(√(ε / (2 L)))` (without the factor `2`;
  see `accuracy_factor_two_counterexample`).
-/

public section

namespace Papers.arxiv_2310_16441

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix NNReal

section GaussianAccuracy

/-- Scalar Gaussian accuracy as a function of tolerance `ε` and MSE loss `L`:
`A(ε, L) = Erf(√(ε / (2 L)))`. -/
noncomputable def scalarAccuracy (eps loss : ℝ) : ℝ :=
  TauCeti.Real.erf (Real.sqrt (eps / (2 * loss)))

/-- Definitional unfolding of `scalarAccuracy`. -/
theorem scalarAccuracy_def (eps loss : ℝ) :
    scalarAccuracy eps loss = TauCeti.Real.erf (Real.sqrt (eps / (2 * loss))) := by
  unfold scalarAccuracy
  rfl

/-- If `Z ~ N(0, loss)` with `0 < loss` and `0 ≤ eps`, then the probability of `|Z| ≤ √eps`
equals `scalarAccuracy eps loss = Erf(√(eps / (2 * loss)))`. -/
theorem gaussian_accuracy_eq_scalarAccuracy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {eps loss : ℝ} (heps : 0 ≤ eps) (hloss : 0 < loss)
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 ⟨loss, hloss.le⟩) P) :
    P.real {ω | |Z ω| ≤ Real.sqrt eps} = scalarAccuracy eps loss := by
  let v : ℝ≥0 := ⟨loss, hloss.le⟩
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    exact hloss.ne' this
  let r := Real.sqrt eps
  have hr : 0 ≤ r := Real.sqrt_nonneg eps
  have hset : {ω | |Z ω| ≤ r} = Z ⁻¹' Icc (-r) r := by
    ext ω
    simp [abs_le]
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Icc,
    hZ.map_eq, ← measureReal_def,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv (neg_le_self hr)
      Ioo_subset_Icc_self Subset.rfl,
    TauCeti.Probability.cdf_gaussianReal_zero_one, TauCeti.Probability.cdf_gaussianReal_zero_one]
  simp only [sub_zero]
  change (1 + TauCeti.Real.erf (r / Real.sqrt loss / Real.sqrt 2)) / 2 -
      (1 + TauCeti.Real.erf (-r / Real.sqrt loss / Real.sqrt 2)) / 2 = scalarAccuracy eps loss
  have hneg : -r / Real.sqrt loss / Real.sqrt 2 = -(r / Real.sqrt loss / Real.sqrt 2) := by ring
  rw [hneg, TauCeti.Real.erf_neg, scalarAccuracy_def]
  have harg : r / Real.sqrt loss / Real.sqrt 2 = Real.sqrt (eps / (2 * loss)) := by
    dsimp [r]
    rw [← Real.sqrt_div heps, ← Real.sqrt_div (div_nonneg heps hloss.le), div_div, mul_comm]
  rw [harg]
  ring

/-- For an i.i.d. standard normal input vector `X : Ω → Fin dIn → ℝ`, the linear projection
`D ⬝ᵥ X` has centered Gaussian law `N(0, ∑ j, (D j)²)`. -/
theorem dotProduct_gaussian_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {dIn : ℕ} {X : Ω → Fin dIn → ℝ}
    (hLaw : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ X ω j)
      (ProbabilityTheory.gaussianReal 0 1) P)
    (hIndep : ProbabilityTheory.iIndepFun (fun j ω ↦ X ω j) P)
    (D : Fin dIn → ℝ) :
    ProbabilityTheory.HasLaw (fun ω ↦ D ⬝ᵥ X ω)
      (ProbabilityTheory.gaussianReal 0
        ⟨∑ j : Fin dIn, D j ^ 2, Finset.sum_nonneg fun j _ ↦ sq_nonneg (D j)⟩) P := by
  let vTerm : Fin dIn → ℝ≥0 := fun j ↦ ⟨D j ^ 2, sq_nonneg (D j)⟩
  let vSum : Finset (Fin dIn) → ℝ≥0 :=
    fun s ↦ ⟨∑ j ∈ s, D j ^ 2, Finset.sum_nonneg fun j _ ↦ sq_nonneg (D j)⟩
  have hTerm : ∀ j : Fin dIn,
      ProbabilityTheory.HasLaw (fun ω ↦ D j * X ω j)
        (ProbabilityTheory.gaussianReal 0 (vTerm j)) P := by
    intro j
    convert ProbabilityTheory.gaussianReal_const_mul (hLaw j) (D j) using 2
    · ring
    · ext
      simp only [vTerm, mul_one]
      rfl
  have hIndep_mul : ProbabilityTheory.iIndepFun (fun j ω ↦ D j * X ω j) P :=
    hIndep.comp (fun j x ↦ D j * x) (fun j ↦ measurable_const_mul (D j))
  have hAEMeas : ∀ j : Fin dIn, AEMeasurable (fun ω ↦ D j * X ω j) P :=
    fun j ↦ (hTerm j).aemeasurable
  have hSum : ∀ s : Finset (Fin dIn),
      ProbabilityTheory.HasLaw (fun ω ↦ ∑ j ∈ s, D j * X ω j)
        (ProbabilityTheory.gaussianReal 0 (vSum s)) P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hv0 : vSum ∅ = 0 := by
        ext
        simp only [vSum, Finset.sum_empty, NNReal.coe_zero]
        rfl
      have hsum0 : (fun ω : Ω ↦ ∑ j ∈ (∅ : Finset (Fin dIn)), D j * X ω j) =
          fun _ ↦ (0 : ℝ) := by
        ext ω
        simp
      rw [hsum0, hv0, ProbabilityTheory.gaussianReal_zero_var]
      exact { aemeasurable := aemeasurable_const
              map_eq := by simp }
    | @insert a s ha ih =>
      have hind : ProbabilityTheory.IndepFun (fun ω ↦ ∑ j ∈ s, D j * X ω j)
          (fun ω ↦ D a * X ω a) P := by
        convert hIndep_mul.indepFun_finsetSum_of_notMem₀ hAEMeas ha
        exact (Finset.sum_apply _ s (fun j ω ↦ D j * X ω j)).symm
      have hadd := hind.hasLaw_fun_add ih (hTerm a)
      rw [ProbabilityTheory.gaussianReal_conv_gaussianReal, add_zero] at hadd
      have hfn : (fun ω ↦ (∑ j ∈ s, D j * X ω j) + D a * X ω a) =
          (fun ω ↦ ∑ j ∈ insert a s, D j * X ω j) := by
        ext ω
        rw [Finset.sum_insert ha, add_comm]
      have hv : vSum s + vTerm a = vSum (insert a s) := by
        ext
        simp only [vSum, vTerm, Finset.sum_insert ha]
        exact add_comm _ _
      rw [hfn, hv] at hadd
      exact hadd
  exact hSum Finset.univ

/-- For an i.i.d. standard normal input vector `X : Ω → Fin dIn → ℝ`, the probability that
`(D ⬝ᵥ X)² ≤ ε` equals `scalarAccuracy ε (∑ j, (D j)²)` whenever `0 ≤ ε` and `0 < ∑ j, (D j)²`. -/
theorem dotProduct_gaussian_accuracy_eq_scalarAccuracy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {dIn : ℕ} {X : Ω → Fin dIn → ℝ}
    {eps : ℝ}
    (hLaw : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ X ω j)
      (ProbabilityTheory.gaussianReal 0 1) P)
    (hIndep : ProbabilityTheory.iIndepFun (fun j ω ↦ X ω j) P)
    (D : Fin dIn → ℝ) (heps : 0 ≤ eps) (hD : 0 < ∑ j : Fin dIn, D j ^ 2) :
    P.real {ω | (D ⬝ᵥ X ω) ^ 2 ≤ eps} = scalarAccuracy eps (∑ j : Fin dIn, D j ^ 2) := by
  have hset : {ω | (D ⬝ᵥ X ω) ^ 2 ≤ eps} = {ω | |D ⬝ᵥ X ω| ≤ Real.sqrt eps} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h
    · intro h
      have hsq : |D ⬝ᵥ X ω| ^ 2 ≤ Real.sqrt eps ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs, Real.sq_sqrt heps] at hsq
  rw [hset]
  exact gaussian_accuracy_eq_scalarAccuracy heps hD (dotProduct_gaussian_hasLaw hLaw hIndep D)

/-- Counterexample to the prefactor `2` in Eq. `\ref{eq:accuracy_as_function_of_loss}`
(`2 Pr(|z| ≤ √ε) = Erf(√(ε / (2 L)))`): for `Z ~ N(0, 1/2)` and `ε = 1`,
`Pr(|Z| ≤ 1) = Erf(1) > 1/2`, so `2 Pr(|Z| ≤ 1) > 1 > Erf(1)`. -/
theorem accuracy_factor_two_counterexample :
    let P := ProbabilityTheory.gaussianReal 0 ⟨1 / 2, by norm_num⟩;
    2 * P.real {x : ℝ | |x| ≤ Real.sqrt 1} ≠ scalarAccuracy 1 (1 / 2) := by
  dsimp only
  set P := ProbabilityTheory.gaussianReal 0 ⟨1 / 2, by norm_num⟩
  have hprob : P.real {x : ℝ | |x| ≤ Real.sqrt 1} = scalarAccuracy 1 (1 / 2) :=
    gaussian_accuracy_eq_scalarAccuracy zero_le_one (by norm_num) ProbabilityTheory.HasLaw.id
  have hval : scalarAccuracy 1 (1 / 2) = TauCeti.Real.erf 1 := by
    rw [scalarAccuracy_def]
    norm_num
  have herf_half : (1 / 2 : ℝ) < TauCeti.Real.erf 1 := by
    rw [TauCeti.Real.erf_def]
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ^ 2 ≤ Real.exp (-t ^ 2) := fun t _ ↦ by
      linarith [Real.add_one_le_exp (-t ^ 2)]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ 1 - t ^ 2) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hmono : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun t ht ↦ hle t ht
    have hpoly : ∫ t in (0 : ℝ)..1, (1 - t ^ 2 : ℝ) = 2 / 3 := by
      rw [intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const, integral_pow]
      norm_num
    rw [hpoly] at hmono
    have hsqrt_pi : Real.sqrt Real.pi < 2 := by
      have h2 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
      rw [h2]
      exact Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt Real.pi)
    have hlow : (1 / 2 : ℝ) < (2 * 2) / (Real.sqrt Real.pi * 3) := by
      have hpos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      rw [lt_div_iff₀ (by positivity)]
      calc (1 / 2 : ℝ) * (Real.sqrt Real.pi * 3)
          < (1 / 2 : ℝ) * (2 * 3) := by nlinarith
        _ < 2 * 2 := by norm_num
    have heq : 2 / Real.sqrt Real.pi * (2 / 3) = (2 * 2) / (Real.sqrt Real.pi * 3) := by ring
    nlinarith [hmul, hlow]
  rw [hprob, hval]
  linarith

/-- At the threshold loss `L = ε / 4` (`0 < ε`), the scalar accuracy equals `Erf(√2) ≈ 95.45%`. -/
theorem scalarAccuracy_quarter_eps {eps : ℝ} (heps : 0 < eps) :
    scalarAccuracy eps (eps / 4) = TauCeti.Real.erf (Real.sqrt 2) := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [scalarAccuracy_def]
  congr 2
  rw [h4]
  field_simp [heps.ne']

/-- Rescaling the student weights `S₀ ↦ α S₀` for independent zero-mean variables `S₀, T` with
equal second moment scales the expected squared error by `(1 + α²) / 2`. -/
theorem expected_sq_rescale_sub {Ω : Type*} [MeasureSpace Ω] {S₀ T : Ω → ℝ}
    (hIndep : ProbabilityTheory.IndepFun S₀ T volume)
    (hS : MemLp S₀ 2 volume) (hT : MemLp T 2 volume)
    (hmeanS : ∫ ω, S₀ ω = 0) (hmeanT : ∫ ω, T ω = 0)
    (heq : ∫ ω, S₀ ω ^ 2 = ∫ ω, T ω ^ 2) (alpha : ℝ) :
    ∫ ω, (alpha * S₀ ω - T ω) ^ 2 = ((1 + alpha ^ 2) / 2) * ∫ ω, (S₀ ω - T ω) ^ 2 := by
  have hintSS : Integrable (fun ω ↦ S₀ ω ^ 2) volume := hS.integrable_sq
  have hintTT : Integrable (fun ω ↦ T ω ^ 2) volume := hT.integrable_sq
  have hintST : Integrable (fun ω ↦ S₀ ω * T ω) volume := hS.integrable_mul hT
  have hcross : ∫ ω, S₀ ω * T ω = 0 := by
    change ∫ ω, (S₀ * T) ω = 0
    rw [hIndep.integral_mul_eq_mul_integral hS.aestronglyMeasurable hT.aestronglyMeasurable,
      hmeanS, hmeanT, zero_mul]
  have h1 : (fun ω ↦ (alpha * S₀ ω - T ω) ^ 2) =
      fun ω ↦ alpha ^ 2 * S₀ ω ^ 2 - 2 * alpha * (S₀ ω * T ω) + T ω ^ 2 := by
    ext ω; ring
  have h2 : (fun ω ↦ (S₀ ω - T ω) ^ 2) =
      fun ω ↦ S₀ ω ^ 2 - 2 * (S₀ ω * T ω) + T ω ^ 2 := by
    ext ω; ring
  have hlhs : ∫ ω, (alpha ^ 2 * S₀ ω ^ 2 - 2 * alpha * (S₀ ω * T ω) + T ω ^ 2) =
      alpha ^ 2 * (∫ ω, S₀ ω ^ 2) - 2 * alpha * (∫ ω, S₀ ω * T ω) + ∫ ω, T ω ^ 2 := by
    rw [MeasureTheory.integral_add
        (f := fun ω ↦ alpha ^ 2 * S₀ ω ^ 2 - 2 * alpha * (S₀ ω * T ω))
        (g := fun ω ↦ T ω ^ 2) ((hintSS.const_mul _).sub (hintST.const_mul _)) hintTT,
      MeasureTheory.integral_sub (f := fun ω ↦ alpha ^ 2 * S₀ ω ^ 2)
        (g := fun ω ↦ 2 * alpha * (S₀ ω * T ω)) (hintSS.const_mul _) (hintST.const_mul _),
      integral_const_mul, integral_const_mul]
  have hrhs : ∫ ω, (S₀ ω ^ 2 - 2 * (S₀ ω * T ω) + T ω ^ 2) =
      (∫ ω, S₀ ω ^ 2) - 2 * (∫ ω, S₀ ω * T ω) + ∫ ω, T ω ^ 2 := by
    rw [MeasureTheory.integral_add
        (f := fun ω ↦ S₀ ω ^ 2 - 2 * (S₀ ω * T ω))
        (g := fun ω ↦ T ω ^ 2) (hintSS.sub (hintST.const_mul _)) hintTT,
      MeasureTheory.integral_sub (f := fun ω ↦ S₀ ω ^ 2)
        (g := fun ω ↦ 2 * (S₀ ω * T ω)) hintSS (hintST.const_mul _),
      integral_const_mul]
  rw [h1, h2, hlhs, hrhs, hcross, heq]
  ring

/-- Trajectory-level initialization rescaling (`Main_Arxiv.tex:439`): for independent zero-mean
random weight vectors `S₀, T : Ω → Fin dIn → ℝ` with isotropic covariance `v • I`, rescaling the
student initialization `S₀ ↦ α • S₀` scales the expected quadratic form
`E[(α S₀ - T)ᵀ M (α S₀ - T)]` by `(1 + α²) / 2` for every matrix `M`. -/
theorem expected_quadForm_rescale_sub {Ω : Type*} [MeasureSpace Ω] {dIn : ℕ}
    {S₀ T : Ω → Fin dIn → ℝ} {v : ℝ}
    (hIndep : ∀ i j, ProbabilityTheory.IndepFun (fun ω ↦ S₀ ω i) (fun ω ↦ T ω j) volume)
    (hS_mem : ∀ i, MemLp (fun ω ↦ S₀ ω i) 2 volume)
    (hT_mem : ∀ i, MemLp (fun ω ↦ T ω i) 2 volume)
    (hS_mean : ∀ i, ∫ ω, S₀ ω i = 0)
    (hT_mean : ∀ i, ∫ ω, T ω i = 0)
    (hS_cov : ∀ i j, ∫ ω, S₀ ω i * S₀ ω j = if i = j then v else 0)
    (hT_cov : ∀ i j, ∫ ω, T ω i * T ω j = if i = j then v else 0)
    (M : Matrix (Fin dIn) (Fin dIn) ℝ) (alpha : ℝ) :
    ∫ ω, (alpha • S₀ ω - T ω) ⬝ᵥ M.mulVec (alpha • S₀ ω - T ω) =
      ((1 + alpha ^ 2) / 2) * ∫ ω, (S₀ ω - T ω) ⬝ᵥ M.mulVec (S₀ ω - T ω) := by
  have hintSS : ∀ i j : Fin dIn, Integrable (fun ω ↦ S₀ ω i * S₀ ω j) volume :=
    fun i j ↦ (hS_mem i).integrable_mul (hS_mem j)
  have hintTT : ∀ i j : Fin dIn, Integrable (fun ω ↦ T ω i * T ω j) volume :=
    fun i j ↦ (hT_mem i).integrable_mul (hT_mem j)
  have hintST : ∀ i j : Fin dIn, Integrable (fun ω ↦ S₀ ω i * T ω j) volume :=
    fun i j ↦ (hS_mem i).integrable_mul (hT_mem j)
  have hcross : ∀ i j : Fin dIn, ∫ ω, S₀ ω i * T ω j = 0 := by
    intro i j
    change ∫ ω, ((fun ω' ↦ S₀ ω' i) * (fun ω' ↦ T ω' j)) ω = 0
    rw [(hIndep i j).integral_mul_eq_mul_integral
        (hS_mem i).aestronglyMeasurable (hT_mem j).aestronglyMeasurable,
      hS_mean i, hT_mean j, zero_mul]
  have hentry : ∀ (c : ℝ) (i j : Fin dIn),
      (∫ ω, c ^ 2 * (S₀ ω i * S₀ ω j) -
        c * (S₀ ω i * T ω j) - c * (S₀ ω j * T ω i) + T ω i * T ω j) =
      if i = j then (1 + c ^ 2) * v else 0 := by
    intro c i j
    have h1 : Integrable (fun ω ↦ c ^ 2 * (S₀ ω i * S₀ ω j)) volume :=
      (hintSS i j).const_mul _
    have h2 : Integrable (fun ω ↦ c * (S₀ ω i * T ω j)) volume :=
      (hintST i j).const_mul _
    have h3 : Integrable (fun ω ↦ c * (S₀ ω j * T ω i)) volume :=
      (hintST j i).const_mul _
    have h4 : Integrable (fun ω ↦ T ω i * T ω j) volume := hintTT i j
    have h12 : Integrable (fun ω ↦ c ^ 2 * (S₀ ω i * S₀ ω j) -
        c * (S₀ ω i * T ω j)) volume := h1.sub h2
    have h123 : Integrable (fun ω ↦ c ^ 2 * (S₀ ω i * S₀ ω j) -
        c * (S₀ ω i * T ω j) - c * (S₀ ω j * T ω i)) volume := h12.sub h3
    rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hS_cov i j, hT_cov i j, hcross i j, hcross j i]
    split_ifs with hij <;> ring
  have hquad : ∀ c : ℝ,
      ∫ ω, (c • S₀ ω - T ω) ⬝ᵥ M.mulVec (c • S₀ ω - T ω) =
        (1 + c ^ 2) * ∑ i : Fin dIn, M i i * v := by
    intro c
    have hexp_integrand :
        (fun ω ↦ (c • S₀ ω - T ω) ⬝ᵥ M.mulVec (c • S₀ ω - T ω)) =
        fun ω ↦ ∑ i : Fin dIn, ∑ j : Fin dIn,
          M i j * (c ^ 2 * (S₀ ω i * S₀ ω j) -
            c * (S₀ ω i * T ω j) - c * (S₀ ω j * T ω i) + T ω i * T ω j) := by
      ext ω
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hrow : ∀ i : Fin dIn,
          (c * S₀ ω i - T ω i) * ∑ j : Fin dIn, M i j * (c * S₀ ω j - T ω j) =
          ∑ j : Fin dIn, M i j * (c ^ 2 * (S₀ ω i * S₀ ω j) -
            c * (S₀ ω i * T ω j) - c * (S₀ ω j * T ω i) + T ω i * T ω j) := by
        intro i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hrow]
    have hint_term : ∀ i j : Fin dIn,
        Integrable (fun ω ↦ M i j * (c ^ 2 * (S₀ ω i * S₀ ω j) -
          c * (S₀ ω i * T ω j) - c * (S₀ ω j * T ω i) + T ω i * T ω j)) volume := by
      intro i j
      exact ((((hintSS i j).const_mul _).sub ((hintST i j).const_mul _)).sub
        ((hintST j i).const_mul _)).add (hintTT i j) |>.const_mul _
    rw [hexp_integrand, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_term i j]
    have hrow_int : ∀ i : Fin dIn,
        (∫ ω, ∑ j : Fin dIn, M i j * (c ^ 2 * (S₀ ω i * S₀ ω j) -
          c * (S₀ ω i * T ω j) - c * (S₀ ω j * T ω i) + T ω i * T ω j)) =
        (1 + c ^ 2) * (M i i * v) := by
      intro i
      rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_term i j]
      have hterm_int : ∀ j : Fin dIn,
          (∫ ω, M i j * (c ^ 2 * (S₀ ω i * S₀ ω j) -
            c * (S₀ ω i * T ω j) - c * (S₀ ω j * T ω i) + T ω i * T ω j)) =
          if i = j then (1 + c ^ 2) * (M i i * v) else 0 := by
        intro j
        rw [integral_const_mul, hentry c i j]
        split_ifs with hij
        · subst hij
          ring
        · ring
      simp_rw [hterm_int, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hrow_int, ← Finset.mul_sum]
  have h1_eq : (fun ω ↦ (S₀ ω - T ω) ⬝ᵥ M.mulVec (S₀ ω - T ω)) =
      fun ω ↦ ((1 : ℝ) • S₀ ω - T ω) ⬝ᵥ M.mulVec ((1 : ℝ) • S₀ ω - T ω) := by
    ext ω
    simp [one_smul]
  rw [hquad alpha, h1_eq, hquad 1]
  ring

/-- Rescaling the student initialization `S₀ ↦ α • S₀` scales the expected gradient-flow
training loss `E[gfTrainLossVec Cov η₀ (α S₀ - T) t]` at every time `t` by `(1 + α²) / 2`
for symmetric `Cov`. -/
theorem expected_gfTrainLossVec_rescale_init {Ω : Type*} [MeasureSpace Ω] {dIn : ℕ}
    {S₀ T : Ω → Fin dIn → ℝ} {v : ℝ}
    (hIndep : ∀ i j, ProbabilityTheory.IndepFun (fun ω ↦ S₀ ω i) (fun ω ↦ T ω j) volume)
    (hS_mem : ∀ i, MemLp (fun ω ↦ S₀ ω i) 2 volume)
    (hT_mem : ∀ i, MemLp (fun ω ↦ T ω i) 2 volume)
    (hS_mean : ∀ i, ∫ ω, S₀ ω i = 0)
    (hT_mean : ∀ i, ∫ ω, T ω i = 0)
    (hS_cov : ∀ i j, ∫ ω, S₀ ω i * S₀ ω j = if i = j then v else 0)
    (hT_cov : ∀ i j, ∫ ω, T ω i * T ω j = if i = j then v else 0)
    {Cov : Matrix (Fin dIn) (Fin dIn) ℝ} (hCov : Covᵀ = Cov)
    (η₀ t alpha : ℝ) :
    ∫ ω, gfTrainLossVec Cov η₀ (alpha • S₀ ω - T ω) t =
      ((1 + alpha ^ 2) / 2) * ∫ ω, gfTrainLossVec Cov η₀ (S₀ ω - T ω) t := by
  simp_rw [gfTrainLossVec_eq_quadForm hCov]
  exact expected_quadForm_rescale_sub hIndep hS_mem hT_mem hS_mean hT_mean hS_cov hT_cov
    (NormedSpace.exp ((-4 * η₀ * t) • Cov) * Cov) alpha

/-- Rescaling the student initialization `S₀ ↦ α • S₀` scales the expected gradient-flow
generalization loss `E[gfGenLossVec Cov η₀ (α S₀ - T) t]` at every time `t` by `(1 + α²) / 2`
for symmetric `Cov`. -/
theorem expected_gfGenLossVec_rescale_init {Ω : Type*} [MeasureSpace Ω] {dIn : ℕ}
    {S₀ T : Ω → Fin dIn → ℝ} {v : ℝ}
    (hIndep : ∀ i j, ProbabilityTheory.IndepFun (fun ω ↦ S₀ ω i) (fun ω ↦ T ω j) volume)
    (hS_mem : ∀ i, MemLp (fun ω ↦ S₀ ω i) 2 volume)
    (hT_mem : ∀ i, MemLp (fun ω ↦ T ω i) 2 volume)
    (hS_mean : ∀ i, ∫ ω, S₀ ω i = 0)
    (hT_mean : ∀ i, ∫ ω, T ω i = 0)
    (hS_cov : ∀ i j, ∫ ω, S₀ ω i * S₀ ω j = if i = j then v else 0)
    (hT_cov : ∀ i j, ∫ ω, T ω i * T ω j = if i = j then v else 0)
    {Cov : Matrix (Fin dIn) (Fin dIn) ℝ} (hCov : Covᵀ = Cov)
    (η₀ t alpha : ℝ) :
    ∫ ω, gfGenLossVec Cov η₀ (alpha • S₀ ω - T ω) t =
      ((1 + alpha ^ 2) / 2) * ∫ ω, gfGenLossVec Cov η₀ (S₀ ω - T ω) t := by
  simp_rw [gfGenLossVec_eq_quadForm hCov]
  exact expected_quadForm_rescale_sub hIndep hS_mem hT_mem hS_mean hT_mean hS_cov hT_cov
    (NormedSpace.exp ((-4 * η₀ * t) • Cov)) alpha

/-- Rescaling the student initialization `S ↦ α S` scales the loss by `(1 + α²) / 2`, which is
equivalent to rescaling the accuracy threshold `ε ↦ 2 ε / (1 + α²)`. -/
theorem scalarAccuracy_init_rescale (alpha eps loss : ℝ) :
    scalarAccuracy eps (((1 + alpha ^ 2) / 2) * loss) =
      scalarAccuracy (2 * eps / (1 + alpha ^ 2)) loss := by
  have hpos : (1 + alpha ^ 2 : ℝ) ≠ 0 := by positivity
  rw [scalarAccuracy_def, scalarAccuracy_def]
  congr 2
  field_simp [hpos]

/-- Adding independent zero-mean label noise `δ` with `E[δ²] = σ_δ²` increases the expected
squared prediction error additively by `σ_δ²`, bounding the noisy loss below by `σ_δ²`. -/
theorem labelNoise_expected_sq {Ω : Type*} [MeasureSpace Ω] {Z delta : Ω → ℝ}
    (hIndep : ProbabilityTheory.IndepFun Z delta volume)
    (hZ : MemLp Z 2 volume) (hdelta : MemLp delta 2 volume)
    (hmean : ∫ ω, delta ω = 0) :
    ∫ ω, (Z ω - delta ω) ^ 2 = (∫ ω, Z ω ^ 2) + ∫ ω, delta ω ^ 2 ∧
      ∫ ω, delta ω ^ 2 ≤ ∫ ω, (Z ω - delta ω) ^ 2 := by
  have hintZZ : Integrable (fun ω ↦ Z ω ^ 2) volume := hZ.integrable_sq
  have hintdd : Integrable (fun ω ↦ delta ω ^ 2) volume := hdelta.integrable_sq
  have hintZd : Integrable (fun ω ↦ Z ω * delta ω) volume := hZ.integrable_mul hdelta
  have hcross : ∫ ω, Z ω * delta ω = 0 := by
    change ∫ ω, (Z * delta) ω = 0
    rw [hIndep.integral_mul_eq_mul_integral hZ.aestronglyMeasurable hdelta.aestronglyMeasurable,
      hmean, mul_zero]
  have hexp : (fun ω ↦ (Z ω - delta ω) ^ 2) =
      fun ω ↦ Z ω ^ 2 - 2 * (Z ω * delta ω) + delta ω ^ 2 := by
    ext ω; ring
  have hsum : ∫ ω, (Z ω - delta ω) ^ 2 = (∫ ω, Z ω ^ 2) + ∫ ω, delta ω ^ 2 := by
    rw [hexp, MeasureTheory.integral_add
        (f := fun ω ↦ Z ω ^ 2 - 2 * (Z ω * delta ω))
        (g := fun ω ↦ delta ω ^ 2) (hintZZ.sub (hintZd.const_mul 2)) hintdd,
      MeasureTheory.integral_sub (f := fun ω ↦ Z ω ^ 2)
        (g := fun ω ↦ 2 * (Z ω * delta ω)) hintZZ (hintZd.const_mul 2),
      integral_const_mul, hcross]
    ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  exact le_add_of_nonneg_left (integral_nonneg fun ω ↦ sq_nonneg (Z ω))

/-- Independent centered Gaussian label noise `δ ~ N(0, σ_δ²)` adds variance `σ_δ²` to a centered
Gaussian prediction error `Z ~ N(0, L_clean)`. -/
theorem labelNoise_gaussian_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z delta : Ω → ℝ} {L_clean sigmaSq : ℝ} (hclean : 0 ≤ L_clean) (hsigma : 0 ≤ sigmaSq)
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 ⟨L_clean, hclean⟩) P)
    (hdelta : ProbabilityTheory.HasLaw delta
      (ProbabilityTheory.gaussianReal 0 ⟨sigmaSq, hsigma⟩) P)
    (hIndep : ProbabilityTheory.IndepFun Z delta P) :
    ProbabilityTheory.HasLaw (fun ω ↦ Z ω - delta ω)
      (ProbabilityTheory.gaussianReal 0 ⟨L_clean + sigmaSq, add_nonneg hclean hsigma⟩) P := by
  let vClean : ℝ≥0 := ⟨L_clean, hclean⟩
  let vSigma : ℝ≥0 := ⟨sigmaSq, hsigma⟩
  have hZ' : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 vClean) P := hZ
  have hneg : ProbabilityTheory.HasLaw (-delta)
      (ProbabilityTheory.gaussianReal 0 vSigma) P := by
    simpa only [neg_zero] using ProbabilityTheory.gaussianReal_neg hdelta
  have hind : ProbabilityTheory.IndepFun Z (-delta) P :=
    hIndep.comp measurable_id measurable_neg
  have hadd := hind.hasLaw_fun_add hZ' hneg
  rw [ProbabilityTheory.gaussianReal_conv_gaussianReal, add_zero] at hadd
  have hv : vClean + vSigma = ⟨L_clean + sigmaSq, add_nonneg hclean hsigma⟩ := by ext; rfl
  rw [hv] at hadd
  simpa [sub_eq_add_neg] using hadd

/-- Under independent Gaussian label noise `δ ~ N(0, σ_δ²)` added to `Z ~ N(0, L_clean)`,
for any `0 < ε < 4 σ_δ²`, the noisy accuracy never reaches `Erf(√2) = scalarAccuracy ε (ε/4)`. -/
theorem labelNoise_accuracy_lt_quarter_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z delta : Ω → ℝ} {L_clean sigmaSq eps : ℝ}
    (hclean : 0 ≤ L_clean) (hsigma : 0 < sigmaSq) (heps0 : 0 < eps) (heps : eps < 4 * sigmaSq)
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 ⟨L_clean, hclean⟩) P)
    (hdelta : ProbabilityTheory.HasLaw delta
      (ProbabilityTheory.gaussianReal 0 ⟨sigmaSq, hsigma.le⟩) P)
    (hIndep : ProbabilityTheory.IndepFun Z delta P) :
    P.real {ω | |Z ω - delta ω| ≤ Real.sqrt eps} = scalarAccuracy eps (L_clean + sigmaSq) ∧
      scalarAccuracy eps (L_clean + sigmaSq) < scalarAccuracy eps (eps / 4) := by
  have hlaw := labelNoise_gaussian_hasLaw hclean hsigma.le hZ hdelta hIndep
  have hpos : 0 < L_clean + sigmaSq := by linarith
  refine ⟨gaussian_accuracy_eq_scalarAccuracy heps0.le hpos hlaw, ?_⟩
  rw [scalarAccuracy_def, scalarAccuracy_def]
  refine TauCeti.Real.strictMono_erf (Real.sqrt_lt_sqrt (by positivity) ?_)
  exact div_lt_div_of_pos_left heps0 (by positivity) (by linarith)

/-- Late-time label noise saturation (`Main_Arxiv.tex:441`): when the clean generalization loss
vanishes `L_clean(t) → 0` as `t → ∞`, the noisy accuracy converges to the finite floor
`scalarAccuracy ε σ_δ² < scalarAccuracy ε (ε / 4)` for `0 < ε < 4 σ_δ²`. -/
theorem tendsto_labelNoise_accuracy_atTop {L_clean : ℝ → ℝ} {sigmaSq eps : ℝ}
    (hL_lim : Tendsto L_clean atTop (𝓝 0)) (hsigma : 0 < sigmaSq) (heps0 : 0 < eps)
    (heps : eps < 4 * sigmaSq) :
    Tendsto (fun t ↦ scalarAccuracy eps (L_clean t + sigmaSq)) atTop
        (𝓝 (scalarAccuracy eps sigmaSq)) ∧
      scalarAccuracy eps sigmaSq < scalarAccuracy eps (eps / 4) := by
  refine ⟨?_, ?_⟩
  · have hsum : Tendsto (fun t ↦ L_clean t + sigmaSq) atTop (𝓝 sigmaSq) := by
      simpa only [zero_add] using hL_lim.add tendsto_const_nhds
    have hdiv : Tendsto (fun t ↦ eps / (2 * (L_clean t + sigmaSq))) atTop
        (𝓝 (eps / (2 * sigmaSq))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hsum) (by positivity)
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (eps / (2 * (L_clean t + sigmaSq)))) atTop
        (𝓝 (Real.sqrt (eps / (2 * sigmaSq)))) :=
      (Real.continuous_sqrt.continuousAt).tendsto.comp hdiv
    have herf : Tendsto (fun t ↦ TauCeti.Real.erf (Real.sqrt (eps / (2 * (L_clean t + sigmaSq)))))
        atTop (𝓝 (TauCeti.Real.erf (Real.sqrt (eps / (2 * sigmaSq))))) :=
      (TauCeti.Real.continuous_erf.continuousAt).tendsto.comp hsqrt
    simpa only [scalarAccuracy_def] using herf
  · rw [scalarAccuracy_def, scalarAccuracy_def]
    refine TauCeti.Real.strictMono_erf (Real.sqrt_lt_sqrt (by positivity) ?_)
    exact div_lt_div_of_pos_left heps0 (by positivity) (by linarith)

end GaussianAccuracy

section LateTimeAsymptotics

/-- Leading-order late-time asymptotic approximation to `mpTrainLoss η₀ lam t` for `0 < lam < 1`:
`L_tr^approx(η₀, λ, t) = exp(-4 η₀ (1 - √λ)² t) / (16 √π λ^{3/4} (η₀ t)^{3/2})`. -/
noncomputable def approxTrainLoss (η₀ lam t : ℝ) : ℝ :=
  Real.exp (-4 * η₀ * (1 - Real.sqrt lam) ^ 2 * t) /
    (16 * Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4) * (η₀ * t) ^ ((3 : ℝ) / 2))

/-- Definitional unfolding of `approxTrainLoss`. -/
theorem approxTrainLoss_def (η₀ lam t : ℝ) :
    approxTrainLoss η₀ lam t =
      Real.exp (-4 * η₀ * (1 - Real.sqrt lam) ^ 2 * t) /
        (16 * Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4) * (η₀ * t) ^ ((3 : ℝ) / 2)) := by
  unfold approxTrainLoss
  rfl

/-- Incomplete-Gamma late-time asymptotic primitive for `mpGenLoss η₀ lam t` (`0 < lam < 1`):
`√(η₀ t) exp(-4 η₀ (1 - √λ)² t) / (2 √π η₀ t λ^{3/4}) -`
`(1 - √λ) Γ(1/2, 4 η₀ t (1 - √λ)²) / (√π λ^{3/4})`. -/
noncomputable def approxGenLossGamma (η₀ lam t : ℝ) : ℝ :=
  Real.sqrt (η₀ * t) * Real.exp (-4 * η₀ * (1 - Real.sqrt lam) ^ 2 * t) /
      (2 * Real.sqrt Real.pi * η₀ * t * lam ^ ((3 : ℝ) / 4)) -
    (1 - Real.sqrt lam) *
      Real.upperIncompleteGamma (1 / 2) (4 * η₀ * t * (1 - Real.sqrt lam) ^ 2) /
      (Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4))

/-- Definitional unfolding of `approxGenLossGamma`. -/
theorem approxGenLossGamma_def (η₀ lam t : ℝ) :
    approxGenLossGamma η₀ lam t =
      Real.sqrt (η₀ * t) * Real.exp (-4 * η₀ * (1 - Real.sqrt lam) ^ 2 * t) /
          (2 * Real.sqrt Real.pi * η₀ * t * lam ^ ((3 : ℝ) / 4)) -
        (1 - Real.sqrt lam) *
          Real.upperIncompleteGamma (1 / 2) (4 * η₀ * t * (1 - Real.sqrt lam) ^ 2) /
          (Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4)) := by
  unfold approxGenLossGamma
  rfl

/-- Leading-order late-time asymptotic approximation to `mpGenLoss η₀ lam t` (`0 < lam < 1`):
`L_gen^approx(η₀, λ, t) = L_tr^approx(η₀, λ, t) · (1 - √λ)^{-2}`. -/
noncomputable def approxGenLossLeading (η₀ lam t : ℝ) : ℝ :=
  approxTrainLoss η₀ lam t * (1 - Real.sqrt lam) ^ (-2 : ℝ)

/-- Definitional unfolding of `approxGenLossLeading`. -/
theorem approxGenLossLeading_def (η₀ lam t : ℝ) :
    approxGenLossLeading η₀ lam t =
      approxTrainLoss η₀ lam t * (1 - Real.sqrt lam) ^ (-2 : ℝ) := by
  unfold approxGenLossLeading
  rfl

/-- The incomplete-Gamma late-time asymptotic generalization loss `approxGenLossGamma` satisfies
the exact differential relation `d L_gen^Gamma / dt = -4 η₀ L_tr^approx` for `0 < η₀`,
`0 < lam < 1`, and `0 < t`. -/
theorem hasDerivAt_approxGenLossGamma {η₀ lam t : ℝ} (hη : 0 < η₀) (hlam : 0 < lam)
    (hlam1 : lam < 1) (ht : 0 < t) :
    HasDerivAt (approxGenLossGamma η₀ lam) (-4 * η₀ * approxTrainLoss η₀ lam t) t := by
  let s := 1 - Real.sqrt lam
  let a := s ^ 2
  have hs : 0 < s := sub_pos.mpr (by simpa using Real.sqrt_lt_sqrt hlam.le hlam1)
  have ha : 0 < a := sq_pos_of_pos hs
  have hu : 0 < η₀ * t := mul_pos hη ht
  let x := 4 * η₀ * a * t
  have hx : 0 < x := by positivity
  let c₁ := 1 / (2 * Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4))
  let c₂ := s / (Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4))
  let g : ℝ → ℝ := fun t' ↦
    c₁ * ((η₀ * t') ^ (-(1 : ℝ) / 2) * Real.exp (-4 * η₀ * a * t')) -
      c₂ * Real.upperIncompleteGamma (1 / 2) (4 * η₀ * a * t')
  have hev : approxGenLossGamma η₀ lam =ᶠ[𝓝 t] g := by
    filter_upwards [Ioi_mem_nhds ht] with t' (ht' : 0 < t')
    have hu' : 0 < η₀ * t' := mul_pos hη ht'
    have hsqrt_div : Real.sqrt (η₀ * t') / (η₀ * t') = (η₀ * t') ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one hu'.ne' (1 / 2)]
      norm_num
    dsimp only [approxGenLossGamma, g, c₁, c₂, s, a]
    have h4 : 4 * η₀ * t' * (1 - Real.sqrt lam) ^ 2 = 4 * η₀ * (1 - Real.sqrt lam) ^ 2 * t' := by
      ring
    rw [h4, ← hsqrt_div]
    ring
  have hd_lin1 : HasDerivAt (fun t' ↦ η₀ * t') η₀ t := by
    simpa using (hasDerivAt_id t).const_mul η₀
  have hd_rpow : HasDerivAt (fun t' ↦ (η₀ * t') ^ (-(1 : ℝ) / 2))
      ((-(1 : ℝ) / 2) * (η₀ * t) ^ (-(1 : ℝ) / 2 - 1) * η₀) t :=
    (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).comp t hd_lin1
  have hd_lin2 : HasDerivAt (fun t' ↦ -4 * η₀ * a * t') (-4 * η₀ * a) t := by
    simpa using (hasDerivAt_id t).const_mul (-4 * η₀ * a)
  have hd_exp : HasDerivAt (fun t' ↦ Real.exp (-4 * η₀ * a * t'))
      (Real.exp (-4 * η₀ * a * t) * (-4 * η₀ * a)) t :=
    hd_lin2.exp
  have hd_lin3 : HasDerivAt (fun t' ↦ 4 * η₀ * a * t') (4 * η₀ * a) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * η₀ * a)
  have hd_gam : HasDerivAt (fun t' ↦ Real.upperIncompleteGamma (1 / 2) (4 * η₀ * a * t'))
      (-(x ^ ((1 : ℝ) / 2 - 1) * Real.exp (-x)) * (4 * η₀ * a)) t :=
    (Real.hasDerivAt_upperIncompleteGamma (1 / 2) hx).comp t hd_lin3
  have hd_g : HasDerivAt g
      (c₁ * (((-(1 : ℝ) / 2) * (η₀ * t) ^ (-(1 : ℝ) / 2 - 1) * η₀) * Real.exp (-4 * η₀ * a * t) +
        (η₀ * t) ^ (-(1 : ℝ) / 2) * (Real.exp (-4 * η₀ * a * t) * (-4 * η₀ * a))) -
        c₂ * (-(x ^ ((1 : ℝ) / 2 - 1) * Real.exp (-x)) * (4 * η₀ * a))) t :=
    ((hd_rpow.mul hd_exp).const_mul c₁).sub (hd_gam.const_mul c₂)
  refine (hd_g.congr_of_eventuallyEq hev).congr_deriv ?_
  have hexp1 : -(1 : ℝ) / 2 - 1 = -((3 : ℝ) / 2) := by norm_num
  have hexp2 : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by norm_num
  have hx_eq : x = (2 * s) ^ (2 : ℝ) * (η₀ * t) := by
    dsimp only [x, a]
    norm_cast
    ring
  have hx_rpow : x ^ (-(1 : ℝ) / 2) = (2 * s)⁻¹ * (η₀ * t) ^ (-(1 : ℝ) / 2) := by
    rw [hx_eq, Real.mul_rpow (by positivity) hu.le, ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  rw [hexp1, hexp2, hx_rpow, Real.rpow_neg hu.le]
  dsimp only [c₁, c₂, approxTrainLoss, x, a, s]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlam_pow : lam ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hu_pow : (η₀ * t) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
  have hs_ne : (1 - Real.sqrt lam) ≠ 0 := hs.ne'
  field_simp [hpi, hlam_pow, hu_pow, hs_ne]
  ring

/-- Expanding the incomplete-Gamma primitive `approxGenLossGamma` for late times recovers the
leading-order asymptotic formula `approxGenLossLeading`:
`approxGenLossGamma η₀ λ t / approxGenLossLeading η₀ λ t → 1` as `t → ∞`. -/
theorem tendsto_approxGenLossGamma_div_approxGenLossLeading {η₀ lam : ℝ} (hη : 0 < η₀)
    (hlam : 0 < lam) (hlam1 : lam < 1) :
    Tendsto (fun t ↦ approxGenLossGamma η₀ lam t / approxGenLossLeading η₀ lam t) atTop (𝓝 1) := by
  let s := 1 - Real.sqrt lam
  have hs : 0 < s := sub_pos.mpr (by simpa using Real.sqrt_lt_sqrt hlam.le hlam1)
  have hx_tend : Tendsto (fun t : ℝ ↦ 4 * η₀ * t * s ^ 2) atTop atTop :=
    (tendsto_id.const_mul_atTop (by positivity)).atTop_mul_const (sq_pos_of_pos hs)
  have hlow_tend : Tendsto (fun t : ℝ ↦ 1 - 3 / (2 * (4 * η₀ * t * s ^ 2))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ ↦ 3 / (2 * (4 * η₀ * t * s ^ 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hx_tend.const_mul_atTop two_pos)
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    set x := 4 * η₀ * t * s ^ 2
    have hx : 0 < x := by positivity
    have hrec1 := Real.upperIncompleteGamma_add_one_of_pos_right (-(1 : ℝ) / 2) hx
    rw [show (-(1 : ℝ) / 2 + 1) = (1 : ℝ) / 2 by norm_num] at hrec1
    have hrec2 := Real.upperIncompleteGamma_add_one_of_pos_right (-(3 : ℝ) / 2) hx
    rw [show (-(3 : ℝ) / 2 + 1) = -(1 : ℝ) / 2 by norm_num] at hrec2
    have hrec3 := Real.upperIncompleteGamma_add_one_of_pos_right (-(5 : ℝ) / 2) hx
    rw [show (-(5 : ℝ) / 2 + 1) = -(3 : ℝ) / 2 by norm_num] at hrec3
    have hgam52 := Real.upperIncompleteGamma_nonneg (-(5 : ℝ) / 2) x
    have hgam32_le : Real.upperIncompleteGamma (-(3 : ℝ) / 2) x ≤
        x ^ (-(5 : ℝ) / 2) * Real.exp (-x) := by linarith
    have hgam12_ge : x ^ (-(3 : ℝ) / 2) * Real.exp (-x) -
        (3 / 2) * (x ^ (-(5 : ℝ) / 2) * Real.exp (-x)) ≤
        Real.upperIncompleteGamma (-(1 : ℝ) / 2) x := by linarith
    have hdiff_ge : (1 - 3 / (2 * x)) * ((1 / 2) * (x ^ (-(3 : ℝ) / 2) * Real.exp (-x))) ≤
        x ^ (-(1 : ℝ) / 2) * Real.exp (-x) - Real.upperIncompleteGamma (1 / 2) x := by
      have hsub : x ^ (-(1 : ℝ) / 2) * Real.exp (-x) - Real.upperIncompleteGamma (1 / 2) x =
          (1 / 2) * Real.upperIncompleteGamma (-(1 : ℝ) / 2) x := by linarith
      have hx_pow : x ^ (-(5 : ℝ) / 2) = x⁻¹ * x ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]
        congr 1; norm_num
      rw [hx_pow] at hgam12_ge
      rw [hsub]
      nlinarith [show (1 - 3 / (2 * x)) * ((1 / 2) * (x ^ (-(3 : ℝ) / 2) * Real.exp (-x))) =
          (1 / 2) * (x ^ (-(3 : ℝ) / 2) * Real.exp (-x) -
            (3 / 2) * (x⁻¹ * x ^ (-(3 : ℝ) / 2) * Real.exp (-x))) by
        field_simp [hx.ne']]
    have hx_m12 : Real.sqrt (η₀ * t) / (η₀ * t) = 2 * s * x ^ (-(1 : ℝ) / 2) := by
      have hu : 0 < η₀ * t := mul_pos hη ht
      rw [show x = (2 * s) ^ (2 : ℝ) * (η₀ * t) by dsimp [x, s]; norm_cast; ring,
        Real.mul_rpow (by positivity) hu.le, ← Real.rpow_mul (by positivity),
        show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
        Real.sqrt_eq_rpow, ← Real.rpow_sub_one hu.ne' (1 / 2),
        show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by norm_num]
      field_simp [hs.ne']
    have hx_m32 : x ^ (-(3 : ℝ) / 2) = (2 * s) ^ (-3 : ℝ) * (η₀ * t) ^ (-((3 : ℝ) / 2)) := by
      have hu : 0 < η₀ * t := mul_pos hη ht
      rw [show x = (2 * s) ^ (2 : ℝ) * (η₀ * t) by dsimp [x, s]; norm_cast; ring,
        Real.mul_rpow (by positivity) hu.le, ← Real.rpow_mul (by positivity),
        show (2 : ℝ) * (-(3 : ℝ) / 2) = -3 by norm_num,
        show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by norm_num]
    have hgamma_eq : approxGenLossGamma η₀ lam t =
        (s / (Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4))) *
          (x ^ (-(1 : ℝ) / 2) * Real.exp (-x) - Real.upperIncompleteGamma (1 / 2) x) := by
      rw [approxGenLossGamma_def]
      dsimp only [x, s]
      have h4 :
          -4 * η₀ * (1 - Real.sqrt lam) ^ 2 * t = -(4 * η₀ * t * (1 - Real.sqrt lam) ^ 2) := by
        ring
      rw [h4, show Real.sqrt (η₀ * t) * Real.exp (-(4 * η₀ * t * (1 - Real.sqrt lam) ^ 2)) /
          (2 * Real.sqrt Real.pi * η₀ * t * lam ^ ((3 : ℝ) / 4)) =
          (Real.sqrt (η₀ * t) / (η₀ * t)) * Real.exp (-(4 * η₀ * t * (1 - Real.sqrt lam) ^ 2)) /
            (2 * Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4)) by ring, hx_m12]
      dsimp only [x, s]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.rpow_pos_of_pos hlam _).ne']
    have hlead_eq : approxGenLossLeading η₀ lam t =
        (s / (Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4))) *
          ((1 / 2) * (x ^ (-(3 : ℝ) / 2) * Real.exp (-x))) := by
      rw [approxGenLossLeading_def, approxTrainLoss_def]
      have hu : 0 < η₀ * t := mul_pos hη ht
      rw [hx_m32, Real.rpow_neg hu.le]
      have h2s : ((2 * s) ^ (-3 : ℝ)) = (8 * s ^ 3)⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
        ring
      have hs2 : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
      rw [h2s, hs2]
      dsimp only [x, s]
      have h4 :
          -4 * η₀ * (1 - Real.sqrt lam) ^ 2 * t = -(4 * η₀ * t * (1 - Real.sqrt lam) ^ 2) := by
        ring
      rw [h4]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.rpow_pos_of_pos hlam _).ne',
        (Real.rpow_pos_of_pos hu _).ne', hs.ne']
      ring
    have hlead_pos : 0 < approxGenLossLeading η₀ lam t := by
      rw [hlead_eq]
      positivity
    rw [le_div_iff₀ hlead_pos, hgamma_eq, hlead_eq]
    have hpref : 0 ≤ s / (Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hdiff_ge hpref]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    set x := 4 * η₀ * t * s ^ 2
    have hx : 0 < x := by positivity
    have hrec1 := Real.upperIncompleteGamma_add_one_of_pos_right (-(1 : ℝ) / 2) hx
    rw [show (-(1 : ℝ) / 2 + 1) = (1 : ℝ) / 2 by norm_num] at hrec1
    have hrec2 := Real.upperIncompleteGamma_add_one_of_pos_right (-(3 : ℝ) / 2) hx
    rw [show (-(3 : ℝ) / 2 + 1) = -(1 : ℝ) / 2 by norm_num] at hrec2
    have hgam32 := Real.upperIncompleteGamma_nonneg (-(3 : ℝ) / 2) x
    have hdiff_le : x ^ (-(1 : ℝ) / 2) * Real.exp (-x) - Real.upperIncompleteGamma (1 / 2) x ≤
        (1 / 2) * (x ^ (-(3 : ℝ) / 2) * Real.exp (-x)) := by linarith
    have hx_m12 : Real.sqrt (η₀ * t) / (η₀ * t) = 2 * s * x ^ (-(1 : ℝ) / 2) := by
      have hu : 0 < η₀ * t := mul_pos hη ht
      rw [show x = (2 * s) ^ (2 : ℝ) * (η₀ * t) by dsimp [x, s]; norm_cast; ring,
        Real.mul_rpow (by positivity) hu.le, ← Real.rpow_mul (by positivity),
        show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
        Real.sqrt_eq_rpow, ← Real.rpow_sub_one hu.ne' (1 / 2),
        show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by norm_num]
      field_simp [hs.ne']
    have hx_m32 : x ^ (-(3 : ℝ) / 2) = (2 * s) ^ (-3 : ℝ) * (η₀ * t) ^ (-((3 : ℝ) / 2)) := by
      have hu : 0 < η₀ * t := mul_pos hη ht
      rw [show x = (2 * s) ^ (2 : ℝ) * (η₀ * t) by dsimp [x, s]; norm_cast; ring,
        Real.mul_rpow (by positivity) hu.le, ← Real.rpow_mul (by positivity),
        show (2 : ℝ) * (-(3 : ℝ) / 2) = -3 by norm_num,
        show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by norm_num]
    have hgamma_eq : approxGenLossGamma η₀ lam t =
        (s / (Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4))) *
          (x ^ (-(1 : ℝ) / 2) * Real.exp (-x) - Real.upperIncompleteGamma (1 / 2) x) := by
      rw [approxGenLossGamma_def]
      dsimp only [x, s]
      have h4 :
          -4 * η₀ * (1 - Real.sqrt lam) ^ 2 * t = -(4 * η₀ * t * (1 - Real.sqrt lam) ^ 2) := by
        ring
      rw [h4, show Real.sqrt (η₀ * t) * Real.exp (-(4 * η₀ * t * (1 - Real.sqrt lam) ^ 2)) /
          (2 * Real.sqrt Real.pi * η₀ * t * lam ^ ((3 : ℝ) / 4)) =
          (Real.sqrt (η₀ * t) / (η₀ * t)) * Real.exp (-(4 * η₀ * t * (1 - Real.sqrt lam) ^ 2)) /
            (2 * Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4)) by ring, hx_m12]
      dsimp only [x, s]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.rpow_pos_of_pos hlam _).ne']
    have hlead_eq : approxGenLossLeading η₀ lam t =
        (s / (Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4))) *
          ((1 / 2) * (x ^ (-(3 : ℝ) / 2) * Real.exp (-x))) := by
      rw [approxGenLossLeading_def, approxTrainLoss_def]
      have hu : 0 < η₀ * t := mul_pos hη ht
      rw [hx_m32, Real.rpow_neg hu.le]
      have h2s : ((2 * s) ^ (-3 : ℝ)) = (8 * s ^ 3)⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
        ring
      have hs2 : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
      rw [h2s, hs2]
      dsimp only [x, s]
      have h4 :
          -4 * η₀ * (1 - Real.sqrt lam) ^ 2 * t = -(4 * η₀ * t * (1 - Real.sqrt lam) ^ 2) := by
        ring
      rw [h4]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.rpow_pos_of_pos hlam _).ne',
        (Real.rpow_pos_of_pos hu _).ne', hs.ne']
      ring
    have hlead_pos : 0 < approxGenLossLeading η₀ lam t := by
      rw [hlead_eq]
      positivity
    rw [div_le_one hlead_pos, hgamma_eq, hlead_eq]
    have hpref : 0 ≤ s / (Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4)) := by positivity
    exact mul_le_mul_of_nonneg_left hdiff_le hpref

private lemma integral_sqrt_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (0 : ℝ), Real.sqrt u * Real.exp (-(c * u)) =
      c ^ (-((3 : ℝ) / 2)) * (Real.sqrt Real.pi / 2) := by
  have hcongr : (fun u : ℝ ↦ Real.sqrt u * Real.exp (-(c * u))) =
      fun u : ℝ ↦ u ^ ((3 : ℝ) / 2 - 1) * Real.exp (-(c * u)) := by
    ext u
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [hcongr, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by norm_num : (0 : ℝ) < 3 / 2) hc]
  congr 1
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

private lemma tendsto_laplace_edge_ratio {w C : ℝ} (hw : 0 < w) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ0 : 0 < φ 0) (hφ_cont : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)))
    (hφ_bound : ∀ u ∈ Ioo 0 w, 0 ≤ φ u ∧ φ u ≤ C) :
    Tendsto (fun c ↦
      (∫ u in Ioo 0 w, Real.sqrt u * φ u * Real.exp (-(c * u))) /
        (φ 0 * ∫ u in Ioi (0 : ℝ), Real.sqrt u * Real.exp (-(c * u)))) atTop (𝓝 1) := by
  let denom₀ := φ 0 * (Real.sqrt Real.pi / 2)
  have hdenom₀ : denom₀ ≠ 0 :=
    mul_ne_zero hφ0.ne' (div_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne' two_ne_zero)
  let dom : ℝ → ℝ := fun v ↦ max C 0 * (Real.sqrt v * Real.exp (-v))
  have hdom_int : IntegrableOn dom (Ioi (0 : ℝ)) := by
    have h1 := (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos
      (s := (3 : ℝ) / 2) (by norm_num) le_rfl).const_mul (max C 0)
    refine IntegrableOn.congr_fun h1 (fun v _ ↦ ?_) measurableSet_Ioi
    dsimp only [dom]
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  let g : ℝ → ℝ → ℝ := fun c v ↦
    if v < c * w then Real.sqrt v * φ (v / c) * Real.exp (-v) else 0
  have hmeas : ∀ᶠ c : ℝ in atTop, AEStronglyMeasurable (g c) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Eventually.of_forall fun c ↦ ?_
    have hm : Measurable (g c) := by
      dsimp only [g]
      refine Measurable.ite measurableSet_Iio ?_ measurable_const
      exact ((Real.continuous_sqrt.measurable.mul (hφ_meas.comp (measurable_id.div_const c))).mul
        (Real.continuous_exp.measurable.comp measurable_neg))
    exact hm.aestronglyMeasurable
  have hbound : ∀ᶠ c : ℝ in atTop, ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)), ‖g c v‖ ≤ dom v := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    dsimp only [g, dom]
    split_ifs with hlt
    · have hlt' : v < w * c := by linarith [mul_comm c w]
      have hmem : v / c ∈ Ioo 0 w := ⟨div_pos hv hc, (div_lt_iff₀ hc).mpr hlt'⟩
      have ⟨_, hle⟩ := hφ_bound (v / c) hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc Real.sqrt v * φ (v / c) * Real.exp (-v)
          = φ (v / c) * (Real.sqrt v * Real.exp (-v)) := by ring
        _ ≤ max C 0 * (Real.sqrt v * Real.exp (-v)) :=
            mul_le_mul_of_nonneg_right (hle.trans (le_max_left C 0)) (by positivity)
    · rw [norm_zero]
      exact mul_nonneg (le_max_right C 0) (by positivity)
  have hlim : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun c ↦ g c v) atTop (𝓝 (Real.sqrt v * φ 0 * Real.exp (-v))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    have hev_lt : ∀ᶠ c : ℝ in atTop, v < c * w := by
      filter_upwards [eventually_gt_atTop (v / w)] with c hc
      exact (div_lt_iff₀ hw).mp hc
    have hdiv_tend : Tendsto (fun c ↦ v / c) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      exact div_pos hv hc
    have htend_prod : Tendsto (fun c ↦ Real.sqrt v * φ (v / c) * Real.exp (-v)) atTop
        (𝓝 (Real.sqrt v * φ 0 * Real.exp (-v))) :=
      (tendsto_const_nhds.mul (hφ_cont.comp hdiv_tend)).mul tendsto_const_nhds
    refine htend_prod.congr' ?_
    filter_upwards [hev_lt] with c hc
    simp [g, hc]
  have hint_tend := tendsto_integral_filter_of_dominated_convergence
    dom hmeas hbound hdom_int hlim
  have hlim_val : ∫ v in Ioi (0 : ℝ), Real.sqrt v * φ 0 * Real.exp (-v) = denom₀ := by
    have hrew : (fun v : ℝ ↦ Real.sqrt v * φ 0 * Real.exp (-v)) =
        fun v : ℝ ↦ φ 0 * (Real.sqrt v * Real.exp (-(1 * v))) := by
      ext v
      rw [one_mul]
      ring
    rw [hrew, integral_const_mul, integral_sqrt_mul_exp_neg_mul zero_lt_one,
      Real.one_rpow, one_mul]
  rw [hlim_val] at hint_tend
  have hratio_tend : Tendsto (fun c ↦ (∫ v in Ioi (0 : ℝ), g c v) / denom₀) atTop (𝓝 1) := by
    simpa [div_self hdenom₀] using hint_tend.div_const denom₀
  refine hratio_tend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have hscale : ∫ u in Ioo 0 w, Real.sqrt u * φ u * Real.exp (-(c * u)) =
      c ^ (-((3 : ℝ) / 2)) * ∫ v in Ioi (0 : ℝ), g c v := by
    have hset_eq : Ioo 0 w = Ioi (0 : ℝ) ∩ Iio w := Ioi_inter_Iio.symm
    rw [hset_eq, ← setIntegral_indicator measurableSet_Iio]
    have hcongr_u :
        (fun u : ℝ ↦
          (Iio w).indicator (fun u ↦ Real.sqrt u * φ u * Real.exp (-(c * u))) u) =
        fun u : ℝ ↦ c ^ (-(1 : ℝ) / 2) * g c (c * u) := by
      ext u
      dsimp only [g, indicator]
      by_cases hu : u < w
      · have hcu : c * u < c * w := mul_lt_mul_of_pos_left hu hc
        simp only [mem_Iio, hu, ↓reduceIte, hcu]
        by_cases hu0 : 0 ≤ u
        · rw [Real.sqrt_mul hc.le u, mul_div_cancel_left₀ u hc.ne', Real.sqrt_eq_rpow c]
          calc Real.sqrt u * φ u * Real.exp (-(c * u))
              = (c ^ (-(1 : ℝ) / 2) * c ^ ((1 : ℝ) / 2)) * Real.sqrt u * φ u *
                  Real.exp (-(c * u)) := by
                rw [← Real.rpow_add hc, show -(1 : ℝ) / 2 + 1 / 2 = 0 by norm_num,
                  Real.rpow_zero, one_mul]
            _ = c ^ (-(1 : ℝ) / 2) * (c ^ ((1 : ℝ) / 2) * Real.sqrt u * φ u *
                  Real.exp (-(c * u))) := by ring
        · have hu_neg : u < 0 := lt_of_not_ge hu0
          have hcu_neg : c * u < 0 := mul_neg_of_pos_of_neg hc hu_neg
          rw [Real.sqrt_eq_zero_of_nonpos hu_neg.le, Real.sqrt_eq_zero_of_nonpos hcu_neg.le]
          ring
      · have hcu : ¬ c * u < c * w := fun h ↦ hu ((mul_lt_mul_iff_of_pos_left hc).mp h)
        simp [mem_Iio, hu, hcu]
    rw [hcongr_u, integral_const_mul, integral_comp_mul_left_Ioi (g c) 0 hc, mul_zero,
      smul_eq_mul, ← mul_assoc, ← Real.rpow_neg_one c, ← Real.rpow_add hc]
    norm_num
  rw [hscale, integral_sqrt_mul_exp_neg_mul hc]
  have hcpow : c ^ (-((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  dsimp only [denom₀]
  field_simp [hcpow, hdenom₀]

private lemma mpTrainLoss_eq_edge_integral {η₀ lam t : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) :
    mpTrainLoss η₀ lam t =
      Real.exp (-(4 * η₀ * t * ProbabilityTheory.marchenkoPasturLowerEdge lam)) *
        ∫ u in Ioo 0 (4 * Real.sqrt lam),
          Real.sqrt u *
            (Real.sqrt (4 * Real.sqrt lam - u) / (2 * Real.pi * lam)) *
            Real.exp (-(4 * η₀ * t * u)) := by
  let a := ProbabilityTheory.marchenkoPasturLowerEdge lam
  let b := ProbabilityTheory.marchenkoPasturUpperEdge lam
  rw [mpTrainLoss_eq_integral_density η₀ hlam t]
  have hsupp :
      ∫ ν, ν * Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν =
      ∫ ν in Ioo a b,
        ν * Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ν hν ↦ ?_
    simp [ProbabilityTheory.marchenkoPasturDensity_of_notMem_Ioo hν]
  rw [hsupp, ← integral_indicator measurableSet_Ioo]
  have hshift :
      (∫ ν, (Ioo a b).indicator
        (fun ν ↦
          ν * Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν) ν) =
      ∫ u, (Ioo a b).indicator
        (fun ν ↦ ν * Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν)
        (u + a) :=
    (integral_add_right_eq_self _ a).symm
  rw [hshift]
  have hb_sub : b - a = 4 * Real.sqrt lam := by
    dsimp only [a, b]
    rw [ProbabilityTheory.marchenkoPasturLowerEdge_def,
      ProbabilityTheory.marchenkoPasturUpperEdge_def]
    ring
  have hcongr : (fun u : ℝ ↦ (Ioo a b).indicator
        (fun ν ↦ ν * Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν)
        (u + a)) =
      fun u : ℝ ↦ Real.exp (-(4 * η₀ * t * a)) *
        (Ioo 0 (4 * Real.sqrt lam)).indicator
          (fun u ↦ Real.sqrt u *
            (Real.sqrt (4 * Real.sqrt lam - u) / (2 * Real.pi * lam)) *
            Real.exp (-(4 * η₀ * t * u))) u := by
    ext u
    have hmem : u + a ∈ Ioo a b ↔ u ∈ Ioo 0 (4 * Real.sqrt lam) := by
      simp only [mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith [hb_sub]
    dsimp only [indicator]
    by_cases h1 : u + a ∈ Ioo a b <;> by_cases h2 : u ∈ Ioo 0 (4 * Real.sqrt lam)
    · simp only [h1, h2, ↓reduceIte]
      have ha_pos : 0 < a := by
        dsimp only [a]
        rw [ProbabilityTheory.marchenkoPasturLowerEdge_def]
        have : Real.sqrt lam < 1 := by simpa using Real.sqrt_lt_sqrt hlam.le hlam1
        exact sq_pos_of_pos (sub_pos.mpr this)
      have hν_pos : 0 < u + a := add_pos h2.1 ha_pos
      have hsub1 : u + a - a = u := add_sub_cancel_right u a
      have hsub2 : b - (u + a) = 4 * Real.sqrt lam - u := by linarith [hb_sub]
      rw [ProbabilityTheory.marchenkoPasturDensity_of_mem_Ioo hlam h1, hsub1, hsub2,
        Real.sqrt_mul h2.1.le]
      have hexp : Real.exp (-4 * η₀ * (u + a) * t) =
          Real.exp (-(4 * η₀ * t * a)) * Real.exp (-(4 * η₀ * t * u)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      have hlam_ne : lam ≠ 0 := hlam.ne'
      have hν_ne : u + a ≠ 0 := hν_pos.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hlam_ne, hν_ne, hpi_ne]
    · exact absurd (hmem.mp h1) h2
    · exact absurd (hmem.mpr h2) h1
    · simp [h1, h2]
  rw [hcongr, integral_const_mul, integral_indicator measurableSet_Ioo]

private lemma mpGenLoss_eq_edge_integral {η₀ lam t : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) :
    mpGenLoss η₀ lam t =
      Real.exp (-(4 * η₀ * t * ProbabilityTheory.marchenkoPasturLowerEdge lam)) *
        ∫ u in Ioo 0 (4 * Real.sqrt lam),
          Real.sqrt u *
            (Real.sqrt (4 * Real.sqrt lam - u) /
              (2 * Real.pi * lam * (ProbabilityTheory.marchenkoPasturLowerEdge lam + u))) *
            Real.exp (-(4 * η₀ * t * u)) := by
  let a := ProbabilityTheory.marchenkoPasturLowerEdge lam
  let b := ProbabilityTheory.marchenkoPasturUpperEdge lam
  rw [mpGenLoss_eq_pointMass_add_integral_density η₀ hlam t]
  have hmax : max 0 (1 - lam⁻¹) = 0 :=
    max_eq_left (sub_nonpos.mpr ((one_le_inv₀ hlam).mpr hlam1.le))
  rw [hmax, zero_add]
  have hsupp : ∫ ν, Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν =
      ∫ ν in Ioo a b,
        Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ν hν ↦ ?_
    simp [ProbabilityTheory.marchenkoPasturDensity_of_notMem_Ioo hν]
  rw [hsupp, ← integral_indicator measurableSet_Ioo]
  have hshift :
      (∫ ν, (Ioo a b).indicator
        (fun ν ↦ Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν) ν) =
      ∫ u, (Ioo a b).indicator
        (fun ν ↦ Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν)
        (u + a) :=
    (integral_add_right_eq_self _ a).symm
  rw [hshift]
  have hb_sub : b - a = 4 * Real.sqrt lam := by
    dsimp only [a, b]
    rw [ProbabilityTheory.marchenkoPasturLowerEdge_def,
      ProbabilityTheory.marchenkoPasturUpperEdge_def]
    ring
  have hcongr : (fun u : ℝ ↦ (Ioo a b).indicator
        (fun ν ↦ Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν)
        (u + a)) =
      fun u : ℝ ↦ Real.exp (-(4 * η₀ * t * a)) *
        (Ioo 0 (4 * Real.sqrt lam)).indicator
          (fun u ↦ Real.sqrt u *
            (Real.sqrt (4 * Real.sqrt lam - u) / (2 * Real.pi * lam * (a + u))) *
            Real.exp (-(4 * η₀ * t * u))) u := by
    ext u
    have hmem : u + a ∈ Ioo a b ↔ u ∈ Ioo 0 (4 * Real.sqrt lam) := by
      simp only [mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith [hb_sub]
    dsimp only [indicator]
    by_cases h1 : u + a ∈ Ioo a b <;> by_cases h2 : u ∈ Ioo 0 (4 * Real.sqrt lam)
    · simp only [h1, h2, ↓reduceIte]
      have hsub1 : u + a - a = u := add_sub_cancel_right u a
      have hsub2 : b - (u + a) = 4 * Real.sqrt lam - u := by linarith [hb_sub]
      rw [ProbabilityTheory.marchenkoPasturDensity_of_mem_Ioo hlam h1, hsub1, hsub2,
        Real.sqrt_mul h2.1.le]
      have hexp : Real.exp (-4 * η₀ * (u + a) * t) =
          Real.exp (-(4 * η₀ * t * a)) * Real.exp (-(4 * η₀ * t * u)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      have hadd : u + a = a + u := add_comm u a
      rw [hadd]
      ring
    · exact absurd (hmem.mp h1) h2
    · exact absurd (hmem.mpr h2) h1
    · simp [h1, h2]
  rw [hcongr, integral_const_mul, integral_indicator measurableSet_Ioo]

private lemma approxTrainLoss_eq_edge_factor {η₀ lam t : ℝ} (hη : 0 < η₀) (hlam : 0 < lam)
    (ht : 0 < t) :
    approxTrainLoss η₀ lam t =
      Real.exp (-(4 * η₀ * t * ProbabilityTheory.marchenkoPasturLowerEdge lam)) *
        ((Real.sqrt (4 * Real.sqrt lam) / (2 * Real.pi * lam)) *
          ∫ u in Ioi (0 : ℝ), Real.sqrt u * Real.exp (-(4 * η₀ * t * u))) := by
  have hc : 0 < 4 * η₀ * t := by positivity
  rw [integral_sqrt_mul_exp_neg_mul hc, approxTrainLoss_def,
    ProbabilityTheory.marchenkoPasturLowerEdge_def]
  have hsqrt_w : Real.sqrt (4 * Real.sqrt lam) = 2 * lam ^ ((1 : ℝ) / 4) := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]
    norm_num
  have hcpow : (4 * η₀ * t) ^ (-((3 : ℝ) / 2)) =
      (1 / 8) * ((η₀ * t) ^ ((3 : ℝ) / 2))⁻¹ := by
    have hsplit : 4 * η₀ * t = 4 * (η₀ * t) := by ring
    have h4 : (4 : ℝ) ^ (-((3 : ℝ) / 2)) = 1 / 8 := by
      have h42 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      rw [h42, ← Real.rpow_mul two_pos.le]
      norm_num
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity), h4, Real.rpow_neg (by positivity)]
  have hlam34 : lam ^ ((3 : ℝ) / 4) * lam ^ ((1 : ℝ) / 4) = lam := by
    rw [← Real.rpow_add hlam]
    norm_num
  have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [hsqrt_w, hcpow]
  have hexp : Real.exp (-4 * η₀ * (1 - Real.sqrt lam) ^ 2 * t) =
      Real.exp (-(4 * η₀ * t * (1 - Real.sqrt lam) ^ 2)) := by
    congr 1
    ring
  rw [hexp]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hlampow_ne : lam ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hupow_ne : (η₀ * t) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hη ht) _).ne'
  rw [div_eq_iff (by positivity), mul_assoc (Real.exp _)]
  have hcoeff :
      2 * lam ^ ((1 : ℝ) / 4) / (2 * Real.pi * lam) *
          (1 / 8 * ((η₀ * t) ^ ((3 : ℝ) / 2))⁻¹ * (Real.sqrt Real.pi / 2)) *
          (16 * Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4) * (η₀ * t) ^ ((3 : ℝ) / 2)) = 1 := by
    calc 2 * lam ^ ((1 : ℝ) / 4) / (2 * Real.pi * lam) *
          (1 / 8 * ((η₀ * t) ^ ((3 : ℝ) / 2))⁻¹ * (Real.sqrt Real.pi / 2)) *
          (16 * Real.sqrt Real.pi * lam ^ ((3 : ℝ) / 4) * (η₀ * t) ^ ((3 : ℝ) / 2))
        = (lam ^ ((3 : ℝ) / 4) * lam ^ ((1 : ℝ) / 4) / lam) *
            (Real.sqrt Real.pi ^ 2 / Real.pi) *
            ((η₀ * t) ^ ((3 : ℝ) / 2) * ((η₀ * t) ^ ((3 : ℝ) / 2))⁻¹) := by
          field_simp [hpi, hlam_ne, hlampow_ne, hupow_ne]
          ring
      _ = 1 := by
          rw [hlam34, div_self hlam_ne, hpi_sq, div_self Real.pi_ne_zero, mul_inv_cancel₀ hupow_ne]
          ring
  rw [hcoeff, mul_one]

/-- Rigorous late-time asymptotic equivalence for the training loss in the underparameterized
regime `0 < lam < 1`: `L_tr(η₀, λ, t) / L_tr^approx(η₀, λ, t) → 1` as `t → ∞`. -/
theorem tendsto_mpTrainLoss_div_approxTrainLoss {η₀ lam : ℝ} (hη : 0 < η₀) (hlam : 0 < lam)
    (hlam1 : lam < 1) :
    Tendsto (fun t ↦ mpTrainLoss η₀ lam t / approxTrainLoss η₀ lam t) atTop (𝓝 1) := by
  have hw : 0 < 4 * Real.sqrt lam := by positivity
  let φ : ℝ → ℝ := fun u ↦ Real.sqrt (4 * Real.sqrt lam - u) / (2 * Real.pi * lam)
  have hφ_meas : Measurable φ := by fun_prop
  have hφ0 : 0 < φ 0 := by
    dsimp only [φ]
    rw [sub_zero]
    positivity
  have hφ_cont : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) := by
    have hc : Continuous φ := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hφ_bound : ∀ u ∈ Ioo 0 (4 * Real.sqrt lam), 0 ≤ φ u ∧ φ u ≤ φ 0 := by
    intro u hu
    dsimp only [φ]
    refine ⟨by positivity, ?_⟩
    gcongr
    linarith [hu.1]
  have hbase := tendsto_laplace_edge_ratio hw hφ_meas hφ0 hφ_cont hφ_bound
  have hc_tend : Tendsto (fun t ↦ 4 * η₀ * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  refine (hbase.comp hc_tend).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply]
  dsimp only [φ]
  simp only [sub_zero]
  rw [mpTrainLoss_eq_edge_integral hlam hlam1, approxTrainLoss_eq_edge_factor hη hlam ht]
  have hexp_ne :
      Real.exp (-(4 * η₀ * t * ProbabilityTheory.marchenkoPasturLowerEdge lam)) ≠ 0 :=
    (Real.exp_pos _).ne'
  exact (mul_div_mul_left _ _ hexp_ne).symm

/-- Rigorous late-time asymptotic equivalence for the generalization loss in the underparameterized
regime `0 < lam < 1`: `L_gen(η₀, λ, t) / L_gen^approx(η₀, λ, t) → 1` as `t → ∞`. -/
theorem tendsto_mpGenLoss_div_approxGenLossLeading {η₀ lam : ℝ} (hη : 0 < η₀) (hlam : 0 < lam)
    (hlam1 : lam < 1) :
    Tendsto (fun t ↦ mpGenLoss η₀ lam t / approxGenLossLeading η₀ lam t) atTop (𝓝 1) := by
  have ha : 0 < ProbabilityTheory.marchenkoPasturLowerEdge lam := by
    rw [ProbabilityTheory.marchenkoPasturLowerEdge_def]
    have : Real.sqrt lam < 1 := by simpa using Real.sqrt_lt_sqrt hlam.le hlam1
    exact sq_pos_of_pos (sub_pos.mpr this)
  have hw : 0 < 4 * Real.sqrt lam := by positivity
  let φ : ℝ → ℝ := fun u ↦
    Real.sqrt (4 * Real.sqrt lam - u) /
      (2 * Real.pi * lam * (ProbabilityTheory.marchenkoPasturLowerEdge lam + u))
  have hφ_meas : Measurable φ := by fun_prop
  have hφ0 : 0 < φ 0 := by
    dsimp only [φ]
    rw [sub_zero, add_zero]
    positivity
  have hφ_cont : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) := by
    have hcont_at : ContinuousAt φ 0 := by
      dsimp only [φ]
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      rw [add_zero]
      positivity
    exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  have hφ_bound : ∀ u ∈ Ioo 0 (4 * Real.sqrt lam), 0 ≤ φ u ∧ φ u ≤ φ 0 := by
    intro u hu
    dsimp only [φ]
    have hden_nonneg : 0 ≤ ProbabilityTheory.marchenkoPasturLowerEdge lam + u :=
      add_nonneg (ProbabilityTheory.marchenkoPasturLowerEdge_nonneg lam) hu.1.le
    refine ⟨by positivity, ?_⟩
    rw [sub_zero, add_zero]
    gcongr
    · linarith [hu.1]
    · linarith [hu.1]
  have hbase := tendsto_laplace_edge_ratio hw hφ_meas hφ0 hφ_cont hφ_bound
  have hc_tend : Tendsto (fun t ↦ 4 * η₀ * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  refine (hbase.comp hc_tend).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply]
  dsimp only [φ]
  simp only [sub_zero, add_zero]
  have hs_nonneg : 0 ≤ 1 - Real.sqrt lam := by
    have : Real.sqrt lam < 1 := by simpa using Real.sqrt_lt_sqrt hlam.le hlam1
    linarith
  have ha_eq : (1 - Real.sqrt lam) ^ (-2 : ℝ) =
      (ProbabilityTheory.marchenkoPasturLowerEdge lam)⁻¹ := by
    rw [ProbabilityTheory.marchenkoPasturLowerEdge_def,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_nonneg,
      Real.rpow_natCast]
  rw [mpGenLoss_eq_edge_integral hlam hlam1, approxGenLossLeading_def,
    approxTrainLoss_eq_edge_factor hη hlam ht, ha_eq, mul_assoc]
  have hexp_ne :
      Real.exp (-(4 * η₀ * t * ProbabilityTheory.marchenkoPasturLowerEdge lam)) ≠ 0 :=
    (Real.exp_pos _).ne'
  rw [(mul_div_mul_left _ _ hexp_ne).symm]
  congr 1
  ring

/-- Rigorous late-time asymptotic equivalence between `mpGenLoss` and the incomplete-Gamma
approximation `approxGenLossGamma` (`Eq. \ref{eq:app_lgen_aprox}`) for `0 < lam < 1`:
`L_gen(η₀, λ, t) / L_gen^Gamma(η₀, λ, t) → 1` as `t → ∞`. -/
theorem tendsto_mpGenLoss_div_approxGenLossGamma {η₀ lam : ℝ} (hη : 0 < η₀) (hlam : 0 < lam)
    (hlam1 : lam < 1) :
    Tendsto (fun t ↦ mpGenLoss η₀ lam t / approxGenLossGamma η₀ lam t) atTop (𝓝 1) := by
  have h1 := tendsto_mpGenLoss_div_approxGenLossLeading hη hlam hlam1
  have h2 := tendsto_approxGenLossGamma_div_approxGenLossLeading hη hlam hlam1
  have hdiv : Tendsto
      (fun t ↦ (mpGenLoss η₀ lam t / approxGenLossLeading η₀ lam t) /
        (approxGenLossGamma η₀ lam t / approxGenLossLeading η₀ lam t)) atTop (𝓝 (1 / 1)) :=
    h1.div h2 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs : 0 < 1 - Real.sqrt lam :=
    sub_pos.mpr (by simpa using Real.sqrt_lt_sqrt hlam.le hlam1)
  have hlead_pos : 0 < approxGenLossLeading η₀ lam t := by
    rw [approxGenLossLeading_def, approxTrainLoss_def]
    positivity
  exact div_div_div_cancel_right₀ hlead_pos.ne' _ _

end LateTimeAsymptotics

end Papers.arxiv_2310_16441
