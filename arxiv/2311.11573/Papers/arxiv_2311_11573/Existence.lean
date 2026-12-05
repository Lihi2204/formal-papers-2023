module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carina Geldhauser, Michael Herrmann, Dirk
   Janßen, "Traveling phase interfaces in viscous forward-backward diffusion equations",
   arXiv:2311.11573, https://arxiv.org/abs/2311.11573, DOI:
   https://doi.org/10.1007/s10884-024-10382-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_11573.WaveODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence and Uniqueness of Monotone and Relevant Traveling Waves

Formalizes the derivative consistency constraints, primitive monotone
traveling-wave profile $U$, two-parameter monotone traveling-wave family, and one-parameter
subfamily of vanishing-viscosity-relevant traveling waves for Carina Geldhauser, Michael
Herrmann, and Dirk Janßen, *Traveling phase
interfaces in viscous forward-backward diffusion equations*
(`arXiv:2311.11573v1`, `paper.tex`, lines 643–651 and 812–985).

## Main declarations

* Consistency and primitive profile:
  `SatisfiesDerivConstraints`, `satisfiesDerivConstraints_def`, `satisfiesDerivConstraints_iff`,
  `waveProfileOfDeriv`, `waveProfileOfDeriv_def`, `waveProfileOfDeriv_apply`,
  `waveProfileOfDeriv_eval_neg_Xi`, `waveProfileOfDeriv_eval_pos_Xi`,
  `waveProfileOfDeriv_eq_neg_kappa_sub`, `waveProfileOfDeriv_eq_kappa_add`,
  `hasDerivAt_waveProfileOfDeriv`, `deriv_waveProfileOfDeriv`, `contDiff_one_waveProfileOfDeriv`,
  `monotone_waveProfileOfDeriv`, `strictMono_waveProfileOfDeriv`,
  `waveProfileOfDeriv_lt_neg_kappa`, `waveProfileOfDeriv_le_neg_kappa`,
  `waveProfileOfDeriv_mem_Ioo`, `waveProfileOfDeriv_mem_Icc`, `waveProfileOfDeriv_gt_kappa`,
  `waveProfileOfDeriv_ge_kappa`.
* Two-parameter traveling-wave family: `sigmaLowerBound`, `sigmaUpperBound`,
  `sigmaLowerBound_lt_zero`,
  `zero_lt_sigmaUpperBound`, `sigmaLowerBound_lt_sigmaUpperBound`, `waveBPlus`, `waveBPlus_pos`,
  `waveBPlus_eq_sinh`, `travelingWaveDeriv`, `travelingWaveProfile`,
  `isTravelingWaveDerivSol_travelingWaveDeriv`, `satisfiesDerivConstraints_travelingWaveDeriv`,
  `travelingWaveDeriv_pos`, `coeffAMinus_travelingWave_nonneg`, `coeffCPlus_travelingWave_nonneg`,
  `coeffCMinus_travelingWave_pos`, `existsUnique_travelingWaveDeriv_of_mem_sigmaInterval`,
  `travelingWaveDeriv_unique_of_mem_sigmaInterval`, `travelingWaveDeriv_injective_sigma`,
  `isTravelingWaveDerivSol_and_constraints_iff`,
  `existsUnique_sigma_of_isTravelingWaveDerivSol_and_constraints`.
* Relevant traveling-wave subfamily: `coeffDMinus`, `coeffDPlus`, `interfaceIntegralFun`,
  `interfaceIntegralFun_eq_exp`, `existsUnique_interfaceIntegralFun_eq`, `relevantXi`,
  `relevantSigma`, `relevantBMinus`, `relevantBPlus`, `relevantWaveDeriv`, `relevantWaveProfile`,
  `relevantXi_pos`, `interfaceIntegralFun_relevantXi`, `relevantXi_eq_of_interfaceIntegralFun_eq`,
  `relevantSigma_lt_zero`, `relevantSigma_mem_Icc`, `relevantBMinus_eq`, `relevantBPlus_eq`,
  `relevantWaveDeriv_eq`, `relevantWaveDeriv_of_le_neg`, `coeffAMinus_relevant_eq_zero`,
  `coeffAPlus_relevant_eq`, `coeffAPlus_relevant_pos`, `relevantBMinus_lt_zero`,
  `relevantBPlus_pos`, `coeffCMinus_relevant_pos`, `coeffCPlus_relevant_pos`,
  `eq_relevant_of_left_exp`, `existsUnique_relevantTravelingWave`.

## Source correspondence

* Lines 645–650: `SatisfiesDerivConstraints`,
  `waveProfileOfDeriv`, derivative/monotonicity/phase-bound API.
* Lines 813–897:
  `sigmaLowerBound`, `sigmaUpperBound`, `waveBPlus`, `waveBPlus_eq_sinh`, `travelingWaveDeriv`,
  `travelingWaveProfile`, `existsUnique_travelingWaveDeriv_of_mem_sigmaInterval`,
  `isTravelingWaveDerivSol_and_constraints_iff`.
* Lines 907–982:
  `coeffDMinus`, `coeffDPlus`, `interfaceIntegralFun`, `existsUnique_interfaceIntegralFun_eq`,
  `relevantXi`, `relevantSigma`, `relevantBMinus`, `relevantBPlus`, `relevantWaveDeriv`,
  `relevantWaveProfile`, `existsUnique_relevantTravelingWave`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2311_11573

/-! ### 1. Derivative Consistency Constraints and Primitive Wave Profile -/

/-- Consistency constraints on $V = \mathrm{d}U/\mathrm{d}X$: interval integrability on
$[-\Xi, \Xi]$, nonnegativity everywhere, and $\int_{-\Xi}^{\Xi} V = 2\kappa$. -/
def SatisfiesDerivConstraints (κ Ξ : ℝ) (V : ℝ → ℝ) : Prop :=
  IntervalIntegrable V volume (-Ξ) Ξ ∧ (∀ X, 0 ≤ V X) ∧ ∫ X in (-Ξ)..Ξ, V X = 2 * κ

theorem satisfiesDerivConstraints_def (κ Ξ : ℝ) (V : ℝ → ℝ) :
    SatisfiesDerivConstraints κ Ξ V =
      (IntervalIntegrable V volume (-Ξ) Ξ ∧ (∀ X, 0 ≤ V X) ∧ ∫ X in (-Ξ)..Ξ, V X = 2 * κ) := rfl

@[simp, grind =] theorem satisfiesDerivConstraints_iff (κ Ξ : ℝ) (V : ℝ → ℝ) :
    SatisfiesDerivConstraints κ Ξ V ↔
      IntervalIntegrable V volume (-Ξ) Ξ ∧ (∀ X, 0 ≤ V X) ∧ ∫ X in (-Ξ)..Ξ, V X = 2 * κ := Iff.rfl

/-- Primitive profile $U(X) := -\kappa + \int_{-\Xi}^X V(Y)\,\mathrm{d}Y$. -/
noncomputable def waveProfileOfDeriv (κ Ξ : ℝ) (V : ℝ → ℝ) (X : ℝ) : ℝ :=
  -κ + ∫ Y in (-Ξ)..X, V Y

theorem waveProfileOfDeriv_def (κ Ξ : ℝ) (V : ℝ → ℝ) :
    waveProfileOfDeriv κ Ξ V = fun X ↦ -κ + ∫ Y in (-Ξ)..X, V Y := rfl

@[simp, grind =] theorem waveProfileOfDeriv_apply (κ Ξ : ℝ) (V : ℝ → ℝ) (X : ℝ) :
    waveProfileOfDeriv κ Ξ V X = -κ + ∫ Y in (-Ξ)..X, V Y := rfl

/-- Boundary value $U(-\Xi) = -\kappa$. -/
theorem waveProfileOfDeriv_eval_neg_Xi (κ Ξ : ℝ) (V : ℝ → ℝ) :
    waveProfileOfDeriv κ Ξ V (-Ξ) = -κ := by
  rw [waveProfileOfDeriv_apply, intervalIntegral.integral_same, add_zero]

/-- Boundary value $U(+\Xi) = +\kappa$ when $\int_{-\Xi}^{\Xi} V = 2\kappa$. -/
theorem waveProfileOfDeriv_eval_pos_Xi {κ Ξ : ℝ} {V : ℝ → ℝ}
    (hInt : ∫ X in (-Ξ)..Ξ, V X = 2 * κ) : waveProfileOfDeriv κ Ξ V Ξ = κ := by
  rw [waveProfileOfDeriv_apply, hInt]; ring

/-- Integral representation $U(X) = -\kappa - \int_X^{-\Xi} V(Y)\,\mathrm{d}Y$. -/
theorem waveProfileOfDeriv_eq_neg_kappa_sub (κ Ξ : ℝ) (V : ℝ → ℝ) (X : ℝ) :
    waveProfileOfDeriv κ Ξ V X = -κ - ∫ Y in X..(-Ξ), V Y := by
  rw [waveProfileOfDeriv_apply, intervalIntegral.integral_symm X (-Ξ), sub_eq_add_neg]

private lemma continuous_ii {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable a b

/-- Integral representation $U(X) = \kappa + \int_{\Xi}^X V(Y)\,\mathrm{d}Y$ for continuous $V$
with $\int_{-\Xi}^{\Xi} V = 2\kappa$. -/
theorem waveProfileOfDeriv_eq_kappa_add {κ Ξ : ℝ} {V : ℝ → ℝ} (hV : Continuous V)
    (hInt : ∫ X in (-Ξ)..Ξ, V X = 2 * κ) (X : ℝ) :
    waveProfileOfDeriv κ Ξ V X = κ + ∫ Y in Ξ..X, V Y := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (continuous_ii hV (-Ξ) Ξ) (continuous_ii hV Ξ X)
  rw [waveProfileOfDeriv_apply, ← hadd, hInt]; ring

/-- Derivative of `waveProfileOfDeriv` for continuous $V$. -/
theorem hasDerivAt_waveProfileOfDeriv {κ Ξ : ℝ} {V : ℝ → ℝ} (hV : Continuous V) (X : ℝ) :
    HasDerivAt (waveProfileOfDeriv κ Ξ V) (V X) X :=
  (intervalIntegral.integral_hasDerivAt_right (continuous_ii hV (-Ξ) X)
    (hV.stronglyMeasurableAtFilter volume (𝓝 X)) hV.continuousAt).const_add (-κ)

/-- Pointwise `deriv` formula for `waveProfileOfDeriv`. -/
theorem deriv_waveProfileOfDeriv {κ Ξ : ℝ} {V : ℝ → ℝ} (hV : Continuous V) (X : ℝ) :
    deriv (waveProfileOfDeriv κ Ξ V) X = V X := (hasDerivAt_waveProfileOfDeriv hV X).deriv

/-- Continuous differentiability ($C^1$) of `waveProfileOfDeriv` for continuous $V$. -/
theorem contDiff_one_waveProfileOfDeriv {κ Ξ : ℝ} {V : ℝ → ℝ} (hV : Continuous V) :
    ContDiff ℝ 1 (waveProfileOfDeriv κ Ξ V) :=
  contDiff_one_iff_deriv.mpr ⟨fun X ↦ (hasDerivAt_waveProfileOfDeriv hV X).differentiableAt,
    hV.congr fun X ↦ (deriv_waveProfileOfDeriv hV X).symm⟩

/-- Monotonicity of `waveProfileOfDeriv` when $V$ is continuous and nonnegative. -/
theorem monotone_waveProfileOfDeriv {κ Ξ : ℝ} {V : ℝ → ℝ} (hV : Continuous V)
    (hV_nn : ∀ X, 0 ≤ V X) : Monotone (waveProfileOfDeriv κ Ξ V) :=
  monotone_of_deriv_nonneg (fun X ↦ (hasDerivAt_waveProfileOfDeriv hV X).differentiableAt)
    fun X ↦ (deriv_waveProfileOfDeriv hV X).symm ▸ hV_nn X

/-- Strict monotonicity of `waveProfileOfDeriv` when $V$ is continuous and strictly positive. -/
theorem strictMono_waveProfileOfDeriv {κ Ξ : ℝ} {V : ℝ → ℝ} (hV : Continuous V)
    (hV_pos : ∀ X, 0 < V X) : StrictMono (waveProfileOfDeriv κ Ξ V) :=
  strictMono_of_deriv_pos fun X ↦ (deriv_waveProfileOfDeriv hV X).symm ▸ hV_pos X

/-- Strict left-phase bound $U(X) < -\kappa$ for $X < -\Xi$. -/
theorem waveProfileOfDeriv_lt_neg_kappa {κ Ξ : ℝ} {V : ℝ → ℝ} (hV : Continuous V)
    (hV_pos : ∀ X, 0 < V X) {X : ℝ} (hX : X < -Ξ) : waveProfileOfDeriv κ Ξ V X < -κ :=
  (strictMono_waveProfileOfDeriv hV hV_pos hX).trans_eq (waveProfileOfDeriv_eval_neg_Xi κ Ξ V)

/-- Closed left-phase bound $U(X) \le -\kappa$ for $X \le -\Xi$. -/
theorem waveProfileOfDeriv_le_neg_kappa {κ Ξ : ℝ} {V : ℝ → ℝ} (hV : Continuous V)
    (hV_nn : ∀ X, 0 ≤ V X) {X : ℝ} (hX : X ≤ -Ξ) : waveProfileOfDeriv κ Ξ V X ≤ -κ :=
  (monotone_waveProfileOfDeriv hV hV_nn hX).trans_eq (waveProfileOfDeriv_eval_neg_Xi κ Ξ V)

/-- Strict spinodal confinement $U(X) \in (-\kappa, \kappa)$ on $(-\Xi, \Xi)$. -/
theorem waveProfileOfDeriv_mem_Ioo {κ Ξ : ℝ} {V : ℝ → ℝ} (hV : Continuous V)
    (hV_pos : ∀ X, 0 < V X) (hInt : ∫ X in (-Ξ)..Ξ, V X = 2 * κ) {X : ℝ}
    (hX : X ∈ Set.Ioo (-Ξ) Ξ) : waveProfileOfDeriv κ Ξ V X ∈ Set.Ioo (-κ) κ :=
  ⟨(waveProfileOfDeriv_eval_neg_Xi κ Ξ V).symm.trans_lt
      (strictMono_waveProfileOfDeriv hV hV_pos hX.1),
    (strictMono_waveProfileOfDeriv hV hV_pos hX.2).trans_eq (waveProfileOfDeriv_eval_pos_Xi hInt)⟩

/-- Spinodal confinement $U(X) \in [-\kappa, \kappa]$ on $[-\Xi, \Xi]$. -/
theorem waveProfileOfDeriv_mem_Icc {κ Ξ : ℝ} {V : ℝ → ℝ} (hV : Continuous V)
    (hV_nn : ∀ X, 0 ≤ V X) (hInt : ∫ X in (-Ξ)..Ξ, V X = 2 * κ) {X : ℝ}
    (hX : X ∈ Set.Icc (-Ξ) Ξ) : waveProfileOfDeriv κ Ξ V X ∈ Set.Icc (-κ) κ :=
  ⟨(waveProfileOfDeriv_eval_neg_Xi κ Ξ V).symm.trans_le
      (monotone_waveProfileOfDeriv hV hV_nn hX.1),
    (monotone_waveProfileOfDeriv hV hV_nn hX.2).trans_eq (waveProfileOfDeriv_eval_pos_Xi hInt)⟩

/-- Strict right-phase bound $\kappa < U(X)$ for $\Xi < X$. -/
theorem waveProfileOfDeriv_gt_kappa {κ Ξ : ℝ} {V : ℝ → ℝ} (hV : Continuous V)
    (hV_pos : ∀ X, 0 < V X) (hInt : ∫ X in (-Ξ)..Ξ, V X = 2 * κ) {X : ℝ} (hX : Ξ < X) :
    κ < waveProfileOfDeriv κ Ξ V X :=
  (waveProfileOfDeriv_eval_pos_Xi hInt).symm.trans_lt (strictMono_waveProfileOfDeriv hV hV_pos hX)

/-- Closed right-phase bound $\kappa \le U(X)$ for $\Xi \le X$. -/
theorem waveProfileOfDeriv_ge_kappa {κ Ξ : ℝ} {V : ℝ → ℝ} (hV : Continuous V)
    (hV_nn : ∀ X, 0 ≤ V X) (hInt : ∫ X in (-Ξ)..Ξ, V X = 2 * κ) {X : ℝ} (hX : Ξ ≤ X) :
    κ ≤ waveProfileOfDeriv κ Ξ V X :=
  (waveProfileOfDeriv_eval_pos_Xi hInt).symm.trans_le (monotone_waveProfileOfDeriv hV hV_nn hX)

/-! ### 2. Two-Parameter Family of Monotone Traveling Waves -/

/-- Lower admissible bound on $\sigma = B_- / B_+$. -/
noncomputable def sigmaLowerBound (ν κ S Ξ : ℝ) : ℝ :=
  -(tauPP ν κ S / tauPM ν κ S) * Real.exp (-(muPlus ν κ S - muMinus ν κ S) * Ξ)

/-- Upper admissible bound on $\sigma = B_- / B_+$. -/
noncomputable def sigmaUpperBound (ν κ S Ξ : ℝ) : ℝ :=
  -(tauMP ν κ S / tauMM ν κ S) * Real.exp ((muPlus ν κ S - muMinus ν κ S) * Ξ)

theorem sigmaLowerBound_def (ν κ S Ξ : ℝ) : sigmaLowerBound ν κ S Ξ =
    -(tauPP ν κ S / tauPM ν κ S) * Real.exp (-(muPlus ν κ S - muMinus ν κ S) * Ξ) := rfl

theorem sigmaUpperBound_def (ν κ S Ξ : ℝ) : sigmaUpperBound ν κ S Ξ =
    -(tauMP ν κ S / tauMM ν κ S) * Real.exp ((muPlus ν κ S - muMinus ν κ S) * Ξ) := rfl

/-- Strict negativity of `sigmaLowerBound`. -/
theorem sigmaLowerBound_lt_zero {ν κ S : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (Ξ : ℝ) : sigmaLowerBound ν κ S Ξ < 0 :=
  sigmaLowerBound_def ν κ S Ξ ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos
    (div_pos_of_neg_of_neg (tauPP_neg hν hS hκ₀ hκ₁) (tauPM_neg hν hS hκ₀ hκ₁))) (Real.exp_pos _)

/-- Strict positivity of `sigmaUpperBound`. -/
theorem zero_lt_sigmaUpperBound {ν κ S : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (Ξ : ℝ) : 0 < sigmaUpperBound ν κ S Ξ :=
  sigmaUpperBound_def ν κ S Ξ ▸ mul_pos (neg_pos.mpr
    (div_neg_of_pos_of_neg (tauMP_pos hν hS hκ₀ hκ₁) (tauMM_neg hν hS hκ₀ hκ₁))) (Real.exp_pos _)

/-- Strict separation `sigmaLowerBound ν κ S Ξ < sigmaUpperBound ν κ S Ξ`. -/
theorem sigmaLowerBound_lt_sigmaUpperBound {ν κ S : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (Ξ : ℝ) :
    sigmaLowerBound ν κ S Ξ < sigmaUpperBound ν κ S Ξ :=
  (sigmaLowerBound_lt_zero hν hκ₀ hκ₁ hS Ξ).trans (zero_lt_sigmaUpperBound hν hκ₀ hκ₁ hS Ξ)

/-- Explicit spinodal amplitude $B_+$ enforcing $\int_{-\Xi}^{\Xi} V = 2\kappa$. -/
noncomputable def waveBPlus (ν κ S Ξ σ : ℝ) : ℝ :=
  2 * κ / ∫ X in (-Ξ)..Ξ, (σ * Real.exp (muMinus ν κ S * X) + Real.exp (muPlus ν κ S * X))

theorem waveBPlus_def (ν κ S Ξ σ : ℝ) : waveBPlus ν κ S Ξ σ =
    2 * κ / ∫ X in (-Ξ)..Ξ, (σ * Real.exp (muMinus ν κ S * X) + Real.exp (muPlus ν κ S * X)) :=
  rfl

private lemma continuous_exp_const_mul (r : ℝ) : Continuous fun X : ℝ ↦ Real.exp (r * X) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private lemma integral_exp_const_mul (r : ℝ) (hr : r ≠ 0) (a b : ℝ) :
    ∫ X in a..b, Real.exp (r * X) = (Real.exp (r * b) - Real.exp (r * a)) / r := by
  have hhd : ∀ X ∈ Set.uIcc a b, HasDerivAt (fun Y ↦ Real.exp (r * Y) / r) (Real.exp (r * X)) X :=
    fun X _ ↦ (((hasDerivAt_id' X).const_mul r).exp.div_const r).congr_deriv (by simp [hr])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
    (continuous_ii (continuous_exp_const_mul r) a b)]; ring

/-- Hyperbolic-sine closed form for `waveBPlus`. -/
theorem waveBPlus_eq_sinh {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) (Ξ σ : ℝ) :
    waveBPlus ν κ S Ξ σ = κ * muMinus ν κ S * muPlus ν κ S /
      (σ * muPlus ν κ S * Real.sinh (muMinus ν κ S * Ξ) +
        muMinus ν κ S * Real.sinh (muPlus ν κ S * Ξ)) := by
  have hm := muMinus_ne_zero hν hκ hS; have hp := muPlus_ne_zero hν hκ hS
  have hi₁ := continuous_ii (continuous_exp_const_mul (muMinus ν κ S)) (-Ξ) Ξ
  have hi₂ := continuous_ii (continuous_exp_const_mul (muPlus ν κ S)) (-Ξ) Ξ
  have hint : ∫ X in (-Ξ)..Ξ, (σ * Real.exp (muMinus ν κ S * X) + Real.exp (muPlus ν κ S * X)) =
      σ * (2 * Real.sinh (muMinus ν κ S * Ξ) / muMinus ν κ S) +
        2 * Real.sinh (muPlus ν κ S * Ξ) / muPlus ν κ S := by
    rw [intervalIntegral.integral_add (hi₁.const_mul σ) hi₂, intervalIntegral.integral_const_mul,
      integral_exp_const_mul _ hm (-Ξ) Ξ, integral_exp_const_mul _ hp (-Ξ) Ξ,
      Real.sinh_eq, Real.sinh_eq, mul_neg, mul_neg]; ring
  rw [waveBPlus_def, hint]
  set den := σ * muPlus ν κ S * Real.sinh (muMinus ν κ S * Ξ) +
    muMinus ν κ S * Real.sinh (muPlus ν κ S * Ξ)
  have hden_eq : σ * (2 * Real.sinh (muMinus ν κ S * Ξ) / muMinus ν κ S) +
      2 * Real.sinh (muPlus ν κ S * Ξ) / muPlus ν κ S = 2 * den / (muMinus ν κ S * muPlus ν κ S) :=
    by dsimp only [den]; field_simp
  rw [hden_eq]; by_cases h0 : den = 0 <;> [simp [h0]; field_simp]

private lemma coeffAMinus_factor {ν κ S : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (Ξ σ BPlus : ℝ) :
    coeffAMinus ν κ S Ξ (σ * BPlus) BPlus = (σ - sigmaLowerBound ν κ S Ξ) *
      (BPlus * (-tauPM ν κ S) * Real.exp (-muMinus ν κ S * Ξ) *
        (Real.exp (lambdaMinus ν S * Ξ) / (lambdaPlus ν S - lambdaMinus ν S))) := by
  have hlt := lambdaMinus_lt_lambdaPlus hν hS
  have h1 : lambdaMinus ν S - lambdaPlus ν S ≠ 0 := sub_ne_zero.mpr hlt.ne
  have h2 : lambdaPlus ν S - lambdaMinus ν S ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hPM := (tauPM_neg hν hS hκ₀ hκ₁).ne
  rw [coeffAMinus_def, sigmaLowerBound_def,
    show -(muPlus ν κ S - muMinus ν κ S) * Ξ = (-muPlus ν κ S * Ξ) - (-muMinus ν κ S * Ξ) by ring,
    Real.exp_sub]; field_simp; ring

private lemma coeffCPlus_factor {ν κ S : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (Ξ σ BPlus : ℝ) :
    coeffCPlus ν κ S Ξ (σ * BPlus) BPlus = (sigmaUpperBound ν κ S Ξ - σ) *
      (BPlus * (-tauMM ν κ S) * Real.exp (muMinus ν κ S * Ξ) *
        (Real.exp (-lambdaPlus ν S * Ξ) / (lambdaPlus ν S - lambdaMinus ν S))) := by
  have h2 : lambdaPlus ν S - lambdaMinus ν S ≠ 0 :=
    sub_ne_zero.mpr (lambdaMinus_lt_lambdaPlus hν hS).ne'
  have hMM := (tauMM_neg hν hS hκ₀ hκ₁).ne
  rw [coeffCPlus_def, sigmaUpperBound_def,
    show (muPlus ν κ S - muMinus ν κ S) * Ξ = (muPlus ν κ S * Ξ) - (muMinus ν κ S * Ξ) by ring,
    Real.exp_sub]; field_simp; ring

private lemma coeffAPlus_pos_of_nonpos {ν κ S : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (Ξ : ℝ) {σ BPlus : ℝ} (hσ : σ ≤ 0) (hB : 0 < BPlus) :
    0 < coeffAPlus ν κ S Ξ (σ * BPlus) BPlus := by
  rw [coeffAPlus_def]
  have hMM := tauMM_neg hν hS hκ₀ hκ₁; have hMP := tauMP_pos hν hS hκ₀ hκ₁
  have hden : 0 < Real.exp (lambdaPlus ν S * Ξ) / (lambdaPlus ν S - lambdaMinus ν S) :=
    div_pos (Real.exp_pos _) (sub_pos.mpr (lambdaMinus_lt_lambdaPlus hν hS))
  have h1 : 0 ≤ tauMM ν κ S * (σ * BPlus) * Real.exp (-muMinus ν κ S * Ξ) :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hMM.le (mul_nonpos_of_nonpos_of_nonneg hσ hB.le))
      (Real.exp_pos _).le
  have h2 : 0 < tauMP ν κ S * BPlus * Real.exp (-muPlus ν κ S * Ξ) := by positivity
  exact mul_pos (by linarith) hden

private lemma coeffCMinus_pos_of_lower {ν κ S Ξ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hΞ : 0 < Ξ) {σ BPlus : ℝ} (hσ : sigmaLowerBound ν κ S Ξ ≤ σ) (hB : 0 < BPlus) :
    0 < coeffCMinus ν κ S Ξ (σ * BPlus) BPlus := by
  rw [coeffCMinus_def]
  have hPM := tauPM_neg hν hS hκ₀ hκ₁; have hPP := tauPP_neg hν hS hκ₀ hκ₁
  have hmu : 0 < muPlus ν κ S - muMinus ν κ S := sub_pos.mpr (muMinus_lt_muPlus hν hκ₀.ne' hS)
  have hexp_lt : Real.exp (-(muPlus ν κ S - muMinus ν κ S) * Ξ) <
      Real.exp ((muPlus ν κ S - muMinus ν κ S) * Ξ) := Real.exp_lt_exp.mpr (by nlinarith)
  have hq : 0 < tauPP ν κ S / tauPM ν κ S := div_pos_of_neg_of_neg hPP hPM
  have hσ_strict : -(tauPP ν κ S / tauPM ν κ S) *
      Real.exp ((muPlus ν κ S - muMinus ν κ S) * Ξ) < σ := by
    rw [sigmaLowerBound_def] at hσ; nlinarith
  have hmul : tauPM ν κ S * σ < -tauPP ν κ S * Real.exp ((muPlus ν κ S - muMinus ν κ S) * Ξ) := by
    have h := mul_lt_mul_of_neg_left hσ_strict hPM; have hPM0 := hPM.ne
    rwa [show tauPM ν κ S * (-(tauPP ν κ S / tauPM ν κ S) *
      Real.exp ((muPlus ν κ S - muMinus ν κ S) * Ξ)) =
      -tauPP ν κ S * Real.exp ((muPlus ν κ S - muMinus ν κ S) * Ξ) by field_simp] at h
  have he : tauPM ν κ S * σ * Real.exp (muMinus ν κ S * Ξ) <
      -tauPP ν κ S * (Real.exp ((muPlus ν κ S - muMinus ν κ S) * Ξ) *
        Real.exp (muMinus ν κ S * Ξ)) :=
    by nlinarith [mul_lt_mul_of_pos_right hmul (Real.exp_pos (muMinus ν κ S * Ξ))]
  rw [← Real.exp_add,
    show (muPlus ν κ S - muMinus ν κ S) * Ξ + muMinus ν κ S * Ξ = muPlus ν κ S * Ξ by ring] at he
  exact mul_pos_of_neg_of_neg (by nlinarith)
    (div_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr (lambdaMinus_lt_lambdaPlus hν hS)))

private lemma coeffAMinus_nonneg_of_lower {ν κ S : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (Ξ : ℝ) {σ BPlus : ℝ} (hσ : sigmaLowerBound ν κ S Ξ ≤ σ) (hB : 0 < BPlus) :
    0 ≤ coeffAMinus ν κ S Ξ (σ * BPlus) BPlus := by
  rw [coeffAMinus_factor hν hκ₀ hκ₁ hS]; have hPM := neg_pos.mpr (tauPM_neg hν hS hκ₀ hκ₁)
  have hl := sub_pos.mpr (lambdaMinus_lt_lambdaPlus hν hS)
  exact mul_nonneg (sub_nonneg.mpr hσ) (by positivity)

private lemma coeffCPlus_nonneg_of_upper {ν κ S : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (Ξ : ℝ) {σ BPlus : ℝ} (hσ : σ ≤ sigmaUpperBound ν κ S Ξ) (hB : 0 < BPlus) :
    0 ≤ coeffCPlus ν κ S Ξ (σ * BPlus) BPlus := by
  rw [coeffCPlus_factor hν hκ₀ hκ₁ hS]; have hMM := neg_pos.mpr (tauMM_neg hν hS hκ₀ hκ₁)
  have hl := sub_pos.mpr (lambdaMinus_lt_lambdaPlus hν hS)
  exact mul_nonneg (sub_nonneg.mpr hσ) (by positivity)

private lemma waveDerivProfile_pos_of_mem_sigmaInterval {ν κ S Ξ σ BPlus : ℝ}
    (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ₁ : sigmaLowerBound ν κ S Ξ ≤ σ) (hσ₂ : σ ≤ sigmaUpperBound ν κ S Ξ)
    (hB : 0 < BPlus) (X : ℝ) : 0 < waveDerivProfile ν κ S Ξ (σ * BPlus) BPlus X := by
  have hAM := coeffAMinus_nonneg_of_lower hν hκ₀ hκ₁ hS Ξ hσ₁ hB
  have hCP := coeffCPlus_nonneg_of_upper hν hκ₀ hκ₁ hS Ξ hσ₂ hB
  have hCM := coeffCMinus_pos_of_lower hν hκ₀ hκ₁ hS hΞ hσ₁ hB
  have hright : ∀ Y, Ξ ≤ Y → 0 < waveDerivProfile ν κ S Ξ (σ * BPlus) BPlus Y := fun Y hY ↦
    (waveDerivProfile_of_le hν hS hΞ.le hY).symm ▸
      add_pos_of_pos_of_nonneg (mul_pos hCM (Real.exp_pos _)) (mul_nonneg hCP (Real.exp_pos _).le)
  rcases le_or_gt σ 0 with hσ_le | hσ_gt
  · have hAP := coeffAPlus_pos_of_nonpos hν hκ₀ hκ₁ hS Ξ hσ_le hB
    have hV_neg : ∀ Y ≤ -Ξ, 0 < waveDerivProfile ν κ S Ξ (σ * BPlus) BPlus Y := fun Y hY ↦
      (waveDerivProfile_of_le_neg hν hS hΞ.le hY).symm ▸
        add_pos_of_nonneg_of_pos (mul_nonneg hAM (Real.exp_pos _).le) (mul_pos hAP (Real.exp_pos _))
    rcases le_or_gt X (-Ξ) with h1 | h1
    · exact hV_neg X h1
    · rcases le_or_gt X Ξ with h2 | h2
      · have hmm := muMinus_lt_zero hν hκ₀.ne' hS; have hmp := muPlus_pos hν hκ₀.ne' hS
        have hle := add_le_add
          (mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (by nlinarith : muMinus ν κ S * X ≤
            muMinus ν κ S * (-Ξ))) (mul_nonpos_of_nonpos_of_nonneg hσ_le hB.le))
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith : muPlus ν κ S * (-Ξ) ≤
            muPlus ν κ S * X)) hB.le)
        rw [← waveDerivProfile_of_mem_Icc ⟨le_rfl, by linarith⟩,
          ← waveDerivProfile_of_mem_Icc ⟨h1.le, h2⟩] at hle
        exact (hV_neg (-Ξ) le_rfl).trans_le hle
      · exact hright X h2.le
  · have hB_pos : ∀ Y ∈ Set.Icc (-Ξ) Ξ,
        0 < waveDerivProfile ν κ S Ξ (σ * BPlus) BPlus Y := fun Y hY ↦
      (waveDerivProfile_of_mem_Icc hY).symm ▸ add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg hσ_gt.le hB.le) (Real.exp_pos _).le) (mul_pos hB (Real.exp_pos _))
    rcases le_or_gt X (-Ξ) with h1 | h1
    · by_cases hAP : 0 ≤ coeffAPlus ν κ S Ξ (σ * BPlus) BPlus
      · rw [waveDerivProfile_of_le_neg hν hS hΞ.le h1, coeffAMinus_factor hν hκ₀ hκ₁ hS]
        have hlo := (sigmaLowerBound_lt_zero hν hκ₀ hκ₁ hS Ξ).trans hσ_gt
        have hPM := neg_pos.mpr (tauPM_neg hν hS hκ₀ hκ₁)
        have hl := sub_pos.mpr (lambdaMinus_lt_lambdaPlus hν hS)
        have hAMs : 0 < (σ - sigmaLowerBound ν κ S Ξ) * (BPlus * (-tauPM ν κ S) *
            Real.exp (-muMinus ν κ S * Ξ) * (Real.exp (lambdaMinus ν S * Ξ) /
              (lambdaPlus ν S - lambdaMinus ν S))) := mul_pos (sub_pos.mpr hlo) (by positivity)
        exact add_pos_of_pos_of_nonneg
          (mul_pos hAMs (Real.exp_pos _)) (mul_nonneg hAP (Real.exp_pos _).le)
      · have hlm := lambdaMinus_lt_zero hν hS; have hlp := lambdaPlus_pos hν hS
        have hle := add_le_add
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith : lambdaMinus ν S * (-Ξ) ≤
            lambdaMinus ν S * X)) hAM)
          (mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (by nlinarith : lambdaPlus ν S * X ≤
            lambdaPlus ν S * (-Ξ))) (not_le.mp hAP).le)
        rw [coeffA_eval_neg_Xi hν hS, ← waveDerivProfile_of_mem_Icc ⟨le_rfl, by linarith⟩,
          ← waveDerivProfile_of_le_neg hν hS hΞ.le h1] at hle
        exact (hB_pos (-Ξ) ⟨le_rfl, by linarith⟩).trans_le hle
    · rcases le_or_gt X Ξ with h2 | h2
      · exact hB_pos X ⟨h1.le, h2⟩
      · exact hright X h2.le

/-- Strict positivity of `waveBPlus` on the admissible $\sigma$-interval. -/
theorem waveBPlus_pos {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S)
    (hΞ : 0 < Ξ) (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    0 < waveBPlus ν κ S Ξ σ := by
  rw [waveBPlus_def]
  have hcont : Continuous fun X : ℝ ↦
      σ * Real.exp (muMinus ν κ S * X) + Real.exp (muPlus ν κ S * X) :=
    (continuous_const.mul (continuous_exp_const_mul _)).add (continuous_exp_const_mul _)
  have hpos : ∀ X ∈ Set.Icc (-Ξ) Ξ,
      0 < σ * Real.exp (muMinus ν κ S * X) + Real.exp (muPlus ν κ S * X) := fun X hX ↦ by
    have h := waveDerivProfile_pos_of_mem_sigmaInterval hν hκ₀ hκ₁ hS hΞ hσ.1 hσ.2 zero_lt_one X
    rwa [waveDerivProfile_of_mem_Icc hX, mul_one, one_mul] at h
  exact div_pos (by linarith) (intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuous_ii hcont (-Ξ) Ξ) (fun X hX ↦ hpos X (Ioo_subset_Icc_self hX)) (by linarith))

/-- Canonical traveling-wave derivative profile $V_{\nu,\kappa,S,\Xi,\sigma}$. -/
noncomputable def travelingWaveDeriv (ν κ S Ξ σ : ℝ) : ℝ → ℝ :=
  waveDerivProfile ν κ S Ξ (σ * waveBPlus ν κ S Ξ σ) (waveBPlus ν κ S Ξ σ)

/-- Canonical primitive traveling-wave profile $U_{\nu,\kappa,S,\Xi,\sigma}$. -/
noncomputable def travelingWaveProfile (ν κ S Ξ σ : ℝ) : ℝ → ℝ :=
  waveProfileOfDeriv κ Ξ (travelingWaveDeriv ν κ S Ξ σ)

theorem travelingWaveDeriv_def (ν κ S Ξ σ : ℝ) : travelingWaveDeriv ν κ S Ξ σ =
    waveDerivProfile ν κ S Ξ (σ * waveBPlus ν κ S Ξ σ) (waveBPlus ν κ S Ξ σ) := rfl

theorem travelingWaveProfile_def (ν κ S Ξ σ : ℝ) : travelingWaveProfile ν κ S Ξ σ =
    waveProfileOfDeriv κ Ξ (travelingWaveDeriv ν κ S Ξ σ) := rfl

/-- Every `travelingWaveDeriv` solves the continuous distributional ODE. -/
theorem isTravelingWaveDerivSol_travelingWaveDeriv {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0)
    (hS : 0 < S) (hΞ : 0 < Ξ) : IsTravelingWaveDerivSol ν κ S Ξ (travelingWaveDeriv ν κ S Ξ σ) :=
  travelingWaveDeriv_def ν κ S Ξ σ ▸ isTravelingWaveDerivSol_waveDerivProfile hν hκ hS hΞ _ _

/-- Strict positivity of `travelingWaveDeriv` on $\mathbb{R}$. -/
theorem travelingWaveDeriv_pos {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) (X : ℝ) :
    0 < travelingWaveDeriv ν κ S Ξ σ X :=
  travelingWaveDeriv_def ν κ S Ξ σ ▸ waveDerivProfile_pos_of_mem_sigmaInterval hν hκ₀ hκ₁ hS hΞ
    hσ.1 hσ.2 (waveBPlus_pos hν hκ₀ hκ₁ hS hΞ hσ) X

/-- `travelingWaveDeriv` satisfies `\label{TWConstr2}` on the admissible $\sigma$-interval. -/
theorem satisfiesDerivConstraints_travelingWaveDeriv {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    SatisfiesDerivConstraints κ Ξ (travelingWaveDeriv ν κ S Ξ σ) := by
  refine ⟨(isTravelingWaveDerivSol_travelingWaveDeriv hν hκ₀.ne' hS hΞ).1.intervalIntegrable
      (-Ξ) Ξ, fun X ↦ (travelingWaveDeriv_pos hν hκ₀ hκ₁ hS hΞ hσ X).le, ?_⟩
  have hB := waveBPlus_pos hν hκ₀ hκ₁ hS hΞ hσ
  have hint : ∫ X in (-Ξ)..Ξ, travelingWaveDeriv ν κ S Ξ σ X = waveBPlus ν κ S Ξ σ *
      ∫ X in (-Ξ)..Ξ, (σ * Real.exp (muMinus ν κ S * X) + Real.exp (muPlus ν κ S * X)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun X hX ↦ ?_
    rw [Set.uIcc_of_le (by linarith : -Ξ ≤ Ξ)] at hX
    rw [travelingWaveDeriv_def, waveDerivProfile_of_mem_Icc hX]; ring
  rw [hint, waveBPlus_def]
  have hI0 :
      ∫ X in (-Ξ)..Ξ, (σ * Real.exp (muMinus ν κ S * X) + Real.exp (muPlus ν κ S * X)) ≠ 0 :=
    fun h0 ↦ by rw [waveBPlus_def, h0, div_zero] at hB; exact lt_irrefl 0 hB
  exact div_mul_cancel₀ _ hI0

/-- Nonnegativity of $A_-$ for `travelingWaveDeriv`. -/
theorem coeffAMinus_travelingWave_nonneg {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    0 ≤ coeffAMinus ν κ S Ξ (σ * waveBPlus ν κ S Ξ σ) (waveBPlus ν κ S Ξ σ) :=
  coeffAMinus_nonneg_of_lower hν hκ₀ hκ₁ hS Ξ hσ.1 (waveBPlus_pos hν hκ₀ hκ₁ hS hΞ hσ)

/-- Nonnegativity of $C_+$ for `travelingWaveDeriv`. -/
theorem coeffCPlus_travelingWave_nonneg {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    0 ≤ coeffCPlus ν κ S Ξ (σ * waveBPlus ν κ S Ξ σ) (waveBPlus ν κ S Ξ σ) :=
  coeffCPlus_nonneg_of_upper hν hκ₀ hκ₁ hS Ξ hσ.2 (waveBPlus_pos hν hκ₀ hκ₁ hS hΞ hσ)

/-- Strict positivity of $C_-$ for `travelingWaveDeriv`. -/
theorem coeffCMinus_travelingWave_pos {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    0 < coeffCMinus ν κ S Ξ (σ * waveBPlus ν κ S Ξ σ) (waveBPlus ν κ S Ξ σ) :=
  coeffCMinus_pos_of_lower hν hκ₀ hκ₁ hS hΞ hσ.1 (waveBPlus_pos hν hκ₀ hκ₁ hS hΞ hσ)

/-- Strict monotonicity of `travelingWaveProfile`. -/
theorem strictMono_travelingWaveProfile {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    StrictMono (travelingWaveProfile ν κ S Ξ σ) :=
  travelingWaveProfile_def ν κ S Ξ σ ▸ strictMono_waveProfileOfDeriv
    (isTravelingWaveDerivSol_travelingWaveDeriv hν hκ₀.ne' hS hΞ).1
    (travelingWaveDeriv_pos hν hκ₀ hκ₁ hS hΞ hσ)

/-- Boundary value `travelingWaveProfile ν κ S Ξ σ (-Ξ) = -κ`. -/
theorem travelingWaveProfile_eval_neg_Xi (ν κ S Ξ σ : ℝ) :
    travelingWaveProfile ν κ S Ξ σ (-Ξ) = -κ := by
  rw [travelingWaveProfile_def, waveProfileOfDeriv_eval_neg_Xi]

/-- Boundary value `travelingWaveProfile ν κ S Ξ σ Ξ = κ` on the admissible $\sigma$-interval. -/
theorem travelingWaveProfile_eval_pos_Xi {ν κ S Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ)) :
    travelingWaveProfile ν κ S Ξ σ Ξ = κ :=
  travelingWaveProfile_def ν κ S Ξ σ ▸ waveProfileOfDeriv_eval_pos_Xi
    (satisfiesDerivConstraints_travelingWaveDeriv hν hκ₀ hκ₁ hS hΞ hσ).2.2

/-- Uniqueness companion for `\label{ThmEx1}`: any solution matching `\label{ForBM}` equals
`travelingWaveDeriv ν κ S Ξ σ`, is strictly positive, and satisfies `\label{NessSigns}`. -/
theorem travelingWaveDeriv_unique_of_mem_sigmaInterval {ν κ S Ξ σ : ℝ}
    (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ₁ : -(tauPP ν κ S / tauPM ν κ S) * Real.exp (-(muPlus ν κ S - muMinus ν κ S) * Ξ) ≤ σ)
    (hσ₂ : σ ≤ -(tauMP ν κ S / tauMM ν κ S) * Real.exp ((muPlus ν κ S - muMinus ν κ S) * Ξ))
    {V : ℝ → ℝ} (hSol : IsTravelingWaveDerivSol ν κ S Ξ V) (hCon : SatisfiesDerivConstraints κ Ξ V)
    (hB : ∃ BPlus : ℝ, 0 < BPlus ∧ ∀ X ∈ Set.Icc (-Ξ) Ξ,
      V X = (σ * BPlus) * Real.exp (muMinus ν κ S * X) + BPlus * Real.exp (muPlus ν κ S * X)) :
    V = travelingWaveDeriv ν κ S Ξ σ ∧ (∀ X : ℝ, 0 < V X) ∧
      0 ≤ coeffAMinus ν κ S Ξ (σ * waveBPlus ν κ S Ξ σ) (waveBPlus ν κ S Ξ σ) ∧
      0 ≤ coeffCPlus ν κ S Ξ (σ * waveBPlus ν κ S Ξ σ) (waveBPlus ν κ S Ξ σ) := by
  have hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ) := ⟨hσ₁, hσ₂⟩
  obtain ⟨b₁, b₂, hVb⟩ :=
    (isTravelingWaveDerivSol_iff_exists_waveDerivProfile hν hκ₀.ne' hS hΞ V).mp hSol
  obtain ⟨BPlus, _, hV_Icc⟩ := hB
  obtain ⟨hb₁, hb₂⟩ := waveDerivProfile_injective hν hκ₀.ne' hS hΞ (b₁' := σ * BPlus)
    (b₂' := BPlus) fun X hX ↦ by rw [← hVb, hV_Icc X hX, waveDerivProfile_of_mem_Icc hX]
  have hInt : 2 * κ = BPlus *
      ∫ X in (-Ξ)..Ξ, (σ * Real.exp (muMinus ν κ S * X) + Real.exp (muPlus ν κ S * X)) := by
    rw [← hCon.2.2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun X hX ↦ ?_
    rw [Set.uIcc_of_le (by linarith : -Ξ ≤ Ξ)] at hX; rw [hV_Icc X hX]; ring
  have hI_ne :
      ∫ X in (-Ξ)..Ξ, (σ * Real.exp (muMinus ν κ S * X) + Real.exp (muPlus ν κ S * X)) ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hInt; linarith
  have hV_eq : V = travelingWaveDeriv ν κ S Ξ σ := by
    rw [hVb, hb₁, hb₂, show BPlus = waveBPlus ν κ S Ξ σ from
      by rw [waveBPlus_def, hInt, mul_div_cancel_right₀ _ hI_ne], travelingWaveDeriv_def]
  exact ⟨hV_eq, fun X ↦ hV_eq ▸ travelingWaveDeriv_pos hν hκ₀ hκ₁ hS hΞ hσ X,
    coeffAMinus_travelingWave_nonneg hν hκ₀ hκ₁ hS hΞ hσ,
    coeffCPlus_travelingWave_nonneg hν hκ₀ hκ₁ hS hΞ hσ⟩

/-- **Existence and uniqueness of monotone traveling waves (`\label{ThmEx1}` part 1)**: for every
admissible $\sigma \in [\sigma_-, \sigma_+]$, there is a unique continuous distributional solution
to `\label{TWODE2}` satisfying `\label{TWConstr2}` and `\label{ForBM}`. -/
theorem existsUnique_travelingWaveDeriv_of_mem_sigmaInterval {ν κ S Ξ σ : ℝ}
    (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ)
    (hσ₁ : -(tauPP ν κ S / tauPM ν κ S) * Real.exp (-(muPlus ν κ S - muMinus ν κ S) * Ξ) ≤ σ)
    (hσ₂ : σ ≤ -(tauMP ν κ S / tauMM ν κ S) * Real.exp ((muPlus ν κ S - muMinus ν κ S) * Ξ)) :
    ∃! V : ℝ → ℝ, IsTravelingWaveDerivSol ν κ S Ξ V ∧ SatisfiesDerivConstraints κ Ξ V ∧
      ∃ BPlus : ℝ, 0 < BPlus ∧ ∀ X ∈ Set.Icc (-Ξ) Ξ,
        V X = (σ * BPlus) * Real.exp (muMinus ν κ S * X) + BPlus * Real.exp (muPlus ν κ S * X) := by
  have hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ) := ⟨hσ₁, hσ₂⟩
  refine ⟨travelingWaveDeriv ν κ S Ξ σ,
    ⟨isTravelingWaveDerivSol_travelingWaveDeriv hν hκ₀.ne' hS hΞ,
      satisfiesDerivConstraints_travelingWaveDeriv hν hκ₀ hκ₁ hS hΞ hσ,
      waveBPlus ν κ S Ξ σ, waveBPlus_pos hν hκ₀ hκ₁ hS hΞ hσ, fun X hX ↦ by
        rw [travelingWaveDeriv_def, waveDerivProfile_of_mem_Icc hX]⟩, fun V ⟨hS', hC', hB⟩ ↦
    (travelingWaveDeriv_unique_of_mem_sigmaInterval hν hκ₀ hκ₁ hS hΞ hσ₁ hσ₂ hS' hC' hB).1⟩

/-- Injectivity of `travelingWaveDeriv ν κ S Ξ` with respect to $\sigma$. -/
theorem travelingWaveDeriv_injective_sigma {ν κ S Ξ : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S)
    (hΞ : 0 < Ξ) : Function.Injective (travelingWaveDeriv ν κ S Ξ) := by
  intro σ₁ σ₂ hEq
  obtain ⟨hB₁, hB₂⟩ := waveDerivProfile_injective hν hκ hS hΞ fun X _ ↦ congrFun hEq X
  by_cases h0 : waveBPlus ν κ S Ξ σ₁ = 0
  · have h0' : waveBPlus ν κ S Ξ σ₂ = 0 := hB₂.symm.trans h0
    have hi_split : ∀ σ, waveBPlus ν κ S Ξ σ = 0 → σ * (∫ X in (-Ξ)..Ξ,
        Real.exp (muMinus ν κ S * X)) + ∫ X in (-Ξ)..Ξ, Real.exp (muPlus ν κ S * X) = 0 :=
      fun σ hB ↦ by
        rw [waveBPlus_def, div_eq_zero_iff] at hB
        have hI := hB.resolve_left (mul_ne_zero two_ne_zero hκ)
        rwa [intervalIntegral.integral_add
          ((continuous_ii (continuous_exp_const_mul _) (-Ξ) Ξ).const_mul σ)
          (continuous_ii (continuous_exp_const_mul _) (-Ξ) Ξ),
          intervalIntegral.integral_const_mul] at hI
    have him : 0 < ∫ X in (-Ξ)..Ξ, Real.exp (muMinus ν κ S * X) :=
      intervalIntegral.intervalIntegral_pos_of_pos
        (continuous_ii (continuous_exp_const_mul _) (-Ξ) Ξ) (fun X ↦ Real.exp_pos _) (by linarith)
    have h1 := hi_split σ₁ h0; have h2 := hi_split σ₂ h0'
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      (σ₁ - σ₂) * (∫ X in (-Ξ)..Ξ, Real.exp (muMinus ν κ S * X)) = 0)).resolve_right him.ne')
  · rw [← hB₂] at hB₁; exact mul_right_cancel₀ h0 hB₁

private lemma coeffAMinus_nonneg_of_nonneg_left {ν κ S Ξ BMinus BPlus : ℝ}
    (hν : 0 < ν) (hS : 0 < S) (hΞ : 0 ≤ Ξ)
    (hnn : ∀ X, 0 ≤ waveDerivProfile ν κ S Ξ BMinus BPlus X) :
    0 ≤ coeffAMinus ν κ S Ξ BMinus BPlus := by
  have hle : ∀ᶠ X in atBot, 0 ≤ coeffAMinus ν κ S Ξ BMinus BPlus +
      coeffAPlus ν κ S Ξ BMinus BPlus * Real.exp ((lambdaPlus ν S - lambdaMinus ν S) * X) := by
    filter_upwards [eventually_le_atBot (-Ξ)] with X hX
    have h1 := mul_nonneg (Real.exp_pos (-lambdaMinus ν S * X)).le (hnn X)
    rw [waveDerivProfile_of_le_neg hν hS hΞ hX, mul_add] at h1
    have hc : Real.exp (-lambdaMinus ν S * X) *
        (coeffAMinus ν κ S Ξ BMinus BPlus * Real.exp (lambdaMinus ν S * X)) =
        coeffAMinus ν κ S Ξ BMinus BPlus := by
      rw [mul_left_comm, ← Real.exp_add,
        show -lambdaMinus ν S * X + lambdaMinus ν S * X = 0 by ring, Real.exp_zero, mul_one]
    have hd : Real.exp (-lambdaMinus ν S * X) *
        (coeffAPlus ν κ S Ξ BMinus BPlus * Real.exp (lambdaPlus ν S * X)) =
        coeffAPlus ν κ S Ξ BMinus BPlus * Real.exp ((lambdaPlus ν S - lambdaMinus ν S) * X) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    linarith
  exact ge_of_tendsto (by simpa using tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atBot (sub_pos.mpr (lambdaMinus_lt_lambdaPlus hν hS))
      tendsto_id)).const_mul (coeffAPlus ν κ S Ξ BMinus BPlus))) hle

private lemma coeffCPlus_nonneg_of_nonneg_right {ν κ S Ξ BMinus BPlus : ℝ}
    (hν : 0 < ν) (hS : 0 < S) (hΞ : 0 ≤ Ξ)
    (hnn : ∀ X, 0 ≤ waveDerivProfile ν κ S Ξ BMinus BPlus X) :
    0 ≤ coeffCPlus ν κ S Ξ BMinus BPlus := by
  have hle : ∀ᶠ X in atTop, 0 ≤ coeffCMinus ν κ S Ξ BMinus BPlus *
      Real.exp ((lambdaMinus ν S - lambdaPlus ν S) * X) + coeffCPlus ν κ S Ξ BMinus BPlus := by
    filter_upwards [eventually_ge_atTop Ξ] with X hX
    have h1 := mul_nonneg (Real.exp_pos (-lambdaPlus ν S * X)).le (hnn X)
    rw [waveDerivProfile_of_le hν hS hΞ hX, mul_add] at h1
    have hd : Real.exp (-lambdaPlus ν S * X) *
        (coeffCMinus ν κ S Ξ BMinus BPlus * Real.exp (lambdaMinus ν S * X)) =
        coeffCMinus ν κ S Ξ BMinus BPlus * Real.exp ((lambdaMinus ν S - lambdaPlus ν S) * X) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hc : Real.exp (-lambdaPlus ν S * X) *
        (coeffCPlus ν κ S Ξ BMinus BPlus * Real.exp (lambdaPlus ν S * X)) =
        coeffCPlus ν κ S Ξ BMinus BPlus := by
      rw [mul_left_comm, ← Real.exp_add,
        show -lambdaPlus ν S * X + lambdaPlus ν S * X = 0 by ring, Real.exp_zero, mul_one]
    linarith
  exact ge_of_tendsto (by simpa using ((Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (sub_neg.mpr (lambdaMinus_lt_lambdaPlus hν hS))
      tendsto_id)).const_mul (coeffCMinus ν κ S Ξ BMinus BPlus)).add tendsto_const_nhds) hle

/-- **Exhaustiveness of the two-parameter family (`\label{ThmEx1}` part 2)**: $V$ solves
`\label{TWODE2}` + `\label{TWConstr2}` iff
$V = \mathrm{travelingWaveDeriv}\,\nu\,\kappa\,S\,\Xi\,\sigma$
for some $\sigma \in [\sigma_-, \sigma_+]$. -/
theorem isTravelingWaveDerivSol_and_constraints_iff {ν κ S Ξ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ) (V : ℝ → ℝ) :
    (IsTravelingWaveDerivSol ν κ S Ξ V ∧ SatisfiesDerivConstraints κ Ξ V) ↔
      ∃ σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ),
        V = travelingWaveDeriv ν κ S Ξ σ := by
  refine ⟨fun ⟨hSol, hCon⟩ ↦ ?_, fun ⟨σ, hσ, hV⟩ ↦ hV ▸
    ⟨isTravelingWaveDerivSol_travelingWaveDeriv hν hκ₀.ne' hS hΞ,
      satisfiesDerivConstraints_travelingWaveDeriv hν hκ₀ hκ₁ hS hΞ hσ⟩⟩
  obtain ⟨BMinus, BPlus, hVb⟩ :=
    (isTravelingWaveDerivSol_iff_exists_waveDerivProfile hν hκ₀.ne' hS hΞ V).mp hSol
  have hnn : ∀ X, 0 ≤ waveDerivProfile ν κ S Ξ BMinus BPlus X := fun X ↦ hVb ▸ hCon.2.1 X
  have hAM := coeffAMinus_nonneg_of_nonneg_left hν hS hΞ.le hnn
  have hCP := coeffCPlus_nonneg_of_nonneg_right hν hS hΞ.le hnn
  have hne : BMinus ≠ 0 ∨ BPlus ≠ 0 := by
    by_contra hboth; push Not at hboth
    have h0 : ∫ X in (-Ξ)..Ξ, V X = 0 := by
      have hc : ∫ X in (-Ξ)..Ξ, V X = ∫ _ in (-Ξ)..Ξ, (0 : ℝ) :=
        intervalIntegral.integral_congr fun X hX ↦ by
          rw [Set.uIcc_of_le (by linarith : -Ξ ≤ Ξ)] at hX
          rw [hVb, waveDerivProfile_of_mem_Icc hX, hboth.1, hboth.2, zero_mul, zero_mul, add_zero]
      rw [hc, intervalIntegral.integral_zero]
    linarith [hCon.2.2]
  have hMM := tauMM_neg hν hS hκ₀ hκ₁; have hMP := tauMP_pos hν hS hκ₀ hκ₁
  have hPM := tauPM_neg hν hS hκ₀ hκ₁; have hPP := tauPP_neg hν hS hκ₀ hκ₁
  have hB_pos : 0 < BPlus := by
    by_contra hBp; push Not at hBp
    rcases le_or_gt 0 BMinus with hBm | hBm
    · have hC_num : 0 ≤ tauMM ν κ S * BMinus * Real.exp (muMinus ν κ S * Ξ) +
          tauMP ν κ S * BPlus * Real.exp (muPlus ν κ S * Ξ) := by
        rw [coeffCPlus_def] at hCP
        exact nonneg_of_mul_nonneg_left hCP
          (div_pos (Real.exp_pos _) (sub_pos.mpr (lambdaMinus_lt_lambdaPlus hν hS)))
      have h1 : tauMM ν κ S * BMinus * Real.exp (muMinus ν κ S * Ξ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hMM.le hBm)
          (Real.exp_pos _).le
      have h2 : tauMP ν κ S * BPlus * Real.exp (muPlus ν κ S * Ξ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hMP.le hBp)
          (Real.exp_pos _).le
      have hBm0 : BMinus = 0 := ((mul_eq_zero.mp (by linarith :
        tauMM ν κ S * BMinus * Real.exp (muMinus ν κ S * Ξ) = 0)).resolve_right
        (Real.exp_ne_zero _) |> mul_eq_zero.mp).resolve_left hMM.ne
      have hBp0 : BPlus = 0 := ((mul_eq_zero.mp (by linarith :
        tauMP ν κ S * BPlus * Real.exp (muPlus ν κ S * Ξ) = 0)).resolve_right
        (Real.exp_ne_zero _) |> mul_eq_zero.mp).resolve_left hMP.ne'
      exact hne.elim (fun h ↦ h hBm0) (fun h ↦ h hBp0)
    · have hA_num : tauPM ν κ S * BMinus * Real.exp (-muMinus ν κ S * Ξ) +
          tauPP ν κ S * BPlus * Real.exp (-muPlus ν κ S * Ξ) ≤ 0 := by
        rw [coeffAMinus_def] at hAM
        exact nonpos_of_mul_nonneg_left hAM
          (div_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr (lambdaMinus_lt_lambdaPlus hν hS)))
      have h1 : 0 < tauPM ν κ S * BMinus * Real.exp (-muMinus ν κ S * Ξ) :=
        mul_pos (mul_pos_of_neg_of_neg hPM hBm) (Real.exp_pos _)
      have h2 : 0 ≤ tauPP ν κ S * BPlus * Real.exp (-muPlus ν κ S * Ξ) :=
        mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hPP.le hBp) (Real.exp_pos _).le
      linarith
  set σ := BMinus / BPlus
  have hBm_eq : BMinus = σ * BPlus := (div_mul_cancel₀ BMinus hB_pos.ne').symm
  rw [hBm_eq] at hAM hCP hVb
  have hPM' := neg_pos.mpr hPM; have hMM' := neg_pos.mpr hMM
  have hl := sub_pos.mpr (lambdaMinus_lt_lambdaPlus hν hS)
  have hσ₁ : sigmaLowerBound ν κ S Ξ ≤ σ := by
    rw [coeffAMinus_factor hν hκ₀ hκ₁ hS] at hAM
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hAM (by positivity))
  have hσ₂ : σ ≤ sigmaUpperBound ν κ S Ξ := by
    rw [coeffCPlus_factor hν hκ₀ hκ₁ hS] at hCP
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hCP (by positivity))
  exact ⟨σ, ⟨hσ₁, hσ₂⟩, (travelingWaveDeriv_unique_of_mem_sigmaInterval hν hκ₀ hκ₁ hS hΞ hσ₁ hσ₂
    hSol hCon ⟨BPlus, hB_pos, fun X hX ↦ by rw [hVb, waveDerivProfile_of_mem_Icc hX]⟩).1⟩

/-- Unique parameterization by $\sigma \in [\sigma_-, \sigma_+]$ for solutions to
`\label{TWODE2}` + `\label{TWConstr2}`. -/
theorem existsUnique_sigma_of_isTravelingWaveDerivSol_and_constraints {ν κ S Ξ : ℝ}
    (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hΞ : 0 < Ξ) {V : ℝ → ℝ}
    (hSol : IsTravelingWaveDerivSol ν κ S Ξ V) (hCon : SatisfiesDerivConstraints κ Ξ V) :
    ∃! σ : ℝ, σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ) ∧
      V = travelingWaveDeriv ν κ S Ξ σ := by
  obtain ⟨σ, hσ, hV⟩ :=
    (isTravelingWaveDerivSol_and_constraints_iff hν hκ₀ hκ₁ hS hΞ V).mp ⟨hSol, hCon⟩
  exact ⟨σ, ⟨hσ, hV⟩, fun σ' ⟨_, hV'⟩ ↦
    travelingWaveDeriv_injective_sigma hν hκ₀.ne' hS hΞ (hV'.symm.trans hV)⟩

/-! ### 3. Subfamily of Relevant Traveling Waves -/

/-- Modified spinodal amplitude $D_- := B_- \exp(-\mu_- \Xi)$. -/
noncomputable def coeffDMinus (ν κ S η : ℝ) : ℝ :=
  tauPP ν κ S / (tauPP ν κ S - tauPM ν κ S) * η

/-- Modified spinodal amplitude $D_+ := B_+ \exp(-\mu_+ \Xi)$. -/
noncomputable def coeffDPlus (ν κ S η : ℝ) : ℝ :=
  tauPM ν κ S / (tauPM ν κ S - tauPP ν κ S) * η

theorem coeffDMinus_def (ν κ S η : ℝ) :
    coeffDMinus ν κ S η = tauPP ν κ S / (tauPP ν κ S - tauPM ν κ S) * η := rfl

theorem coeffDPlus_def (ν κ S η : ℝ) :
    coeffDPlus ν κ S η = tauPM ν κ S / (tauPM ν κ S - tauPP ν κ S) * η := rfl

/-- Strict negativity $D_- < 0$. -/
theorem coeffDMinus_lt_zero {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : coeffDMinus ν κ S η < 0 :=
  coeffDMinus_def ν κ S η ▸ mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (tauPP_neg hν hS hκ₀ hκ₁) (tauPP_sub_tauPM_pos hν hκ₀.ne' hS)) hη

/-- Strict positivity $0 < D_+$. -/
theorem coeffDPlus_pos {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : 0 < coeffDPlus ν κ S η :=
  coeffDPlus_def ν κ S η ▸ mul_pos (div_pos_of_neg_of_neg (tauPM_neg hν hS hκ₀ hκ₁)
    (by linarith [tauPP_sub_tauPM_pos hν hκ₀.ne' hS])) hη

/-- Normalization $D_- + D_+ = \eta$. -/
theorem coeffDMinus_add_coeffDPlus {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) (η : ℝ) :
    coeffDMinus ν κ S η + coeffDPlus ν κ S η = η := by
  rw [coeffDMinus_def, coeffDPlus_def]
  have hdiff : tauPP ν κ S - tauPM ν κ S ≠ 0 := (tauPP_sub_tauPM_pos hν hκ hS).ne'
  have hdiff' : tauPM ν κ S - tauPP ν κ S ≠ 0 := fun h ↦ hdiff (by linarith)
  field_simp; ring

/-- Matching orthogonality $\tau_{+-} D_- + \tau_{++} D_+ = 0$ forcing $A_- = 0$. -/
theorem tauPM_mul_coeffDMinus_add_tauPP_mul_coeffDPlus {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0)
    (hS : 0 < S) (η : ℝ) :
    tauPM ν κ S * coeffDMinus ν κ S η + tauPP ν κ S * coeffDPlus ν κ S η = 0 := by
  rw [coeffDMinus_def, coeffDPlus_def]
  have hdiff : tauPP ν κ S - tauPM ν κ S ≠ 0 := (tauPP_sub_tauPM_pos hν hκ hS).ne'
  have hdiff' : tauPM ν κ S - tauPP ν κ S ≠ 0 := fun h ↦ hdiff (by linarith)
  field_simp; ring

/-- Interface mass function $g(\Xi) = D_- \int_0^{2\Xi} \exp(\mu_- Y)\,\mathrm{d}Y +
D_+ \int_0^{2\Xi} \exp(\mu_+ Y)\,\mathrm{d}Y$. -/
noncomputable def interfaceIntegralFun (ν κ S η Ξ : ℝ) : ℝ :=
  coeffDMinus ν κ S η * (∫ Y in (0 : ℝ)..(2 * Ξ), Real.exp (muMinus ν κ S * Y)) +
    coeffDPlus ν κ S η * (∫ Y in (0 : ℝ)..(2 * Ξ), Real.exp (muPlus ν κ S * Y))

theorem interfaceIntegralFun_def (ν κ S η Ξ : ℝ) : interfaceIntegralFun ν κ S η Ξ =
    coeffDMinus ν κ S η * (∫ Y in (0 : ℝ)..(2 * Ξ), Real.exp (muMinus ν κ S * Y)) +
      coeffDPlus ν κ S η * (∫ Y in (0 : ℝ)..(2 * Ξ), Real.exp (muPlus ν κ S * Y)) := rfl

/-- Closed exponential form of `interfaceIntegralFun`. -/
theorem interfaceIntegralFun_eq_exp {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S)
    (η Ξ : ℝ) : interfaceIntegralFun ν κ S η Ξ =
      coeffDMinus ν κ S η * ((Real.exp (2 * muMinus ν κ S * Ξ) - 1) / muMinus ν κ S) +
        coeffDPlus ν κ S η * ((Real.exp (2 * muPlus ν κ S * Ξ) - 1) / muPlus ν κ S) := by
  rw [interfaceIntegralFun_def, integral_exp_const_mul _ (muMinus_ne_zero hν hκ hS) 0 (2 * Ξ),
    integral_exp_const_mul _ (muPlus_ne_zero hν hκ hS) 0 (2 * Ξ)]
  simp only [mul_zero, Real.exp_zero, show ∀ r : ℝ, r * (2 * Ξ) = 2 * r * Ξ by intro; ring]

/-- Zero normalization $g(0) = 0$ for `interfaceIntegralFun`. -/
theorem interfaceIntegralFun_zero (ν κ S η : ℝ) : interfaceIntegralFun ν κ S η 0 = 0 := by
  simp [interfaceIntegralFun_def]

/-- Derivative of `interfaceIntegralFun` with respect to $\Xi$. -/
theorem hasDerivAt_interfaceIntegralFun {ν κ S : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S)
    (η Ξ : ℝ) : HasDerivAt (interfaceIntegralFun ν κ S η)
      (2 * (coeffDMinus ν κ S η * Real.exp (2 * muMinus ν κ S * Ξ) +
        coeffDPlus ν κ S η * Real.exp (2 * muPlus ν κ S * Ξ))) Ξ := by
  have hm := muMinus_ne_zero hν hκ hS; have hp := muPlus_ne_zero hν hκ hS
  rw [show interfaceIntegralFun ν κ S η = fun x ↦
      coeffDMinus ν κ S η * ((Real.exp (2 * muMinus ν κ S * x) - 1) / muMinus ν κ S) +
        coeffDPlus ν κ S η * ((Real.exp (2 * muPlus ν κ S * x) - 1) / muPlus ν κ S) from
    funext fun x ↦ interfaceIntegralFun_eq_exp hν hκ hS η x]
  have hd_term : ∀ r : ℝ, r ≠ 0 →
      HasDerivAt (fun x ↦ (Real.exp (2 * r * x) - 1) / r) (2 * Real.exp (2 * r * Ξ)) Ξ :=
    fun r hr ↦ ((((hasDerivAt_id' Ξ).const_mul (2 * r)).exp.sub_const 1).div_const r).congr_deriv
      (by field_simp)
  exact (((hd_term _ hm).const_mul _).add ((hd_term _ hp).const_mul _)).congr_deriv (by ring)

/-- Strict monotonicity of `interfaceIntegralFun` on $[0, +\infty)$. -/
theorem strictMonoOn_interfaceIntegralFun {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : StrictMonoOn (interfaceIntegralFun ν κ S η) (Set.Ici 0) := by
  have hd := hasDerivAt_interfaceIntegralFun hν hκ₀.ne' hS η
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun Ξ ↦ (hd Ξ).continuousAt).continuousOn fun Ξ hΞ ↦ ?_
  rw [(hd Ξ).deriv]
  have hΞ_pos : 0 < Ξ := by simpa [interior_Ici] using hΞ
  have hDm := coeffDMinus_lt_zero hν hκ₀ hκ₁ hS hη; have hDp := coeffDPlus_pos hν hκ₀ hκ₁ hS hη
  have hmm := muMinus_lt_zero hν hκ₀.ne' hS; have hmp := muPlus_pos hν hκ₀.ne' hS
  have h1 : Real.exp (2 * muMinus ν κ S * Ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : 1 ≤ Real.exp (2 * muPlus ν κ S * Ξ) := Real.one_le_exp (by nlinarith)
  have hDsum := coeffDMinus_add_coeffDPlus hν hκ₀.ne' hS η
  nlinarith

/-- Growth $\lim_{\Xi \to \infty} g(\Xi) = +\infty$ for `interfaceIntegralFun`. -/
theorem tendsto_interfaceIntegralFun_atTop {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    Tendsto (interfaceIntegralFun ν κ S η) atTop atTop := by
  have hDm := coeffDMinus_lt_zero hν hκ₀ hκ₁ hS hη; have hDp := coeffDPlus_pos hν hκ₀ hκ₁ hS hη
  have hmm := muMinus_lt_zero hν hκ₀.ne' hS; have hmp := muPlus_pos hν hκ₀.ne' hS
  have hq_m : 0 < coeffDMinus ν κ S η / muMinus ν κ S := div_pos_of_neg_of_neg hDm hmm
  have hq_p : 0 < coeffDPlus ν κ S η / muPlus ν κ S := div_pos hDp hmp
  have hlb : ∀ Ξ : ℝ, -(coeffDMinus ν κ S η / muMinus ν κ S) +
      (coeffDPlus ν κ S η / muPlus ν κ S) * (Real.exp (2 * muPlus ν κ S * Ξ) + (-1)) ≤
        interfaceIntegralFun ν κ S η Ξ := fun Ξ ↦ by
    rw [interfaceIntegralFun_eq_exp hν hκ₀.ne' hS]
    have he : -1 ≤ Real.exp (2 * muMinus ν κ S * Ξ) - 1 := by
      linarith [Real.exp_pos (2 * muMinus ν κ S * Ξ)]
    have h1 : -(coeffDMinus ν κ S η / muMinus ν κ S) ≤
        coeffDMinus ν κ S η * ((Real.exp (2 * muMinus ν κ S * Ξ) - 1) / muMinus ν κ S) :=
      (mul_le_mul_of_nonneg_left he hq_m.le).trans_eq' (by ring) |>.trans_eq (by ring)
    linarith [show coeffDPlus ν κ S η * ((Real.exp (2 * muPlus ν κ S * Ξ) - 1) / muPlus ν κ S) =
      (coeffDPlus ν κ S η / muPlus ν κ S) * (Real.exp (2 * muPlus ν κ S * Ξ) + (-1)) by ring]
  have hexp : Tendsto (fun Ξ ↦ Real.exp (2 * muPlus ν κ S * Ξ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)
  exact tendsto_atTop_mono hlb
    ((tendsto_const_nhds (x := -(coeffDMinus ν κ S η / muMinus ν κ S))).add_atTop
      ((hexp.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).const_mul_atTop hq_p))

/-- Existence and uniqueness of $\Xi > 0$ solving $g(\Xi) = 2\kappa$. -/
theorem existsUnique_interfaceIntegralFun_eq {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    ∃! Ξ : ℝ, 0 < Ξ ∧ interfaceIntegralFun ν κ S η Ξ = 2 * κ := by
  have hd := hasDerivAt_interfaceIntegralFun hν hκ₀.ne' hS η
  have hmem : 2 * κ ∈ Set.Ici (interfaceIntegralFun ν κ S η 0) := by
    rw [interfaceIntegralFun_zero]; exact Set.mem_Ici.mpr (by linarith)
  obtain ⟨Ξ, hΞ_nn, hΞ_eq⟩ := intermediate_value_Ici
    (continuous_iff_continuousAt.mpr fun Ξ ↦ (hd Ξ).continuousAt).continuousOn
    (tendsto_interfaceIntegralFun_atTop hν hκ₀ hκ₁ hS hη) hmem
  have hΞ_pos : 0 < Ξ := lt_of_le_of_ne hΞ_nn fun h0 ↦ by
    rw [← h0, interfaceIntegralFun_zero] at hΞ_eq; linarith
  exact ⟨Ξ, ⟨hΞ_pos, hΞ_eq⟩, fun Ξ' ⟨hΞ'_pos, hΞ'_eq⟩ ↦
    (strictMonoOn_interfaceIntegralFun hν hκ₀ hκ₁ hS hη).injOn hΞ'_pos.le hΞ_pos.le
      (hΞ'_eq.trans hΞ_eq.symm)⟩

/-- Canonical interface half-width $\Xi > 0$ of the relevant traveling wave. -/
noncomputable def relevantXi (ν κ S η : ℝ) : ℝ :=
  if h : 0 < ν ∧ 0 < κ ∧ κ < 1 ∧ 0 < S ∧ 0 < η then
    Classical.choose
      (existsUnique_interfaceIntegralFun_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists
  else 0

/-- Canonical amplitude ratio $\sigma = \sigma_-$ of the relevant wave. -/
noncomputable def relevantSigma (ν κ S η : ℝ) : ℝ := sigmaLowerBound ν κ S (relevantXi ν κ S η)

/-- Canonical spinodal amplitude $B_-$ of the relevant wave. -/
noncomputable def relevantBMinus (ν κ S η : ℝ) : ℝ :=
  relevantSigma ν κ S η * waveBPlus ν κ S (relevantXi ν κ S η) (relevantSigma ν κ S η)

/-- Canonical spinodal amplitude $B_+$ of the relevant wave. -/
noncomputable def relevantBPlus (ν κ S η : ℝ) : ℝ :=
  waveBPlus ν κ S (relevantXi ν κ S η) (relevantSigma ν κ S η)

/-- Canonical derivative profile $V$ of the relevant wave. -/
noncomputable def relevantWaveDeriv (ν κ S η : ℝ) : ℝ → ℝ :=
  travelingWaveDeriv ν κ S (relevantXi ν κ S η) (relevantSigma ν κ S η)

/-- Canonical primitive wave profile $U$ of the relevant wave. -/
noncomputable def relevantWaveProfile (ν κ S η : ℝ) : ℝ → ℝ :=
  travelingWaveProfile ν κ S (relevantXi ν κ S η) (relevantSigma ν κ S η)

theorem relevantSigma_def (ν κ S η : ℝ) :
    relevantSigma ν κ S η = sigmaLowerBound ν κ S (relevantXi ν κ S η) := rfl

theorem relevantBMinus_def (ν κ S η : ℝ) : relevantBMinus ν κ S η =
    relevantSigma ν κ S η * waveBPlus ν κ S (relevantXi ν κ S η) (relevantSigma ν κ S η) := rfl

theorem relevantBPlus_def (ν κ S η : ℝ) :
    relevantBPlus ν κ S η = waveBPlus ν κ S (relevantXi ν κ S η) (relevantSigma ν κ S η) := rfl

theorem relevantWaveDeriv_def (ν κ S η : ℝ) : relevantWaveDeriv ν κ S η =
    travelingWaveDeriv ν κ S (relevantXi ν κ S η) (relevantSigma ν κ S η) := rfl

theorem relevantWaveProfile_def (ν κ S η : ℝ) : relevantWaveProfile ν κ S η =
    travelingWaveProfile ν κ S (relevantXi ν κ S η) (relevantSigma ν κ S η) := rfl

private lemma relevantXi_spec {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    0 < relevantXi ν κ S η ∧ interfaceIntegralFun ν κ S η (relevantXi ν κ S η) = 2 * κ := by
  have h : 0 < ν ∧ 0 < κ ∧ κ < 1 ∧ 0 < S ∧ 0 < η := ⟨hν, hκ₀, hκ₁, hS, hη⟩
  simpa [relevantXi, h] using Classical.choose_spec
    (existsUnique_interfaceIntegralFun_eq hν hκ₀ hκ₁ hS hη).exists

/-- Strict positivity `0 < relevantXi ν κ S η`. -/
theorem relevantXi_pos {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S)
    (hη : 0 < η) : 0 < relevantXi ν κ S η := (relevantXi_spec hν hκ₀ hκ₁ hS hη).1

/-- Defining equation `interfaceIntegralFun ν κ S η (relevantXi ν κ S η) = 2 * κ`. -/
theorem interfaceIntegralFun_relevantXi {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : interfaceIntegralFun ν κ S η (relevantXi ν κ S η) = 2 * κ :=
  (relevantXi_spec hν hκ₀ hκ₁ hS hη).2

/-- Uniqueness characterization of `relevantXi`. -/
theorem relevantXi_eq_of_interfaceIntegralFun_eq {ν κ S η Ξ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) (hΞ : 0 < Ξ)
    (hEq : interfaceIntegralFun ν κ S η Ξ = 2 * κ) : relevantXi ν κ S η = Ξ :=
  (existsUnique_interfaceIntegralFun_eq hν hκ₀ hκ₁ hS hη).unique
    (relevantXi_spec hν hκ₀ hκ₁ hS hη) ⟨hΞ, hEq⟩

/-- Strict negativity `relevantSigma ν κ S η < 0`. -/
theorem relevantSigma_lt_zero {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) : relevantSigma ν κ S η < 0 :=
  relevantSigma_def ν κ S η ▸ sigmaLowerBound_lt_zero hν hκ₀ hκ₁ hS _

/-- Membership of `relevantSigma` in the admissible $\sigma$-interval. -/
theorem relevantSigma_mem_Icc {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) : relevantSigma ν κ S η ∈
      Set.Icc (sigmaLowerBound ν κ S (relevantXi ν κ S η))
        (sigmaUpperBound ν κ S (relevantXi ν κ S η)) :=
  relevantSigma_def ν κ S η ▸ ⟨le_rfl, (sigmaLowerBound_lt_sigmaUpperBound hν hκ₀ hκ₁ hS _).le⟩

private lemma exp_mul_exp_neg (a : ℝ) : Real.exp a * Real.exp (-a) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma intervalIntegral_exp_comb_shift (c₁ c₂ r₁ r₂ Ξ : ℝ) :
    ∫ X in (-Ξ)..Ξ, (c₁ * Real.exp (r₁ * X) + c₂ * Real.exp (r₂ * X)) =
      c₁ * Real.exp (-r₁ * Ξ) * (∫ Y in (0 : ℝ)..(2 * Ξ), Real.exp (r₁ * Y)) +
        c₂ * Real.exp (-r₂ * Ξ) * (∫ Y in (0 : ℝ)..(2 * Ξ), Real.exp (r₂ * Y)) := by
  have hshift : ∀ r : ℝ, ∫ X in (-Ξ)..Ξ, Real.exp (r * X) =
      Real.exp (-r * Ξ) * ∫ Y in (0 : ℝ)..(2 * Ξ), Real.exp (r * Y) := fun r ↦ by
    have hcomp := intervalIntegral.integral_comp_add_right (f := fun Y ↦ Real.exp (r * Y))
      (a := -Ξ) (b := Ξ) Ξ
    rw [show -Ξ + Ξ = (0 : ℝ) by ring, show Ξ + Ξ = 2 * Ξ by ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun X _ ↦ ?_; rw [← Real.exp_add]; congr 1; ring
  have hi₁ := continuous_ii (continuous_exp_const_mul r₁) (-Ξ) Ξ
  have hi₂ := continuous_ii (continuous_exp_const_mul r₂) (-Ξ) Ξ
  rw [intervalIntegral.integral_add (hi₁.const_mul c₁) (hi₂.const_mul c₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hshift r₁, hshift r₂]; ring

private lemma sigmaLowerBound_mul_DPlus_exp {ν κ S : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (η Ξ : ℝ) :
    sigmaLowerBound ν κ S Ξ * (coeffDPlus ν κ S η * Real.exp (muPlus ν κ S * Ξ)) =
      coeffDMinus ν κ S η * Real.exp (muMinus ν κ S * Ξ) := by
  have hPM := (tauPM_neg hν hS hκ₀ hκ₁).ne
  have hdiff : tauPP ν κ S - tauPM ν κ S ≠ 0 := (tauPP_sub_tauPM_pos hν hκ₀.ne' hS).ne'
  have hdiff' : tauPM ν κ S - tauPP ν κ S ≠ 0 := fun h ↦ hdiff (by linarith)
  have hexp : Real.exp (-(muPlus ν κ S - muMinus ν κ S) * Ξ) * Real.exp (muPlus ν κ S * Ξ) =
      Real.exp (muMinus ν κ S * Ξ) := by rw [← Real.exp_add]; congr 1; ring
  have hcoeff : -(tauPP ν κ S / tauPM ν κ S) * (tauPM ν κ S / (tauPM ν κ S - tauPP ν κ S)) =
      tauPP ν κ S / (tauPP ν κ S - tauPM ν κ S) := by field_simp; ring
  rw [sigmaLowerBound_def, coeffDPlus_def, coeffDMinus_def]
  calc -(tauPP ν κ S / tauPM ν κ S) * Real.exp (-(muPlus ν κ S - muMinus ν κ S) * Ξ) *
        (tauPM ν κ S / (tauPM ν κ S - tauPP ν κ S) * η * Real.exp (muPlus ν κ S * Ξ))
      = -(tauPP ν κ S / tauPM ν κ S) * (tauPM ν κ S / (tauPM ν κ S - tauPP ν κ S)) * η *
          (Real.exp (-(muPlus ν κ S - muMinus ν κ S) * Ξ) * Real.exp (muPlus ν κ S * Ξ)) := by
        ring
    _ = _ := by rw [hcoeff, hexp]

/-- Closed formula $B_+ = D_+ \exp(\mu_+ \Xi)$ for `relevantBPlus`. -/
theorem relevantBPlus_eq {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    relevantBPlus ν κ S η = coeffDPlus ν κ S η * Real.exp (muPlus ν κ S * relevantXi ν κ S η) := by
  set Ξ := relevantXi ν κ S η; set BPlusStar := coeffDPlus ν κ S η * Real.exp (muPlus ν κ S * Ξ)
  have hint_eq : BPlusStar * ∫ X in (-Ξ)..Ξ,
      (relevantSigma ν κ S η * Real.exp (muMinus ν κ S * X) + Real.exp (muPlus ν κ S * X)) =
      2 * κ := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : ∫ X in (-Ξ)..Ξ, BPlusStar *
          (relevantSigma ν κ S η * Real.exp (muMinus ν κ S * X) + Real.exp (muPlus ν κ S * X)) =
        ∫ X in (-Ξ)..Ξ, (coeffDMinus ν κ S η * Real.exp (muMinus ν κ S * Ξ) *
          Real.exp (muMinus ν κ S * X) + BPlusStar * Real.exp (muPlus ν κ S * X)) := by
      refine intervalIntegral.integral_congr fun X _ ↦ ?_
      rw [relevantSigma_def, ← sigmaLowerBound_mul_DPlus_exp hν hκ₀ hκ₁ hS η Ξ]; ring
    rw [hcongr, intervalIntegral_exp_comb_shift,
      show ∀ c r : ℝ, c * Real.exp (r * Ξ) * Real.exp (-r * Ξ) =
        c * (Real.exp (r * Ξ) * Real.exp (-(r * Ξ))) by intros; ring_nf,
      exp_mul_exp_neg, mul_one]
    dsimp only [BPlusStar]
    rw [show coeffDPlus ν κ S η * Real.exp (muPlus ν κ S * Ξ) * Real.exp (-muPlus ν κ S * Ξ) =
      coeffDPlus ν κ S η * (Real.exp (muPlus ν κ S * Ξ) * Real.exp (-(muPlus ν κ S * Ξ))) by
        ring_nf, exp_mul_exp_neg, mul_one, ← interfaceIntegralFun_def]
    exact interfaceIntegralFun_relevantXi hν hκ₀ hκ₁ hS hη
  have hI_ne : ∫ X in (-Ξ)..Ξ, (relevantSigma ν κ S η * Real.exp (muMinus ν κ S * X) +
      Real.exp (muPlus ν κ S * X)) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hint_eq; linarith
  rw [relevantBPlus_def, waveBPlus_def, ← hint_eq, mul_div_cancel_right₀ _ hI_ne]

/-- Closed formula $B_- = D_- \exp(\mu_- \Xi)$ for `relevantBMinus`. -/
theorem relevantBMinus_eq {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : relevantBMinus ν κ S η =
      coeffDMinus ν κ S η * Real.exp (muMinus ν κ S * relevantXi ν κ S η) := by
  rw [relevantBMinus_def, ← relevantBPlus_def, relevantBPlus_eq hν hκ₀ hκ₁ hS hη, relevantSigma_def]
  exact sigmaLowerBound_mul_DPlus_exp hν hκ₀ hκ₁ hS η _

/-- Representation of `relevantWaveDeriv` via `waveDerivProfile`. -/
theorem relevantWaveDeriv_eq (ν κ S η : ℝ) : relevantWaveDeriv ν κ S η =
    waveDerivProfile ν κ S (relevantXi ν κ S η) (relevantBMinus ν κ S η) (relevantBPlus ν κ S η) :=
  by rw [relevantWaveDeriv_def, travelingWaveDeriv_def, relevantBMinus_def, relevantBPlus_def]

/-- Vanishing $A_- = 0$ for the relevant wave. -/
theorem coeffAMinus_relevant_eq_zero {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : coeffAMinus ν κ S (relevantXi ν κ S η)
      (relevantBMinus ν κ S η) (relevantBPlus ν κ S η) = 0 := by
  rw [coeffAMinus_def, relevantBMinus_eq hν hκ₀ hκ₁ hS hη, relevantBPlus_eq hν hκ₀ hκ₁ hS hη]
  have h1 : Real.exp (muMinus ν κ S * relevantXi ν κ S η) *
      Real.exp (-muMinus ν κ S * relevantXi ν κ S η) = 1 := by
    rw [show -muMinus ν κ S * relevantXi ν κ S η = -(muMinus ν κ S * relevantXi ν κ S η) by ring,
      exp_mul_exp_neg]
  have h2 : Real.exp (muPlus ν κ S * relevantXi ν κ S η) *
      Real.exp (-muPlus ν κ S * relevantXi ν κ S η) = 1 := by
    rw [show -muPlus ν κ S * relevantXi ν κ S η = -(muPlus ν κ S * relevantXi ν κ S η) by ring,
      exp_mul_exp_neg]
  have hnum : tauPM ν κ S * (coeffDMinus ν κ S η * Real.exp (muMinus ν κ S * relevantXi ν κ S η)) *
        Real.exp (-muMinus ν κ S * relevantXi ν κ S η) +
      tauPP ν κ S * (coeffDPlus ν κ S η * Real.exp (muPlus ν κ S * relevantXi ν κ S η)) *
        Real.exp (-muPlus ν κ S * relevantXi ν κ S η) = 0 := by
    linear_combination tauPM ν κ S * coeffDMinus ν κ S η * h1 +
      tauPP ν κ S * coeffDPlus ν κ S η * h2 +
      tauPM_mul_coeffDMinus_add_tauPP_mul_coeffDPlus hν hκ₀.ne' hS η
  rw [hnum, zero_mul]

/-- Closed formula $A_+ = \eta \exp(\lambda_+ \Xi)$ for the relevant wave. -/
theorem coeffAPlus_relevant_eq {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : coeffAPlus ν κ S (relevantXi ν κ S η)
      (relevantBMinus ν κ S η) (relevantBPlus ν κ S η) =
      η * Real.exp (lambdaPlus ν S * relevantXi ν κ S η) := by
  have hval := coeffA_eval_neg_Xi (κ := κ) (Ξ := relevantXi ν κ S η)
    (BMinus := relevantBMinus ν κ S η) (BPlus := relevantBPlus ν κ S η) hν hS
  rw [coeffAMinus_relevant_eq_zero hν hκ₀ hκ₁ hS hη, zero_mul, zero_add] at hval
  have hrhs : relevantBMinus ν κ S η * Real.exp (muMinus ν κ S * -relevantXi ν κ S η) +
      relevantBPlus ν κ S η * Real.exp (muPlus ν κ S * -relevantXi ν κ S η) = η := by
    rw [relevantBMinus_eq hν hκ₀ hκ₁ hS hη, relevantBPlus_eq hν hκ₀ hκ₁ hS hη,
      mul_neg, mul_neg, mul_assoc, exp_mul_exp_neg, mul_one, mul_assoc, exp_mul_exp_neg, mul_one]
    exact coeffDMinus_add_coeffDPlus hν hκ₀.ne' hS η
  rw [hrhs] at hval
  have hmul := congr_arg (· * Real.exp (lambdaPlus ν S * relevantXi ν κ S η)) hval
  rwa [mul_assoc, mul_neg, mul_comm (Real.exp (-(lambdaPlus ν S * relevantXi ν κ S η))),
    exp_mul_exp_neg, mul_one] at hmul

/-- Left-tail formula $V(X) = \eta \exp(\lambda_+ (X + \Xi))$ for $X \le -\Xi$. -/
theorem relevantWaveDeriv_of_le_neg {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) {X : ℝ} (hX : X ≤ -relevantXi ν κ S η) :
    relevantWaveDeriv ν κ S η X = η * Real.exp (lambdaPlus ν S * (X + relevantXi ν κ S η)) := by
  rw [relevantWaveDeriv_eq, waveDerivProfile_of_le_neg hν hS (relevantXi_pos hν hκ₀ hκ₁ hS hη).le
    hX, coeffAMinus_relevant_eq_zero hν hκ₀ hκ₁ hS hη, coeffAPlus_relevant_eq hν hκ₀ hκ₁ hS hη,
    zero_mul, zero_add, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Strict positivity $A_+ > 0$ for the relevant wave. -/
theorem coeffAPlus_relevant_pos {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : 0 < coeffAPlus ν κ S (relevantXi ν κ S η)
      (relevantBMinus ν κ S η) (relevantBPlus ν κ S η) :=
  coeffAPlus_relevant_eq hν hκ₀ hκ₁ hS hη ▸ mul_pos hη (Real.exp_pos _)

/-- Strict negativity $B_- < 0$ for the relevant wave. -/
theorem relevantBMinus_lt_zero {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : relevantBMinus ν κ S η < 0 :=
  relevantBMinus_eq hν hκ₀ hκ₁ hS hη ▸
    mul_neg_of_neg_of_pos (coeffDMinus_lt_zero hν hκ₀ hκ₁ hS hη) (Real.exp_pos _)

/-- Strict positivity $B_+ > 0$ for the relevant wave. -/
theorem relevantBPlus_pos {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : 0 < relevantBPlus ν κ S η :=
  relevantBPlus_eq hν hκ₀ hκ₁ hS hη ▸
    mul_pos (coeffDPlus_pos hν hκ₀ hκ₁ hS hη) (Real.exp_pos _)

/-- Strict positivity $C_- > 0$ for the relevant wave. -/
theorem coeffCMinus_relevant_pos {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : 0 < coeffCMinus ν κ S (relevantXi ν κ S η)
      (relevantBMinus ν κ S η) (relevantBPlus ν κ S η) := by
  rw [relevantBMinus_def, ← relevantBPlus_def]
  exact coeffCMinus_travelingWave_pos hν hκ₀ hκ₁ hS (relevantXi_pos hν hκ₀ hκ₁ hS hη)
    (relevantSigma_mem_Icc hν hκ₀ hκ₁ hS)

/-- Strict positivity $C_+ > 0$ for the relevant wave. -/
theorem coeffCPlus_relevant_pos {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : 0 < coeffCPlus ν κ S (relevantXi ν κ S η)
      (relevantBMinus ν κ S η) (relevantBPlus ν κ S η) := by
  rw [relevantBMinus_def, ← relevantBPlus_def, coeffCPlus_factor hν hκ₀ hκ₁ hS]
  have hlt : relevantSigma ν κ S η < sigmaUpperBound ν κ S (relevantXi ν κ S η) :=
    (relevantSigma_lt_zero hν hκ₀ hκ₁ hS).trans (zero_lt_sigmaUpperBound hν hκ₀ hκ₁ hS _)
  have hB := relevantBPlus_pos hν hκ₀ hκ₁ hS hη
  have hMM := neg_pos.mpr (tauMM_neg hν hS hκ₀ hκ₁)
  have hl := sub_pos.mpr (lambdaMinus_lt_lambdaPlus hν hS)
  exact mul_pos (sub_pos.mpr hlt) (by positivity)

/-- Distributional ODE solution property for `relevantWaveDeriv`. -/
theorem isTravelingWaveDerivSol_relevantWaveDeriv {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    IsTravelingWaveDerivSol ν κ S (relevantXi ν κ S η) (relevantWaveDeriv ν κ S η) :=
  relevantWaveDeriv_def ν κ S η ▸
    isTravelingWaveDerivSol_travelingWaveDeriv hν hκ₀.ne' hS (relevantXi_pos hν hκ₀ hκ₁ hS hη)

/-- Consistency constraints for `relevantWaveDeriv`. -/
theorem satisfiesDerivConstraints_relevantWaveDeriv {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    SatisfiesDerivConstraints κ (relevantXi ν κ S η) (relevantWaveDeriv ν κ S η) :=
  relevantWaveDeriv_def ν κ S η ▸ satisfiesDerivConstraints_travelingWaveDeriv hν hκ₀ hκ₁ hS
    (relevantXi_pos hν hκ₀ hκ₁ hS hη) (relevantSigma_mem_Icc hν hκ₀ hκ₁ hS)

/-- Strict positivity of `relevantWaveDeriv` everywhere on $\mathbb{R}$. -/
theorem relevantWaveDeriv_pos {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (X : ℝ) : 0 < relevantWaveDeriv ν κ S η X :=
  relevantWaveDeriv_def ν κ S η ▸ travelingWaveDeriv_pos hν hκ₀ hκ₁ hS
    (relevantXi_pos hν hκ₀ hκ₁ hS hη) (relevantSigma_mem_Icc hν hκ₀ hκ₁ hS) X

/-- Strict monotonicity of the primitive relevant wave profile `relevantWaveProfile`. -/
theorem strictMono_relevantWaveProfile {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : StrictMono (relevantWaveProfile ν κ S η) :=
  relevantWaveProfile_def ν κ S η ▸ strictMono_travelingWaveProfile hν hκ₀ hκ₁ hS
    (relevantXi_pos hν hκ₀ hκ₁ hS hη) (relevantSigma_mem_Icc hν hκ₀ hκ₁ hS)

/-- Boundary value `relevantWaveProfile ν κ S η (-relevantXi ν κ S η) = -κ`. -/
theorem relevantWaveProfile_eval_neg_Xi (ν κ S η : ℝ) :
    relevantWaveProfile ν κ S η (-relevantXi ν κ S η) = -κ := by
  rw [relevantWaveProfile_def, travelingWaveProfile_eval_neg_Xi]

/-- Boundary value `relevantWaveProfile ν κ S η (relevantXi ν κ S η) = κ`. -/
theorem relevantWaveProfile_eval_pos_Xi {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : relevantWaveProfile ν κ S η (relevantXi ν κ S η) = κ :=
  relevantWaveProfile_def ν κ S η ▸ travelingWaveProfile_eval_pos_Xi hν hκ₀ hκ₁ hS
    (relevantXi_pos hν hκ₀ hκ₁ hS hη) (relevantSigma_mem_Icc hν hκ₀ hκ₁ hS)

/-- Strong uniqueness for `\label{ThmEx2}`: any $\Xi > 0$ and admissible
$\sigma \in [\sigma_-, \sigma_+]$ with $V(X) = \eta \exp(\lambda_+ (X + \Xi))$ for $X \le -\Xi$
equals `(relevantXi ν κ S η, relevantSigma ν κ S η)`. -/
theorem eq_relevant_of_left_exp {ν κ S η Ξ σ : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (hΞ : 0 < Ξ)
    (hσ : σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ))
    (h_left : ∀ X ≤ -Ξ, travelingWaveDeriv ν κ S Ξ σ X = η * Real.exp (lambdaPlus ν S * (X + Ξ))) :
    Ξ = relevantXi ν κ S η ∧ σ = relevantSigma ν κ S η := by
  set BPlus := waveBPlus ν κ S Ξ σ; set BMinus := σ * BPlus
  have hBp_pos : 0 < BPlus := waveBPlus_pos hν hκ₀ hκ₁ hS hΞ hσ
  have hAM_zero : coeffAMinus ν κ S Ξ BMinus BPlus = 0 := by
    have h_eq : ∀ X ≤ -Ξ, coeffAMinus ν κ S Ξ BMinus BPlus *
        Real.exp ((lambdaMinus ν S - lambdaPlus ν S) * X) +
        (coeffAPlus ν κ S Ξ BMinus BPlus - η * Real.exp (lambdaPlus ν S * Ξ)) = 0 := fun X hX ↦ by
      have hX_eq := h_left X hX
      rw [travelingWaveDeriv_def, waveDerivProfile_of_le_neg hν hS hΞ.le hX] at hX_eq
      have hm := congr_arg (· * Real.exp (-lambdaPlus ν S * X)) hX_eq
      have he1 : Real.exp (lambdaMinus ν S * X) * Real.exp (-lambdaPlus ν S * X) =
          Real.exp ((lambdaMinus ν S - lambdaPlus ν S) * X) := by rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (lambdaPlus ν S * X) * Real.exp (-lambdaPlus ν S * X) = 1 := by
        rw [show -lambdaPlus ν S * X = -(lambdaPlus ν S * X) by ring, exp_mul_exp_neg]
      have he3 : Real.exp (lambdaPlus ν S * (X + Ξ)) * Real.exp (-lambdaPlus ν S * X) =
          Real.exp (lambdaPlus ν S * Ξ) := by rw [← Real.exp_add]; congr 1; ring
      linear_combination hm - coeffAMinus ν κ S Ξ BMinus BPlus * he1 -
        coeffAPlus ν κ S Ξ BMinus BPlus * he2 + η * he3
    have h1 := h_eq (-Ξ) le_rfl; have h2 := h_eq (-Ξ - 1) (by linarith)
    have hld : lambdaMinus ν S - lambdaPlus ν S < 0 := sub_neg.mpr (lambdaMinus_lt_lambdaPlus hν hS)
    have hne : Real.exp ((lambdaMinus ν S - lambdaPlus ν S) * (-Ξ)) -
        Real.exp ((lambdaMinus ν S - lambdaPlus ν S) * (-Ξ - 1)) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by nlinarith)).ne
    exact (mul_eq_zero.mp (by linarith : coeffAMinus ν κ S Ξ BMinus BPlus *
      (Real.exp ((lambdaMinus ν S - lambdaPlus ν S) * (-Ξ)) -
        Real.exp ((lambdaMinus ν S - lambdaPlus ν S) * (-Ξ - 1))) = 0)).resolve_right hne
  have hσ_eq : σ = sigmaLowerBound ν κ S Ξ := by
    rw [coeffAMinus_factor hν hκ₀ hκ₁ hS] at hAM_zero
    have hPM := neg_pos.mpr (tauPM_neg hν hS hκ₀ hκ₁)
    have hl := sub_pos.mpr (lambdaMinus_lt_lambdaPlus hν hS)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hAM_zero).resolve_right (by positivity))
  set DMinus := BMinus * Real.exp (-muMinus ν κ S * Ξ)
  set DPlus := BPlus * Real.exp (-muPlus ν κ S * Ξ)
  have hD_orth : tauPM ν κ S * DMinus + tauPP ν κ S * DPlus = 0 := by
    rw [coeffAMinus_def] at hAM_zero
    have hz := (mul_eq_zero.mp hAM_zero).resolve_right (div_ne_zero (Real.exp_ne_zero _)
      (sub_ne_zero.mpr (lambdaMinus_lt_lambdaPlus hν hS).ne))
    dsimp only [DMinus, DPlus]; linear_combination hz
  have hD_sum : DMinus + DPlus = η := by
    have h0 := h_left (-Ξ) le_rfl
    rw [show -Ξ + Ξ = (0 : ℝ) by ring, mul_zero, Real.exp_zero, mul_one,
      travelingWaveDeriv_def, waveDerivProfile_of_mem_Icc ⟨le_rfl, by linarith⟩] at h0
    dsimp only [DMinus, DPlus]
    rwa [show -muMinus ν κ S * Ξ = muMinus ν κ S * (-Ξ) by ring,
      show -muPlus ν κ S * Ξ = muPlus ν κ S * (-Ξ) by ring]
  have hdiff : tauPP ν κ S - tauPM ν κ S ≠ 0 := (tauPP_sub_tauPM_pos hν hκ₀.ne' hS).ne'
  have hdiff' : tauPM ν κ S - tauPP ν κ S ≠ 0 := fun h ↦ hdiff (by linarith)
  have hDm_eq : DMinus = coeffDMinus ν κ S η := by
    rw [coeffDMinus_def, div_mul_eq_mul_div, eq_div_iff hdiff]
    linear_combination tauPP ν κ S * hD_sum - hD_orth
  have hDp_eq : DPlus = coeffDPlus ν κ S η := by
    rw [coeffDPlus_def, div_mul_eq_mul_div, eq_div_iff hdiff']
    linear_combination tauPM ν κ S * hD_sum - hD_orth
  have hInt_eq : interfaceIntegralFun ν κ S η Ξ = 2 * κ := by
    have hCon := (satisfiesDerivConstraints_travelingWaveDeriv hν hκ₀ hκ₁ hS hΞ hσ).2.2
    have hcongr : ∫ X in (-Ξ)..Ξ, travelingWaveDeriv ν κ S Ξ σ X = ∫ X in (-Ξ)..Ξ,
        (BMinus * Real.exp (muMinus ν κ S * X) + BPlus * Real.exp (muPlus ν κ S * X)) := by
      refine intervalIntegral.integral_congr fun X hX ↦ ?_
      rw [Set.uIcc_of_le (by linarith : -Ξ ≤ Ξ)] at hX
      rw [travelingWaveDeriv_def, waveDerivProfile_of_mem_Icc hX]
    rw [hcongr, intervalIntegral_exp_comb_shift] at hCon
    change DMinus * (∫ Y in (0 : ℝ)..(2 * Ξ), Real.exp (muMinus ν κ S * Y)) +
      DPlus * (∫ Y in (0 : ℝ)..(2 * Ξ), Real.exp (muPlus ν κ S * Y)) = 2 * κ at hCon
    rwa [hDm_eq, hDp_eq, ← interfaceIntegralFun_def] at hCon
  have hΞ_eq : Ξ = relevantXi ν κ S η :=
    (relevantXi_eq_of_interfaceIntegralFun_eq hν hκ₀ hκ₁ hS hη hΞ hInt_eq).symm
  exact ⟨hΞ_eq, by rw [hσ_eq, hΞ_eq, relevantSigma_def]⟩

/-- **Existence and uniqueness of relevant traveling waves**: for all
$\nu > 0$, $0 < \kappa < 1$, $S > 0$, and $\eta > 0$, there exists a unique pair $(\Xi, \sigma)$
with $\Xi > 0$, $\sigma < 0$ in the admissible interval, $V(X) = \eta \exp(\lambda_+(X + \Xi))$
on $(-\infty, -\Xi]$, $A_- = 0 < A_+$, $B_- < 0 < B_+$, and $C_-, C_+ > 0$. -/
theorem existsUnique_relevantTravelingWave {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.2 < 0 ∧
      p.2 ∈ Set.Icc (sigmaLowerBound ν κ S p.1) (sigmaUpperBound ν κ S p.1) ∧
      (∀ X ≤ -p.1, travelingWaveDeriv ν κ S p.1 p.2 X =
        η * Real.exp (lambdaPlus ν S * (X + p.1))) ∧
      coeffAMinus ν κ S p.1 (p.2 * waveBPlus ν κ S p.1 p.2) (waveBPlus ν κ S p.1 p.2) = 0 ∧
      0 < coeffAPlus ν κ S p.1 (p.2 * waveBPlus ν κ S p.1 p.2) (waveBPlus ν κ S p.1 p.2) ∧
      p.2 * waveBPlus ν κ S p.1 p.2 < 0 ∧ 0 < waveBPlus ν κ S p.1 p.2 ∧
      0 < coeffCMinus ν κ S p.1 (p.2 * waveBPlus ν κ S p.1 p.2) (waveBPlus ν κ S p.1 p.2) ∧
      0 < coeffCPlus ν κ S p.1 (p.2 * waveBPlus ν κ S p.1 p.2) (waveBPlus ν κ S p.1 p.2) := by
  refine ⟨(relevantXi ν κ S η, relevantSigma ν κ S η), ?_, ?_⟩
  · refine ⟨relevantXi_pos hν hκ₀ hκ₁ hS hη, relevantSigma_lt_zero hν hκ₀ hκ₁ hS,
      relevantSigma_mem_Icc hν hκ₀ hκ₁ hS,
      fun X hX ↦ relevantWaveDeriv_of_le_neg hν hκ₀ hκ₁ hS hη hX, ?_⟩
    have hBM : relevantSigma ν κ S η *
        waveBPlus ν κ S (relevantXi ν κ S η) (relevantSigma ν κ S η) =
        relevantBMinus ν κ S η := (relevantBMinus_def ν κ S η).symm
    have hBP : waveBPlus ν κ S (relevantXi ν κ S η) (relevantSigma ν κ S η) =
        relevantBPlus ν κ S η := (relevantBPlus_def ν κ S η).symm
    rw [hBM, hBP]
    exact ⟨coeffAMinus_relevant_eq_zero hν hκ₀ hκ₁ hS hη,
      coeffAPlus_relevant_pos hν hκ₀ hκ₁ hS hη, relevantBMinus_lt_zero hν hκ₀ hκ₁ hS hη,
      relevantBPlus_pos hν hκ₀ hκ₁ hS hη, coeffCMinus_relevant_pos hν hκ₀ hκ₁ hS hη,
      coeffCPlus_relevant_pos hν hκ₀ hκ₁ hS hη⟩
  · rintro ⟨Ξ, σ⟩ ⟨hΞ, _, hσ, h_left, _⟩
    obtain ⟨h1, h2⟩ := eq_relevant_of_left_exp hν hκ₀ hκ₁ hS hη hΞ hσ h_left
    exact Prod.ext h1 h2

end Papers.arxiv_2311_11573
