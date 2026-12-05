module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Banawan, Ahmed Arafa, Karim G.
   Seddik, "Timely Multi-Process Estimation Over Erasure Channels With and Without Feedback:
   Signal-Independent Policies", arXiv:2303.13485 (v2), https://arxiv.org/abs/2303.13485.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Gamma.PDF
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Incomplete Gamma Functions, Erlang Mixtures, and Threshold Inverses

This module formalizes the analytic and probabilistic special functions required in Sections 4
and 5 of Banawan, Arafa, and Seddik (`arXiv:2303.13485v2`):

* `normIncompleteGamma`: bridge between the paper's normalized incomplete Gamma function
  `γ(x, ρ) = ((ρ - 1)!)⁻¹ ∫_0^x t^{ρ - 1} e^{-t} dt` and `TauCeti.regularizedGamma` (eq. (62));
* `erlangTailWait`: the expected waiting time `H̃(τ) = E[(τ - Ỹ)^+]` for an Erlang(`K`, `μ`)
  service time sum (eq. (77), eqs. (98)–(101));
* `erlangLaplaceThreshold`: the epoch Laplace transform `L_k(τ) = E[e^{-2 θ_k max(τ, Ỹ)}]`
  under threshold waiting (eq. (75), eqs. (94)–(96));
* `negBinomWeight`, `mafExpectedWait`, `mafEpochLaplace`, and `rrEpochLaplace`: the negative
  binomial Erlang mixtures `H(τ)` and `F_k(τ)` under Maximum Age First (MAF) scheduling
  (eqs. (34)–(35), (57)–(61), (66)–(69)) and the geometric-sum transform `F̃_k(τ)` under
  Round-Robin (RR) scheduling without erasure feedback (eq. (78));
* `thresholdInv`: the generalized right-continuous inverse `f⁻¹(y) = inf {x ≥ 0 | y ≤ f(x)}`
  used to characterize optimal waiting thresholds.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_13485

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-! ### 1. Normalized lower incomplete Gamma function -/

/-- The normalized lower incomplete Gamma function
`γ(x, ρ) = ((ρ - 1)!)⁻¹ ∫ t in 0..x, t ^ (ρ - 1) e^{-t} dt` for integer shape `ρ ≥ 1`, defined
via `TauCeti.regularizedGamma`. -/
def normIncompleteGamma (x : ℝ) (ρ : ℕ) : ℝ :=
  TauCeti.regularizedGamma (ρ : ℝ) x

/-- Integral representation of `normIncompleteGamma` for integer shape `ρ ≥ 1` and `x ≥ 0`
(eq. (62)). -/
theorem normIncompleteGamma_eq_integral {ρ : ℕ} (hρ : 1 ≤ ρ) {x : ℝ} (hx : 0 ≤ x) :
    normIncompleteGamma x ρ =
      (1 / ((ρ - 1).factorial : ℝ)) * ∫ t in (0 : ℝ)..x, t ^ (ρ - 1) * Real.exp (-t) := by
  have hρ_sub : (ρ : ℝ) = ((ρ - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hρ).symm
  have hint_eq :
      (∫ t in (0 : ℝ)..x, t ^ ((ρ : ℝ) - 1) * Real.exp (-t)) =
        ∫ t in (0 : ℝ)..x, t ^ (ρ - 1) * Real.exp (-t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hρ_sub, add_sub_cancel_right, Real.rpow_natCast]
  rw [normIncompleteGamma, TauCeti.regularizedGamma_eq_div,
    TauCeti.lowerIncompleteGamma_eq_integral hx, hint_eq, hρ_sub, Real.Gamma_nat_eq_factorial]
  ring

/-- `normIncompleteGamma` vanishes at `x = 0`. -/
@[simp]
theorem normIncompleteGamma_zero_left (ρ : ℕ) : normIncompleteGamma 0 ρ = 0 :=
  TauCeti.regularizedGamma_eq_zero_of_nonpos_right (ρ : ℝ) le_rfl

/-- `normIncompleteGamma` is nonnegative everywhere. -/
theorem normIncompleteGamma_nonneg (x : ℝ) (ρ : ℕ) : 0 ≤ normIncompleteGamma x ρ :=
  TauCeti.regularizedGamma_nonneg (ρ : ℝ) x

/-- `normIncompleteGamma` is strictly less than `1`. -/
theorem normIncompleteGamma_lt_one (x : ℝ) (ρ : ℕ) : normIncompleteGamma x ρ < 1 :=
  TauCeti.regularizedGamma_lt_one (ρ : ℝ) x

/-- `normIncompleteGamma` is continuous in its first argument. -/
theorem continuous_normIncompleteGamma (ρ : ℕ) :
    Continuous (fun x => normIncompleteGamma x ρ) :=
  TauCeti.continuous_regularizedGamma (ρ : ℝ)

/-- `normIncompleteGamma` is strictly increasing on `[0, ∞)` for `ρ ≥ 1`. -/
theorem strictMonoOn_normIncompleteGamma {ρ : ℕ} (hρ : 1 ≤ ρ) :
    StrictMonoOn (fun x => normIncompleteGamma x ρ) (Set.Ici 0) :=
  TauCeti.strictMonoOn_regularizedGamma
    (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hρ)

/-- `normIncompleteGamma x ρ → 1` as `x → ∞` for `ρ ≥ 1`. -/
theorem tendsto_normIncompleteGamma_atTop {ρ : ℕ} (hρ : 1 ≤ ρ) :
    Tendsto (fun x => normIncompleteGamma x ρ) atTop (𝓝 1) :=
  TauCeti.tendsto_regularizedGamma_atTop
    (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hρ)

/-- Derivative of `normIncompleteGamma` at `x > 0` for integer shape `ρ ≥ 1`. -/
theorem hasDerivAt_normIncompleteGamma {ρ : ℕ} (hρ : 1 ≤ ρ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => normIncompleteGamma t ρ)
      (x ^ (ρ - 1) * Real.exp (-x) / ((ρ - 1).factorial : ℝ)) x := by
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hρ
  have hρ_sub : (ρ : ℝ) = ((ρ - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hρ).symm
  have hd := TauCeti.hasDerivAt_regularizedGamma hρ_pos hx
  convert hd using 1
  · rfl
  · rw [hρ_sub, add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

/-- Shape recurrence `γ(x, ρ + 1) = γ(x, ρ) - x ^ ρ e^{-x} / ρ!` for `ρ ≥ 1` and `x ≥ 0`. -/
theorem normIncompleteGamma_add_one {ρ : ℕ} (hρ : 1 ≤ ρ) {x : ℝ} (hx : 0 ≤ x) :
    normIncompleteGamma x (ρ + 1) =
      normIncompleteGamma x ρ - x ^ ρ * Real.exp (-x) / (ρ.factorial : ℝ) := by
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hρ
  have h := TauCeti.regularizedGamma_add_one hρ_pos hx
  rw [normIncompleteGamma, Nat.cast_add, Nat.cast_one, h, normIncompleteGamma,
    Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

/-! ### 2. Erlang expected waiting function `H̃(τ)` -/

/-- Expected waiting time `H̃(τ) = E[(τ - Ỹ)^+]` for an Erlang(`K`, `μ`) service time sum
(eq. (77)). -/
def erlangTailWait (K : ℕ) (μ τ : ℝ) : ℝ :=
  τ * normIncompleteGamma (μ * τ) K - (K / μ) * normIncompleteGamma (μ * τ) (K + 1)

/-- Definitional expansion of `erlangTailWait`. -/
theorem erlangTailWait_def (K : ℕ) (μ τ : ℝ) :
    erlangTailWait K μ τ =
      τ * normIncompleteGamma (μ * τ) K - (K / μ) * normIncompleteGamma (μ * τ) (K + 1) := rfl

private lemma integral_gammaPDFReal_eq_normIncompleteGamma {M : ℕ} (hM : 1 ≤ M)
    {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    (∫ y in (0 : ℝ)..τ, ProbabilityTheory.gammaPDFReal M μ y) =
      normIncompleteGamma (μ * τ) M := by
  have hsubst :
      (∫ y in (0 : ℝ)..τ, (μ * y) ^ (M - 1) * Real.exp (-(μ * y))) =
        μ⁻¹ * ∫ t in (0 : ℝ)..(μ * τ), t ^ (M - 1) * Real.exp (-t) := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := τ) (c := μ)
      (fun t : ℝ => t ^ (M - 1) * Real.exp (-t)) hμ.ne'
    simpa only [mul_zero, smul_eq_mul] using h
  have hcongr :
      (∫ y in (0 : ℝ)..τ, ProbabilityTheory.gammaPDFReal M μ y) =
        ∫ y in (0 : ℝ)..τ,
          (μ / ((M - 1).factorial : ℝ)) * ((μ * y) ^ (M - 1) * Real.exp (-(μ * y))) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 : 0 ≤ y := (Set.uIcc_of_le hτ ▸ hy : y ∈ Set.Icc 0 τ).1
    rw [TauCeti.Probability.gammaPDFReal_nat_eq hM hy0, mul_pow]
    have hM_sub : (M - 1) + 1 = M := Nat.sub_add_cancel hM
    have hpow : μ * μ ^ (M - 1) = μ ^ M := by
      conv_rhs => rw [← hM_sub, pow_succ']
    rw [← hpow]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, hsubst,
    normIncompleteGamma_eq_integral hM (mul_nonneg hμ.le hτ)]
  have hfac : ((M - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hμ.ne', hfac]

/-- Integral representation `H̃(τ) = ∫_0^τ (τ - y) f_{Ỹ}(y) dy` for `K ≥ 1`, `μ > 0`, and
`τ ≥ 0` (eqs. (98)–(101)). -/
theorem erlangTailWait_eq_integral {K : ℕ} (hK : 1 ≤ K) {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    erlangTailWait K μ τ = ∫ y in (0 : ℝ)..τ, (τ - y) * ProbabilityTheory.gammaPDFReal K μ y := by
  have hint1 :
      IntervalIntegrable (fun y => τ * ProbabilityTheory.gammaPDFReal K μ y) volume 0 τ :=
    ((TauCeti.Probability.integrable_gammaPDFReal (by positivity) hμ).const_mul
      τ).intervalIntegrable
  have hint2 :
      IntervalIntegrable (fun y => (K / μ) * ProbabilityTheory.gammaPDFReal (K + 1) μ y)
        volume 0 τ :=
    ((TauCeti.Probability.integrable_gammaPDFReal (by positivity) hμ).const_mul
      (K / μ)).intervalIntegrable
  have hcongr :
      (∫ y in (0 : ℝ)..τ, (τ - y) * ProbabilityTheory.gammaPDFReal K μ y) =
        ∫ y in (0 : ℝ)..τ,
          (τ * ProbabilityTheory.gammaPDFReal K μ y -
            (K / μ) * ProbabilityTheory.gammaPDFReal (K + 1) μ y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 : 0 ≤ y := (Set.uIcc_of_le hτ ▸ hy : y ∈ Set.Icc 0 τ).1
    have hpdfK := TauCeti.Probability.gammaPDFReal_nat_eq (r := μ) hK hy0
    have hpdfK1 := TauCeti.Probability.gammaPDFReal_nat_eq (k := K + 1) (r := μ) (by omega) hy0
    rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hpdfK1
    rw [hpdfK, hpdfK1]
    have hfacK : (K.factorial : ℝ) = (K : ℝ) * ((K - 1).factorial : ℝ) := by
      exact_mod_cast
        (Nat.mul_factorial_pred (Nat.lt_of_lt_of_le Nat.zero_lt_one hK).ne').symm
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac0 : ((K - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hM_sub : (K - 1) + 1 = K := Nat.sub_add_cancel hK
    have hpow_y : y ^ K = y * y ^ (K - 1) := by
      conv_lhs => rw [← hM_sub, pow_succ']
    rw [hfacK, pow_succ' μ K, hpow_y]
    field_simp [hμ.ne', hK0, hfac0]
  have hintK1 :
      (∫ y in (0 : ℝ)..τ, ProbabilityTheory.gammaPDFReal (K + 1) μ y) =
        normIncompleteGamma (μ * τ) (K + 1) := by
    have h := integral_gammaPDFReal_eq_normIncompleteGamma (M := K + 1) (by omega) hμ hτ
    simpa only [Nat.cast_add, Nat.cast_one] using h
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_gammaPDFReal_eq_normIncompleteGamma hK hμ hτ, hintK1, erlangTailWait]

/-- `erlangTailWait` vanishes at `τ = 0`. -/
@[simp]
theorem erlangTailWait_zero (K : ℕ) (μ : ℝ) : erlangTailWait K μ 0 = 0 := by
  rw [erlangTailWait, mul_zero, normIncompleteGamma_zero_left, normIncompleteGamma_zero_left]
  ring

/-- `erlangTailWait` is nonnegative for `K ≥ 1`, `μ > 0`, and `τ ≥ 0`. -/
theorem erlangTailWait_nonneg {K : ℕ} (hK : 1 ≤ K) {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    0 ≤ erlangTailWait K μ τ := by
  rw [erlangTailWait_eq_integral hK hμ hτ]
  refine intervalIntegral.integral_nonneg hτ fun y hy => ?_
  exact mul_nonneg (sub_nonneg.mpr hy.2)
    (ProbabilityTheory.gammaPDFReal_nonneg (by positivity) hμ y)

/-- `erlangTailWait` is continuous in `τ`. -/
theorem continuous_erlangTailWait (K : ℕ) (μ : ℝ) : Continuous (erlangTailWait K μ) := by
  unfold erlangTailWait
  exact (continuous_id.mul ((continuous_normIncompleteGamma K).comp
    (continuous_const.mul continuous_id))).sub
    (continuous_const.mul ((continuous_normIncompleteGamma (K + 1)).comp
      (continuous_const.mul continuous_id)))

/-- Derivative of `erlangTailWait K μ` at `τ > 0` equals `normIncompleteGamma (μ * τ) K`. -/
theorem hasDerivAt_erlangTailWait {K : ℕ} (hK : 1 ≤ K) {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) :
    HasDerivAt (erlangTailWait K μ) (normIncompleteGamma (μ * τ) K) τ := by
  have hlin : HasDerivAt (fun t => μ * t) μ τ := by
    simpa using (hasDerivAt_id τ).const_mul μ
  have hd1 := (hasDerivAt_normIncompleteGamma hK (mul_pos hμ hτ)).comp τ hlin
  have hd2 := (hasDerivAt_normIncompleteGamma (by omega : 1 ≤ K + 1) (mul_pos hμ hτ)).comp τ hlin
  have hd_prod := (hasDerivAt_id τ).mul hd1
  have hd_sub := hd_prod.sub (hd2.const_mul (K / μ))
  convert hd_sub using 1
  · ext t
    simp [erlangTailWait]
  · simp only [Function.comp_apply, id_eq, Nat.add_sub_cancel]
    have hfacK : (K.factorial : ℝ) = (K : ℝ) * ((K - 1).factorial : ℝ) := by
      exact_mod_cast
        (Nat.mul_factorial_pred (Nat.lt_of_lt_of_le Nat.zero_lt_one hK).ne').symm
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac0 : ((K - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hM_sub : (K - 1) + 1 = K := Nat.sub_add_cancel hK
    have hpow_mutau : (μ * τ) ^ K = (μ * τ) * (μ * τ) ^ (K - 1) := by
      conv_lhs => rw [← hM_sub, pow_succ']
    rw [hfacK, hpow_mutau]
    field_simp [hμ.ne', hK0, hfac0]
    ring

/-- `erlangTailWait K μ` is strictly increasing on `[0, ∞)` for `K ≥ 1` and `μ > 0`. -/
theorem strictMonoOn_erlangTailWait {K : ℕ} (hK : 1 ≤ K) {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (erlangTailWait K μ) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_erlangTailWait K μ).continuousOn
    fun τ hτ => ?_
  rw [interior_Ici] at hτ
  rw [(hasDerivAt_erlangTailWait hK hμ hτ).deriv]
  exact TauCeti.regularizedGamma_pos (by positivity) (mul_pos hμ hτ)

/-- `erlangTailWait K μ τ → ∞` as `τ → ∞` for `K ≥ 1` and `μ > 0`. -/
theorem tendsto_erlangTailWait_atTop {K : ℕ} (hK : 1 ≤ K) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (erlangTailWait K μ) atTop atTop := by
  have hlower : ∀ᶠ τ in atTop,
      (τ - K / μ) * normIncompleteGamma (μ * τ) K ≤ erlangTailWait K μ τ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    rw [erlangTailWait, normIncompleteGamma_add_one hK (mul_nonneg hμ.le hτ)]
    have hrem : 0 ≤ (K / μ) * ((μ * τ) ^ K * Real.exp (-(μ * τ)) / (K.factorial : ℝ)) := by
      positivity
    linarith
  have hlim1 : Tendsto (fun τ => τ - K / μ) atTop atTop := by
    simpa only [sub_eq_add_neg, neg_div, id_eq] using
      tendsto_atTop_add_const_right atTop (-K / μ) tendsto_id
  have hlim2 : Tendsto (fun τ => normIncompleteGamma (μ * τ) K) atTop (𝓝 1) :=
    (tendsto_normIncompleteGamma_atTop hK).comp (tendsto_id.const_mul_atTop hμ)
  exact tendsto_atTop_mono' atTop hlower (hlim1.atTop_mul_pos zero_lt_one hlim2)

/-! ### 3. Erlang threshold Laplace function `L_k(τ)` -/

/-- Laplace transform `L_k(τ) = E[e^{-2 θ max(τ, Ỹ)}]` of a threshold-padded Erlang(`K`, `μ`)
round duration (eq. (75)). -/
def erlangLaplaceThreshold (K : ℕ) (μ θ τ : ℝ) : ℝ :=
  Real.exp (-2 * θ * τ) * normIncompleteGamma (μ * τ) K +
    (μ / (μ + 2 * θ)) ^ K * (1 - normIncompleteGamma ((2 * θ + μ) * τ) K)

/-- Integral decomposition of `erlangLaplaceThreshold` over `(0, τ]` and `(τ, ∞)` for `K ≥ 1`,
`μ > 0`, `θ > 0`, and `τ ≥ 0` (eqs. (94)–(96)). -/
theorem erlangLaplaceThreshold_eq_integral {K : ℕ} (hK : 1 ≤ K) {μ θ τ : ℝ}
    (hμ : 0 < μ) (hθ : 0 < θ) (hτ : 0 ≤ τ) :
    erlangLaplaceThreshold K μ θ τ =
      (∫ y in (0 : ℝ)..τ, Real.exp (-2 * θ * τ) * ProbabilityTheory.gammaPDFReal K μ y) +
        (∫ y in Set.Ioi τ, Real.exp (-2 * θ * y) * ProbabilityTheory.gammaPDFReal K μ y) := by
  have h1 :
      (∫ y in (0 : ℝ)..τ, Real.exp (-2 * θ * τ) * ProbabilityTheory.gammaPDFReal K μ y) =
        Real.exp (-2 * θ * τ) * normIncompleteGamma (μ * τ) K := by
    rw [intervalIntegral.integral_const_mul,
      integral_gammaPDFReal_eq_normIncompleteGamma hK hμ hτ]
  have hr : 0 < 2 * θ + μ := by linarith
  have h2_congr :
      (∫ y in Set.Ioi τ, Real.exp (-2 * θ * y) * ProbabilityTheory.gammaPDFReal K μ y) =
        ∫ y in Set.Ioi τ,
          (μ / (μ + 2 * θ)) ^ K * ProbabilityTheory.gammaPDFReal K (2 * θ + μ) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 ≤ y := le_trans hτ (le_of_lt hy)
    rw [TauCeti.Probability.gammaPDFReal_nat_eq (r := μ) hK hy0,
      TauCeti.Probability.gammaPDFReal_nat_eq (r := 2 * θ + μ) hK hy0, div_pow]
    have hsum_eq : μ + 2 * θ = 2 * θ + μ := add_comm μ (2 * θ)
    have hne : (2 * θ + μ) ^ K ≠ 0 := pow_ne_zero K hr.ne'
    have hfac0 : ((K - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hsum_eq]
    calc
      Real.exp (-2 * θ * y) * (μ ^ K / ↑(K - 1).factorial * y ^ (K - 1) * Real.exp (-(μ * y)))
          = μ ^ K / ↑(K - 1).factorial * y ^ (K - 1) *
              (Real.exp (-2 * θ * y) * Real.exp (-(μ * y))) := by ring
      _ = μ ^ K / ↑(K - 1).factorial * y ^ (K - 1) * Real.exp (-((2 * θ + μ) * y)) := by
            rw [← Real.exp_add]
            congr 2
            ring
      _ = μ ^ K / (2 * θ + μ) ^ K *
            ((2 * θ + μ) ^ K / ↑(K - 1).factorial * y ^ (K - 1) *
              Real.exp (-((2 * θ + μ) * y))) := by
            field_simp [hne, hfac0]
  have hint := TauCeti.Probability.integrable_gammaPDFReal (a := (K : ℝ)) (r := 2 * θ + μ)
    (by positivity) hr
  have hcompl :
      (∫ y in Set.Iic τ, ProbabilityTheory.gammaPDFReal K (2 * θ + μ) y) +
        (∫ y in Set.Ioi τ, ProbabilityTheory.gammaPDFReal K (2 * θ + μ) y) =
      ∫ y, ProbabilityTheory.gammaPDFReal K (2 * θ + μ) y := by
    simpa only [Set.compl_Iic] using integral_add_compl measurableSet_Iic hint
  have htot : (∫ y, ProbabilityTheory.gammaPDFReal K (2 * θ + μ) y) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (ProbabilityTheory.gammaPDFReal_nonneg (by positivity) hr))
      (ProbabilityTheory.measurable_gammaPDFReal _ _).aestronglyMeasurable]
    have hlin := ProbabilityTheory.lintegral_gammaPDF_eq_one (a := (K : ℝ)) (r := 2 * θ + μ)
      (by positivity) hr
    simp only [ProbabilityTheory.gammaPDF] at hlin
    rw [hlin, ENNReal.toReal_one]
  have hiic :
      (∫ y in Set.Iic τ, ProbabilityTheory.gammaPDFReal K (2 * θ + μ) y) =
        normIncompleteGamma ((2 * θ + μ) * τ) K := by
    rw [← ProbabilityTheory.cdf_gammaMeasure_eq_integral (by positivity) hr,
      TauCeti.Probability.cdf_gammaMeasure_eq (by positivity) hr, normIncompleteGamma]
  have h2 :
      (∫ y in Set.Ioi τ, Real.exp (-2 * θ * y) * ProbabilityTheory.gammaPDFReal K μ y) =
        (μ / (μ + 2 * θ)) ^ K * (1 - normIncompleteGamma ((2 * θ + μ) * τ) K) := by
    rw [h2_congr, integral_const_mul]
    congr 1
    linarith
  rw [erlangLaplaceThreshold, h1, h2]

/-- `erlangLaplaceThreshold` at `τ = 0` equals `(μ / (μ + 2 * θ)) ^ K`. -/
@[simp]
theorem erlangLaplaceThreshold_zero (K : ℕ) (μ θ : ℝ) :
    erlangLaplaceThreshold K μ θ 0 = (μ / (μ + 2 * θ)) ^ K := by
  simp [erlangLaplaceThreshold]

/-- `erlangLaplaceThreshold` is strictly positive for `μ > 0` and `θ > 0`. -/
theorem erlangLaplaceThreshold_pos (K : ℕ) {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) (τ : ℝ) :
    0 < erlangLaplaceThreshold K μ θ τ := by
  unfold erlangLaplaceThreshold
  have ht1 : 0 ≤ Real.exp (-2 * θ * τ) * normIncompleteGamma (μ * τ) K :=
    mul_nonneg (Real.exp_pos _).le (normIncompleteGamma_nonneg _ _)
  have ht2 : 0 < (μ / (μ + 2 * θ)) ^ K * (1 - normIncompleteGamma ((2 * θ + μ) * τ) K) :=
    mul_pos (pow_pos (div_pos hμ (by linarith)) K)
      (sub_pos.mpr (normIncompleteGamma_lt_one _ _))
  linarith

/-- `erlangLaplaceThreshold` is continuous in `τ`. -/
theorem continuous_erlangLaplaceThreshold (K : ℕ) (μ θ : ℝ) :
    Continuous (erlangLaplaceThreshold K μ θ) := by
  unfold erlangLaplaceThreshold
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((continuous_normIncompleteGamma K).comp (continuous_const.mul continuous_id))).add
    (continuous_const.mul (continuous_const.sub
      ((continuous_normIncompleteGamma K).comp (continuous_const.mul continuous_id))))

/-- Derivative of `erlangLaplaceThreshold K μ θ` at `τ > 0`. -/
theorem hasDerivAt_erlangLaplaceThreshold {K : ℕ} (hK : 1 ≤ K) {μ θ τ : ℝ}
    (hμ : 0 < μ) (hθ : 0 < θ) (hτ : 0 < τ) :
    HasDerivAt (erlangLaplaceThreshold K μ θ)
      (-2 * θ * Real.exp (-2 * θ * τ) * normIncompleteGamma (μ * τ) K) τ := by
  have hr : 0 < 2 * θ + μ := by linarith
  have hexp : HasDerivAt (fun t => Real.exp (-2 * θ * t)) (-2 * θ * Real.exp (-2 * θ * τ)) τ := by
    have hlin : HasDerivAt (fun t => -2 * θ * t) (-2 * θ) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-2 * θ)
    convert (Real.hasDerivAt_exp (-2 * θ * τ)).comp τ hlin using 1
    · ext t
      simp
    · ring
  have hlin1 : HasDerivAt (fun t => μ * t) μ τ := by
    simpa using (hasDerivAt_id τ).const_mul μ
  have hlin2 : HasDerivAt (fun t => (2 * θ + μ) * t) (2 * θ + μ) τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 * θ + μ)
  have hg1 := (hasDerivAt_normIncompleteGamma hK (mul_pos hμ hτ)).comp τ hlin1
  have hg2 := (hasDerivAt_normIncompleteGamma hK (mul_pos hr hτ)).comp τ hlin2
  have hd := (hexp.mul hg1).add ((hg2.const_sub 1).const_mul ((μ / (μ + 2 * θ)) ^ K))
  convert hd using 1
  · ext t
    simp [erlangLaplaceThreshold, mul_comm]
  · simp only [Function.comp_apply]
    have hM_sub : (K - 1) + 1 = K := Nat.sub_add_cancel hK
    have hsum_eq : μ + 2 * θ = 2 * θ + μ := add_comm μ (2 * θ)
    have hne : (2 * θ + μ) ^ K ≠ 0 := pow_ne_zero K hr.ne'
    have hfac0 : ((K - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_pow, hsum_eq, mul_pow, mul_pow]
    have hpow1 : μ * μ ^ (K - 1) = μ ^ K := by
      conv_rhs => rw [← hM_sub, pow_succ']
    have hpow2 : (2 * θ + μ) * (2 * θ + μ) ^ (K - 1) = (2 * θ + μ) ^ K := by
      conv_rhs => rw [← hM_sub, pow_succ']
    have hexp_split :
        Real.exp (-((2 * θ + μ) * τ)) = Real.exp (-2 * θ * τ) * Real.exp (-(μ * τ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split]
    calc
      -2 * θ * Real.exp (-2 * θ * τ) * normIncompleteGamma (μ * τ) K
          = -2 * θ * Real.exp (-2 * θ * τ) * normIncompleteGamma (μ * τ) K +
              (Real.exp (-2 * θ * τ) *
                (μ * μ ^ (K - 1) * τ ^ (K - 1) * Real.exp (-(μ * τ)) / ↑(K - 1).factorial) -
                μ ^ K / (2 * θ + μ) ^ K * ((2 * θ + μ) * (2 * θ + μ) ^ (K - 1) * τ ^ (K - 1) *
                  (Real.exp (-2 * θ * τ) * Real.exp (-(μ * τ))) / ↑(K - 1).factorial)) := by
            rw [hpow1, hpow2]
            have hcancel :
                Real.exp (-2 * θ * τ) *
                  (μ ^ K * τ ^ (K - 1) * Real.exp (-(μ * τ)) / ↑(K - 1).factorial) =
                μ ^ K / (2 * θ + μ) ^ K * ((2 * θ + μ) ^ K * τ ^ (K - 1) *
                  (Real.exp (-2 * θ * τ) * Real.exp (-(μ * τ))) / ↑(K - 1).factorial) := by
              field_simp [hne, hfac0]
            linarith
      _ = -2 * θ * Real.exp (-2 * θ * τ) * normIncompleteGamma (μ * τ) K +
            Real.exp (-2 * θ * τ) * (μ ^ (K - 1) * τ ^ (K - 1) * Real.exp (-(μ * τ)) /
              ↑(K - 1).factorial * μ) +
            μ ^ K / (2 * θ + μ) ^ K * -((2 * θ + μ) ^ (K - 1) * τ ^ (K - 1) *
              (Real.exp (-2 * θ * τ) * Real.exp (-(μ * τ))) /
              ↑(K - 1).factorial * (2 * θ + μ)) := by
            ring

/-- `erlangLaplaceThreshold K μ θ` is strictly decreasing on `[0, ∞)` for `K ≥ 1`, `μ > 0`,
and `θ > 0`. -/
theorem strictAntiOn_erlangLaplaceThreshold {K : ℕ} (hK : 1 ≤ K) {μ θ : ℝ}
    (hμ : 0 < μ) (hθ : 0 < θ) :
    StrictAntiOn (erlangLaplaceThreshold K μ θ) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (continuous_erlangLaplaceThreshold K μ θ).continuousOn fun τ hτ => ?_
  rw [interior_Ici] at hτ
  rw [(hasDerivAt_erlangLaplaceThreshold hK hμ hθ hτ).deriv]
  have hpos : 0 < 2 * θ * Real.exp (-2 * θ * τ) * normIncompleteGamma (μ * τ) K :=
    mul_pos (mul_pos (by linarith) (Real.exp_pos _))
      (TauCeti.regularizedGamma_pos (by positivity) (mul_pos hμ hτ))
  linarith

/-- `erlangLaplaceThreshold` is strictly less than `1` for `K ≥ 1`, `μ > 0`, `θ > 0`, and
`τ ≥ 0`. -/
theorem erlangLaplaceThreshold_lt_one {K : ℕ} (hK : 1 ≤ K) {μ θ τ : ℝ}
    (hμ : 0 < μ) (hθ : 0 < θ) (hτ : 0 ≤ τ) :
    erlangLaplaceThreshold K μ θ τ < 1 := by
  have hle : erlangLaplaceThreshold K μ θ τ ≤ erlangLaplaceThreshold K μ θ 0 :=
    (strictAntiOn_erlangLaplaceThreshold hK hμ hθ).antitoneOn le_rfl hτ hτ
  rw [erlangLaplaceThreshold_zero] at hle
  have hbase : μ / (μ + 2 * θ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hpow : (μ / (μ + 2 * θ)) ^ K < 1 :=
    pow_lt_one₀ (div_nonneg hμ.le (by linarith)) hbase (by omega)
  exact lt_of_le_of_lt hle hpow

/-! ### 4. Negative-binomial / geometric-Erlang mixtures for MAF and RR -/

/-- Negative-binomial probability mass `C(ρ - 1, K - 1) ε^{ρ - K} (1 - ε)^K` for total
transmission rounds `ρ ≥ K` (eq. (57)). -/
def negBinomWeight (K : ℕ) (ε : ℝ) (ρ : ℕ) : ℝ :=
  (Nat.choose (ρ - 1) (K - 1) : ℝ) * ε ^ (ρ - K) * (1 - ε) ^ K

/-- Expected waiting time `H(τ)` under Maximum Age First (MAF) scheduling (eq. (34)). -/
def mafExpectedWait (K : ℕ) (ε μ τ : ℝ) : ℝ :=
  ∑' m : ℕ, negBinomWeight K ε (K + m) * erlangTailWait (K + m) μ τ

/-- Definitional expansion of `mafExpectedWait`. -/
theorem mafExpectedWait_def (K : ℕ) (ε μ τ : ℝ) :
    mafExpectedWait K ε μ τ =
      ∑' m : ℕ, negBinomWeight K ε (K + m) * erlangTailWait (K + m) μ τ := rfl

/-- Epoch duration Laplace transform `F_k(τ)` under MAF scheduling (eq. (35)). -/
def mafEpochLaplace (K : ℕ) (ε μ θ τ : ℝ) : ℝ :=
  ∑' m : ℕ, negBinomWeight K ε (K + m) * erlangLaplaceThreshold (K + m) μ θ τ

/-- Definitional expansion of `mafEpochLaplace`. -/
theorem mafEpochLaplace_def (K : ℕ) (ε μ θ τ : ℝ) :
    mafEpochLaplace K ε μ θ τ =
      ∑' m : ℕ, negBinomWeight K ε (K + m) * erlangLaplaceThreshold (K + m) μ θ τ := rfl

/-- Epoch duration Laplace transform `F̃_k(τ)` under Round-Robin (RR) scheduling without erasure
feedback (eq. (78)). -/
def rrEpochLaplace (K : ℕ) (ε μ θ τ : ℝ) : ℝ :=
  ((1 - ε) * erlangLaplaceThreshold K μ θ τ) / (1 - ε * erlangLaplaceThreshold K μ θ τ)

/-- Definitional expansion of `rrEpochLaplace`. -/
theorem rrEpochLaplace_def (K : ℕ) (ε μ θ τ : ℝ) :
    rrEpochLaplace K ε μ θ τ =
      ((1 - ε) * erlangLaplaceThreshold K μ θ τ) /
        (1 - ε * erlangLaplaceThreshold K μ θ τ) := rfl

private lemma sum_range_choose_add (r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), Nat.choose (k + r) r) = Nat.choose (m + (r + 1)) (r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + (r + 1) = m + r + 1 := by omega
    have h2 : m + 1 + r = m + r + 1 := by omega
    have h3 : m + 1 + (r + 1) = m + r + 2 := by omega
    rw [h1, h2, h3, add_comm ((m + r + 1).choose (r + 1)), Nat.choose_succ_succ (m + r + 1) r]

private lemma hasSum_binomSeries (r : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    HasSum (fun m : ℕ => (Nat.choose (m + r) r : ℝ) * ε ^ m) ((1 - ε)⁻¹ ^ (r + 1)) := by
  induction r with
  | zero =>
    simpa only [Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one] using
      hasSum_geometric_of_lt_one hε0 hε1
  | succ r ih =>
    have hg := hasSum_geometric_of_lt_one hε0 hε1
    have hsum_prod :
        Summable fun x : ℕ × ℕ => ((Nat.choose (x.1 + r) r : ℝ) * ε ^ x.1) * ε ^ x.2 :=
      ih.summable.mul_of_nonneg hg.summable
        (fun m => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε0 m))
        (fun n => pow_nonneg hε0 n)
    have hsum_range :
        Summable fun m : ℕ =>
          ∑ k ∈ Finset.range (m + 1), (Nat.choose (k + r) r : ℝ) * ε ^ k * ε ^ (m - k) :=
      summable_sum_mul_range_of_summable_mul hsum_prod
    have htsum :
        (∑' m : ℕ, ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (k + r) r : ℝ) * ε ^ k * ε ^ (m - k)) = (1 - ε)⁻¹ ^ (r + 1 + 1) := by
      rw [← ih.summable.tsum_mul_tsum_eq_tsum_sum_range hg.summable hsum_prod,
        ih.tsum_eq, hg.tsum_eq]
      ring
    convert hsum_range.hasSum using 1
    · ext m
      have hsum :
          (∑ k ∈ Finset.range (m + 1),
            (Nat.choose (k + r) r : ℝ) * ε ^ k * ε ^ (m - k)) =
          ((∑ k ∈ Finset.range (m + 1), Nat.choose (k + r) r : ℕ) : ℝ) * ε ^ m := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkm]
      rw [hsum, sum_range_choose_add]
    · exact htsum.symm

private lemma negBinomWeight_eq {K : ℕ} (hK : 1 ≤ K) (ε : ℝ) (m : ℕ) :
    negBinomWeight K ε (K + m) =
      ((Nat.choose (m + (K - 1)) (K - 1) : ℝ) * ε ^ m) * (1 - ε) ^ K := by
  unfold negBinomWeight
  have hsub1 : K + m - 1 = m + (K - 1) := by omega
  have hsub2 : K + m - K = m := Nat.add_sub_cancel_left K m
  rw [hsub1, hsub2]

private lemma negBinomWeight_nonneg {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (m : ℕ) :
    0 ≤ negBinomWeight K ε (K + m) := by
  rw [negBinomWeight_eq hK]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε0 m))
    (pow_nonneg (sub_nonneg.mpr hε1.le) K)

private lemma negBinomWeight_zero_pos {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε1 : ε < 1) :
    0 < negBinomWeight K ε (K + 0) := by
  rw [negBinomWeight_eq hK, zero_add, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, one_mul]
  exact pow_pos (sub_pos.mpr hε1) K

private lemma summable_negBinomWeight {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Summable (fun m : ℕ => negBinomWeight K ε (K + m)) := by
  simpa only [← negBinomWeight_eq hK] using
    ((hasSum_binomSeries (K - 1) hε0 hε1).summable.mul_right ((1 - ε) ^ K))

private lemma tsum_negBinomWeight {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (∑' m : ℕ, negBinomWeight K ε (K + m)) = 1 := by
  have hs := ((hasSum_binomSeries (K - 1) hε0 hε1).mul_right ((1 - ε) ^ K)).tsum_eq
  have hsub : K - 1 + 1 = K := Nat.sub_add_cancel hK
  have hne : 1 - ε ≠ 0 := sub_ne_zero.mpr hε1.ne'
  simp only [← negBinomWeight_eq hK, hsub] at hs
  rw [hs, inv_pow, inv_mul_cancel₀ (pow_ne_zero K hne)]

/-- Summability of the MAF expected waiting series for `K ≥ 1`, `0 ≤ ε < 1`, `μ > 0`, and
`τ ≥ 0`. -/
theorem summable_negBinomWeight_mul_erlangTailWait {K : ℕ} (hK : 1 ≤ K) {ε μ τ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    Summable (fun m : ℕ => negBinomWeight K ε (K + m) * erlangTailWait (K + m) μ τ) := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    ((summable_negBinomWeight hK hε0 hε1).mul_right τ)
  · exact mul_nonneg (negBinomWeight_nonneg hK hε0 hε1 m)
      (erlangTailWait_nonneg (by omega) hμ hτ)
  · refine mul_le_mul_of_nonneg_left ?_ (negBinomWeight_nonneg hK hε0 hε1 m)
    unfold erlangTailWait
    have h1 : τ * normIncompleteGamma (μ * τ) (K + m) ≤ τ * 1 :=
      mul_le_mul_of_nonneg_left (normIncompleteGamma_lt_one _ _).le hτ
    have h2 : 0 ≤ (((K + m : ℕ) : ℝ) / μ) * normIncompleteGamma (μ * τ) (K + m + 1) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hμ.le) (normIncompleteGamma_nonneg _ _)
    linarith

/-- Summability of the MAF epoch Laplace series for `K ≥ 1`, `0 ≤ ε < 1`, `μ > 0`, `θ > 0`, and
`τ ≥ 0`. -/
theorem summable_negBinomWeight_mul_erlangLaplaceThreshold {K : ℕ} (hK : 1 ≤ K) {ε μ θ τ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : 0 < μ) (hθ : 0 < θ) (hτ : 0 ≤ τ) :
    Summable (fun m : ℕ => negBinomWeight K ε (K + m) * erlangLaplaceThreshold (K + m) μ θ τ) := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    (summable_negBinomWeight hK hε0 hε1)
  · exact mul_nonneg (negBinomWeight_nonneg hK hε0 hε1 m)
      (erlangLaplaceThreshold_pos (K + m) hμ hθ τ).le
  · exact mul_le_of_le_one_right (negBinomWeight_nonneg hK hε0 hε1 m)
      (erlangLaplaceThreshold_lt_one (by omega) hμ hθ hτ).le

/-- `mafExpectedWait` vanishes at `τ = 0`. -/
@[simp]
theorem mafExpectedWait_zero (K : ℕ) (ε μ : ℝ) : mafExpectedWait K ε μ 0 = 0 := by
  simp [mafExpectedWait]

/-- `mafExpectedWait` is nonnegative for `K ≥ 1`, `0 ≤ ε < 1`, `μ > 0`, and `τ ≥ 0`. -/
theorem mafExpectedWait_nonneg {K : ℕ} (hK : 1 ≤ K) {ε μ τ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    0 ≤ mafExpectedWait K ε μ τ :=
  tsum_nonneg fun m =>
    mul_nonneg (negBinomWeight_nonneg hK hε0 hε1 m) (erlangTailWait_nonneg (by omega) hμ hτ)

/-- `mafExpectedWait K ε μ` is strictly increasing on `[0, ∞)` for `K ≥ 1`, `0 ≤ ε < 1`, and
`μ > 0`. -/
theorem strictMonoOn_mafExpectedWait {K : ℕ} (hK : 1 ≤ K) {ε μ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : 0 < μ) :
    StrictMonoOn (mafExpectedWait K ε μ) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  refine Summable.tsum_lt_tsum (i := 0) (fun m => ?_) ?_
    (summable_negBinomWeight_mul_erlangTailWait hK hε0 hε1 hμ hτ₁)
    (summable_negBinomWeight_mul_erlangTailWait hK hε0 hε1 hμ hτ₂)
  · exact mul_le_mul_of_nonneg_left
      ((strictMonoOn_erlangTailWait (by omega) hμ).monotoneOn hτ₁ hτ₂ hlt.le)
      (negBinomWeight_nonneg hK hε0 hε1 m)
  · exact mul_lt_mul_of_pos_left
      (strictMonoOn_erlangTailWait (by omega) hμ hτ₁ hτ₂ hlt)
      (negBinomWeight_zero_pos hK hε1)

/-- `mafExpectedWait K ε μ` is continuous on `[0, ∞)` for `K ≥ 1`, `0 ≤ ε < 1`, and `μ > 0`. -/
theorem continuousOn_mafExpectedWait {K : ℕ} (hK : 1 ≤ K) {ε μ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : 0 < μ) :
    ContinuousOn (mafExpectedWait K ε μ) (Set.Ici 0) := by
  intro τ hτ
  have hT : τ < τ + 1 := lt_add_one τ
  have hcont_Icc : ContinuousOn (mafExpectedWait K ε μ) (Set.Icc 0 (τ + 1)) := by
    refine continuousOn_tsum
      (fun m => (continuous_const.mul (continuous_erlangTailWait (K + m) μ)).continuousOn)
      ((summable_negBinomWeight hK hε0 hε1).mul_right (τ + 1)) fun m x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (negBinomWeight_nonneg hK hε0 hε1 m)
      (erlangTailWait_nonneg (by omega) hμ hx.1))]
    refine mul_le_mul_of_nonneg_left ?_ (negBinomWeight_nonneg hK hε0 hε1 m)
    unfold erlangTailWait
    have h1 : x * normIncompleteGamma (μ * x) (K + m) ≤ (τ + 1) * 1 :=
      mul_le_mul hx.2 (normIncompleteGamma_lt_one _ _).le (normIncompleteGamma_nonneg _ _)
        (by linarith [mem_Ici.mp hτ])
    have h2 : 0 ≤ (((K + m : ℕ) : ℝ) / μ) * normIncompleteGamma (μ * x) (K + m + 1) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hμ.le) (normIncompleteGamma_nonneg _ _)
    linarith
  refine (hcont_Icc.continuousWithinAt ⟨mem_Ici.mp hτ, hT.le⟩).mono_of_mem_nhdsWithin ?_
  exact Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hT))
    fun x hx => ⟨mem_Ici.mp hx.1, le_of_lt (mem_Iio.mp hx.2)⟩

/-- `mafExpectedWait K ε μ τ → ∞` as `τ → ∞` for `K ≥ 1`, `0 ≤ ε < 1`, and `μ > 0`. -/
theorem tendsto_mafExpectedWait_atTop {K : ℕ} (hK : 1 ≤ K) {ε μ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : 0 < μ) :
    Tendsto (mafExpectedWait K ε μ) atTop atTop := by
  have hlower : ∀ᶠ τ in atTop,
      negBinomWeight K ε (K + 0) * erlangTailWait K μ τ ≤ mafExpectedWait K ε μ τ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    unfold mafExpectedWait
    simpa only [add_zero] using
      (summable_negBinomWeight_mul_erlangTailWait hK hε0 hε1 hμ hτ).le_tsum 0 fun m _ =>
        mul_nonneg (negBinomWeight_nonneg hK hε0 hε1 m)
          (erlangTailWait_nonneg (by omega) hμ hτ)
  exact tendsto_atTop_mono' atTop hlower
    ((tendsto_erlangTailWait_atTop hK hμ).const_mul_atTop (negBinomWeight_zero_pos hK hε1))

/-- At zero erasure probability `ε = 0`, `mafExpectedWait` reduces to `erlangTailWait`. -/
theorem mafExpectedWait_zero_erasure (K : ℕ) (μ τ : ℝ) :
    mafExpectedWait K 0 μ τ = erlangTailWait K μ τ := by
  unfold mafExpectedWait
  rw [tsum_eq_single 0]
  · simp [negBinomWeight]
  · intro m hm
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    simp [negBinomWeight, zero_pow (Nat.ne_of_gt hm1)]

/-- `mafEpochLaplace` is strictly positive for `K ≥ 1`, `0 ≤ ε < 1`, `μ > 0`, `θ > 0`, and
`τ ≥ 0`. -/
theorem mafEpochLaplace_pos {K : ℕ} (hK : 1 ≤ K) {ε μ θ τ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : 0 < μ) (hθ : 0 < θ) (hτ : 0 ≤ τ) :
    0 < mafEpochLaplace K ε μ θ τ := by
  refine (summable_negBinomWeight_mul_erlangLaplaceThreshold hK hε0 hε1 hμ hθ hτ).tsum_pos
    (fun m => mul_nonneg (negBinomWeight_nonneg hK hε0 hε1 m)
      (erlangLaplaceThreshold_pos (K + m) hμ hθ τ).le) 0 ?_
  exact mul_pos (negBinomWeight_zero_pos hK hε1)
    (erlangLaplaceThreshold_pos (K + 0) hμ hθ τ)

/-- `mafEpochLaplace` is strictly less than `1` for `K ≥ 1`, `0 ≤ ε < 1`, `μ > 0`, `θ > 0`, and
`τ ≥ 0`. -/
theorem mafEpochLaplace_lt_one {K : ℕ} (hK : 1 ≤ K) {ε μ θ τ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : 0 < μ) (hθ : 0 < θ) (hτ : 0 ≤ τ) :
    mafEpochLaplace K ε μ θ τ < 1 := by
  calc
    mafEpochLaplace K ε μ θ τ < ∑' m : ℕ, negBinomWeight K ε (K + m) := by
      refine Summable.tsum_lt_tsum (i := 0) (fun m => ?_) ?_
        (summable_negBinomWeight_mul_erlangLaplaceThreshold hK hε0 hε1 hμ hθ hτ)
        (summable_negBinomWeight hK hε0 hε1)
      · exact mul_le_of_le_one_right (negBinomWeight_nonneg hK hε0 hε1 m)
          (erlangLaplaceThreshold_lt_one (by omega) hμ hθ hτ).le
      · exact mul_lt_of_lt_one_right (negBinomWeight_zero_pos hK hε1)
          (erlangLaplaceThreshold_lt_one (by omega) hμ hθ hτ)
    _ = 1 := tsum_negBinomWeight hK hε0 hε1

/-- `mafEpochLaplace K ε μ θ` is strictly decreasing on `[0, ∞)` for `K ≥ 1`, `0 ≤ ε < 1`,
`μ > 0`, and `θ > 0`. -/
theorem strictAntiOn_mafEpochLaplace {K : ℕ} (hK : 1 ≤ K) {ε μ θ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : 0 < μ) (hθ : 0 < θ) :
    StrictAntiOn (mafEpochLaplace K ε μ θ) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  refine Summable.tsum_lt_tsum (i := 0) (fun m => ?_) ?_
    (summable_negBinomWeight_mul_erlangLaplaceThreshold hK hε0 hε1 hμ hθ hτ₂)
    (summable_negBinomWeight_mul_erlangLaplaceThreshold hK hε0 hε1 hμ hθ hτ₁)
  · exact mul_le_mul_of_nonneg_left
      ((strictAntiOn_erlangLaplaceThreshold (by omega) hμ hθ).antitoneOn hτ₁ hτ₂ hlt.le)
      (negBinomWeight_nonneg hK hε0 hε1 m)
  · exact mul_lt_mul_of_pos_left
      (strictAntiOn_erlangLaplaceThreshold (by omega) hμ hθ hτ₁ hτ₂ hlt)
      (negBinomWeight_zero_pos hK hε1)

/-- `mafEpochLaplace K ε μ θ` is continuous on `[0, ∞)` for `K ≥ 1`, `0 ≤ ε < 1`, `μ > 0`, and
`θ > 0`. -/
theorem continuousOn_mafEpochLaplace {K : ℕ} (hK : 1 ≤ K) {ε μ θ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : 0 < μ) (hθ : 0 < θ) :
    ContinuousOn (mafEpochLaplace K ε μ θ) (Set.Ici 0) := by
  intro τ hτ
  have hT : τ < τ + 1 := lt_add_one τ
  have hcont_Icc : ContinuousOn (mafEpochLaplace K ε μ θ) (Set.Icc 0 (τ + 1)) := by
    refine continuousOn_tsum
      (fun m => (continuous_const.mul (continuous_erlangLaplaceThreshold (K + m) μ θ)).continuousOn)
      (summable_negBinomWeight hK hε0 hε1) fun m x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (negBinomWeight_nonneg hK hε0 hε1 m)
      (erlangLaplaceThreshold_pos (K + m) hμ hθ x).le)]
    exact mul_le_of_le_one_right (negBinomWeight_nonneg hK hε0 hε1 m)
      (erlangLaplaceThreshold_lt_one (by omega) hμ hθ hx.1).le
  refine (hcont_Icc.continuousWithinAt ⟨mem_Ici.mp hτ, hT.le⟩).mono_of_mem_nhdsWithin ?_
  exact Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hT))
    fun x hx => ⟨mem_Ici.mp hx.1, le_of_lt (mem_Iio.mp hx.2)⟩

/-- At zero erasure probability `ε = 0`, `mafEpochLaplace` agrees with `rrEpochLaplace`. -/
theorem mafEpochLaplace_zero_erasure (K : ℕ) (μ θ τ : ℝ) :
    mafEpochLaplace K 0 μ θ τ = rrEpochLaplace K 0 μ θ τ := by
  unfold mafEpochLaplace rrEpochLaplace
  rw [tsum_eq_single 0]
  · simp [negBinomWeight]
  · intro m hm
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    simp [negBinomWeight, zero_pow (Nat.ne_of_gt hm1)]

/-! ### 5. Generalized right-continuous threshold inverse -/

/-- Generalized right-continuous threshold inverse `f⁻¹(y) = inf {x ≥ 0 | y ≤ f(x)}` on `[0, ∞)`. -/
def thresholdInv (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ y ≤ f x}

/-- Below or at `f 0`, the generalized threshold inverse equals `0`. -/
theorem thresholdInv_eq_zero_of_le {f : ℝ → ℝ} {y : ℝ} (hy : y ≤ f 0) :
    thresholdInv f y = 0 := by
  unfold thresholdInv
  have hmem : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ y ≤ f x} := ⟨le_rfl, hy⟩
  have hbdd : BddBelow {x : ℝ | 0 ≤ x ∧ y ≤ f x} := ⟨0, fun _ hx => hx.1⟩
  exact le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨0, hmem⟩ fun _ hx => hx.1)

/-- For a continuous, strictly increasing function `f` on `[0, ∞)`, `thresholdInv f y` is a
nonnegative right inverse of `f` on the attainable range `{y | f 0 ≤ y ∧ ∃ x ≥ 0, y ≤ f x}`. -/
theorem apply_thresholdInv_eq {f : ℝ → ℝ} {y : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hy0 : f 0 ≤ y) (hy_top : ∃ x ≥ 0, y ≤ f x) :
    0 ≤ thresholdInv f y ∧ f (thresholdInv f y) = y := by
  obtain ⟨x₀, hx₀, hyx₀⟩ := hy_top
  have hS_ne : ({x : ℝ | 0 ≤ x ∧ y ≤ f x}).Nonempty := ⟨x₀, hx₀, hyx₀⟩
  have hS_bdd : BddBelow {x : ℝ | 0 ≤ x ∧ y ≤ f x} := ⟨0, fun _ hx => hx.1⟩
  have hcont_Icc : ContinuousOn f (Set.Icc 0 x₀) := hf_cont.mono Set.Icc_subset_Ici_self
  obtain ⟨c, hcIcc, hfc⟩ := intermediate_value_Icc hx₀ hcont_Icc ⟨hy0, hyx₀⟩
  have hcS : c ∈ {x : ℝ | 0 ≤ x ∧ y ≤ f x} := ⟨hcIcc.1, hfc.ge⟩
  have hle_c : thresholdInv f y ≤ c := csInf_le hS_bdd hcS
  have hc_le : c ≤ thresholdInv f y := by
    refine le_csInf hS_ne fun x hx => ?_
    by_contra hlt
    push Not at hlt
    have hfx : f x < f c := hf_mono hx.1 hcIcc.1 hlt
    linarith [hx.2]
  have heq : thresholdInv f y = c := le_antisymm hle_c hc_le
  exact ⟨heq ▸ hcIcc.1, heq ▸ hfc⟩

/-- Left inverse identity `thresholdInv f (f x) = x` for `x ≥ 0` when `f` is strictly increasing on
`[0, ∞)`. -/
theorem thresholdInv_apply {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Set.Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    thresholdInv f (f x) = x := by
  unfold thresholdInv
  have hmem : x ∈ {z : ℝ | 0 ≤ z ∧ f x ≤ f z} := ⟨hx, le_rfl⟩
  have hbdd : BddBelow {z : ℝ | 0 ≤ z ∧ f x ≤ f z} := ⟨0, fun _ hz => hz.1⟩
  refine le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨x, hmem⟩ fun z hz => ?_)
  by_contra hlt
  push Not at hlt
  have hfz : f z < f x := hf_mono hz.1 hx hlt
  linarith [hz.2]

/-- `thresholdInv f` is strictly increasing on `{y | f 0 ≤ y ∧ ∃ x ≥ 0, y ≤ f x}` when `f` is
continuous and strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_thresholdInv {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : StrictMonoOn f (Set.Ici 0)) :
    StrictMonoOn (thresholdInv f) {y : ℝ | f 0 ≤ y ∧ ∃ x ≥ 0, y ≤ f x} := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨hx₁, hfx₁⟩ := apply_thresholdInv_eq hf_cont hf_mono hy₁.1 hy₁.2
  obtain ⟨hx₂, hfx₂⟩ := apply_thresholdInv_eq hf_cont hf_mono hy₂.1 hy₂.2
  by_contra hle
  push Not at hle
  have hfle : f (thresholdInv f y₂) ≤ f (thresholdInv f y₁) := hf_mono.monotoneOn hx₂ hx₁ hle
  linarith

/-- `thresholdInv f` is strictly increasing on `[f 0, ∞)` when `f` is continuous, strictly
increasing on `[0, ∞)`, and diverges to `∞`. -/
theorem strictMonoOn_thresholdInv_Ici {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_top : Tendsto f atTop atTop) :
    StrictMonoOn (thresholdInv f) (Set.Ici (f 0)) := by
  refine (strictMonoOn_thresholdInv hf_cont hf_mono).mono fun y hy => ⟨hy, ?_⟩
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp
    ((hf_top.eventually_ge_atTop y).and (eventually_ge_atTop (0 : ℝ)))
  exact ⟨x, (hx x le_rfl).2, (hx x le_rfl).1⟩

end Papers.arxiv_2303_13485

end
