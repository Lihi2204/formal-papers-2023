module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "A Stochastic Differential
   Equation For Laser Propagation In Medias With Random Gaussian Absorption Coefficients: A
   Modified Beer's Law Solution Via A Van Kampen Cluster Expansion", arXiv:2301.12752 (v2),
   https://arxiv.org/abs/2301.12752. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2301_12752.GaussianCorrelation

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Bargmann–Fock Realization of the Gaussian Spatial Random Field

This module constructs an explicit, sample-continuous, centered Gaussian random field on `ℝ`
realizing the Gaussian spatial correlation kernel
`gaussianCorrelationKernel C ζ Z₁ Z₂ = C * exp(-|Z₁ - Z₂|^2 / ζ^2)` of `arXiv:2301.12752v2`
(Section 2, Definition 2.1(2), `LASERTEXNTNUPDATE.tex:198-204`) under standard Lean axioms.

## Construction

On the infinite product probability space `(ℕ → ℝ, bargmannFockMeasure)` of i.i.d. standard normal
coordinates `gaussianReal 0 1`, define the deterministic Bargmann–Fock basis functions
`bargmannFockBasis C ζ n Z = √C * √(2^n / n!) * (Z / ζ)^n * exp(-(Z / ζ)^2)`
and set `bargmannFockField C ζ Z ω = ∑' n, bargmannFockBasis C ζ n Z * ω n` on the full-measure
event `Summable (fun n ↦ ω n ^ 2 / (n + 1)^2)` (and `0` on its null complement).

- **Reproducing kernel identity**: `hasSum_bargmannFockBasis_mul` and
  `tsum_bargmannFockBasis_mul` verify that
  `∑' n, bargmannFockBasis C ζ n Z₁ * bargmannFockBasis C ζ n Z₂ =`
  `gaussianCorrelationKernel C ζ Z₁ Z₂`.
- **Sample continuity**: `continuous_bargmannFockField` proves via uniform Weierstrass M-test
  bounds on compact intervals `[-R, R]` that every realization `Z ↦ bargmannFockField C ζ Z ω` is
  continuous on `ℝ`.
- **Gaussian law and moments**: approximating finite linear combinations by finite partial sums
  and passing to the limit via characteristic functions yields the exact centered Gaussian law of
  every finite linear functional, establishing `IsCenteredGaussianField`
  (`isCenteredGaussianField_bargmannFock`) and the existence witness
  `exists_isCenteredGaussianField_gaussianKernel`.

## Main declarations

- `bargmannFockMeasure`, `isProbabilityMeasure_bargmannFockMeasure`: i.i.d. standard Gaussian
  product probability measure on `ℕ → ℝ`.
- `bargmannFockBasis`, `hasSum_bargmannFockBasis_mul`, `tsum_bargmannFockBasis_mul`:
  Bargmann–Fock basis functions and their reproducing kernel identity.
- `bargmannFockField`, `ae_summable_sq_div_nat_add_one_sq`, `continuous_bargmannFockField`:
  the sample-continuous Bargmann–Fock random field.
- `isCenteredGaussianField_bargmannFock`, `exists_isCenteredGaussianField_gaussianKernel`:
  realization of `IsCenteredGaussianField` for `gaussianCorrelationKernel C ζ`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology Nat NNReal ENNReal

namespace Papers.arxiv_2301_12752

/-! ### 1. Product Gaussian Measure and Deterministic Basis -/

/-- The canonical product probability measure of i.i.d. standard normal coordinates on `ℕ → ℝ`. -/
def bargmannFockMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

theorem bargmannFockMeasure_def :
    bargmannFockMeasure = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by
  unfold bargmannFockMeasure
  rfl

/-- `bargmannFockMeasure` is a probability measure. -/
theorem isProbabilityMeasure_bargmannFockMeasure :
    IsProbabilityMeasure bargmannFockMeasure := by
  rw [bargmannFockMeasure_def]
  infer_instance

/-- The `n`-th deterministic Bargmann–Fock basis function for amplitude `C` and correlation length
`zeta`: `√C * √(2^n / n!) * (Z / zeta)^n * exp(-(Z / zeta)^2)`. -/
def bargmannFockBasis (C zeta : ℝ) (n : ℕ) (Z : ℝ) : ℝ :=
  √C * √((2 : ℝ) ^ n / (n ! : ℝ)) * (Z / zeta) ^ n * Real.exp (-(Z / zeta) ^ 2)

theorem bargmannFockBasis_def (C zeta : ℝ) (n : ℕ) (Z : ℝ) :
    bargmannFockBasis C zeta n Z =
      √C * √((2 : ℝ) ^ n / (n ! : ℝ)) * (Z / zeta) ^ n * Real.exp (-(Z / zeta) ^ 2) := by
  unfold bargmannFockBasis
  rfl

/-- Each Bargmann–Fock basis function is continuous in the spatial coordinate `Z`. -/
@[fun_prop]
theorem continuous_bargmannFockBasis (C zeta : ℝ) (n : ℕ) :
    Continuous (fun Z : ℝ ↦ bargmannFockBasis C zeta n Z) := by
  simp only [bargmannFockBasis_def]
  fun_prop

/-- Reproducing kernel `HasSum` identity for the Bargmann–Fock basis: for `0 ≤ C`, the series
`∑' n, φ_n(Z₁) φ_n(Z₂)` converges to `gaussianCorrelationKernel C zeta Z₁ Z₂`. -/
theorem hasSum_bargmannFockBasis_mul {C : ℝ} (hC : 0 ≤ C) (zeta Z₁ Z₂ : ℝ) :
    HasSum (fun n : ℕ ↦ bargmannFockBasis C zeta n Z₁ * bargmannFockBasis C zeta n Z₂)
      (gaussianCorrelationKernel C zeta Z₁ Z₂) := by
  have hexp : HasSum (fun n : ℕ ↦ (2 * (Z₁ / zeta) * (Z₂ / zeta)) ^ n / (n ! : ℝ))
      (Real.exp (2 * (Z₁ / zeta) * (Z₂ / zeta))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2 * (Z₁ / zeta) * (Z₂ / zeta))
  have hmul := hexp.mul_left (C * Real.exp (-(Z₁ / zeta) ^ 2) * Real.exp (-(Z₂ / zeta) ^ 2))
  have hterm : ∀ n : ℕ,
      C * Real.exp (-(Z₁ / zeta) ^ 2) * Real.exp (-(Z₂ / zeta) ^ 2) *
        ((2 * (Z₁ / zeta) * (Z₂ / zeta)) ^ n / (n ! : ℝ)) =
      bargmannFockBasis C zeta n Z₁ * bargmannFockBasis C zeta n Z₂ := by
    intro n
    simp only [bargmannFockBasis_def]
    have hsqrtC : √C * √C = C := Real.mul_self_sqrt hC
    have hsqrtFac : √((2 : ℝ) ^ n / (n ! : ℝ)) * √((2 : ℝ) ^ n / (n ! : ℝ)) =
        (2 : ℝ) ^ n / (n ! : ℝ) := Real.mul_self_sqrt (by positivity)
    calc
      C * Real.exp (-(Z₁ / zeta) ^ 2) * Real.exp (-(Z₂ / zeta) ^ 2) *
          ((2 * (Z₁ / zeta) * (Z₂ / zeta)) ^ n / (n ! : ℝ))
          = (√C * √C) * ((2 : ℝ) ^ n / (n ! : ℝ)) * ((Z₁ / zeta) ^ n * (Z₂ / zeta) ^ n) *
              (Real.exp (-(Z₁ / zeta) ^ 2) * Real.exp (-(Z₂ / zeta) ^ 2)) := by
            rw [hsqrtC]
            ring
      _ = (√C * √C) * (√((2 : ℝ) ^ n / (n ! : ℝ)) * √((2 : ℝ) ^ n / (n ! : ℝ))) *
            ((Z₁ / zeta) ^ n * (Z₂ / zeta) ^ n) *
            (Real.exp (-(Z₁ / zeta) ^ 2) * Real.exp (-(Z₂ / zeta) ^ 2)) := by
            rw [hsqrtFac]
      _ = (√C * √((2 : ℝ) ^ n / (n ! : ℝ)) * (Z₁ / zeta) ^ n * Real.exp (-(Z₁ / zeta) ^ 2)) *
            (√C * √((2 : ℝ) ^ n / (n ! : ℝ)) * (Z₂ / zeta) ^ n * Real.exp (-(Z₂ / zeta) ^ 2)) := by
            ring
  have hsum_eq :
      C * Real.exp (-(Z₁ / zeta) ^ 2) * Real.exp (-(Z₂ / zeta) ^ 2) *
        Real.exp (2 * (Z₁ / zeta) * (Z₂ / zeta)) =
      gaussianCorrelationKernel C zeta Z₁ Z₂ := by
    rw [gaussianCorrelationKernel_def, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    rw [sq_abs]
    ring
  simpa only [hterm, hsum_eq] using hmul

/-- Reproducing kernel `tsum` identity for the Bargmann–Fock basis. -/
theorem tsum_bargmannFockBasis_mul {C : ℝ} (hC : 0 ≤ C) (zeta Z₁ Z₂ : ℝ) :
    ∑' n : ℕ, bargmannFockBasis C zeta n Z₁ * bargmannFockBasis C zeta n Z₂ =
      gaussianCorrelationKernel C zeta Z₁ Z₂ :=
  (hasSum_bargmannFockBasis_mul hC zeta Z₁ Z₂).tsum_eq

/-! ### 2. Full-Measure Sample Space and Uniform Convergence -/

private lemma nat_add_one_sq_le_four_pow (n : ℕ) : ((n + 1 : ℝ) ^ 2) ≤ (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hstep : ((k + 1 + 1 : ℝ) ^ 2) ≤ 4 * ((k + 1 : ℝ) ^ 2) := by nlinarith
    calc
      (((k + 1 : ℕ) + 1 : ℝ) ^ 2) = ((k + 1 + 1 : ℝ) ^ 2) := by push_cast; ring
      _ ≤ 4 * ((k + 1 : ℝ) ^ 2) := hstep
      _ ≤ 4 * (4 : ℝ) ^ k := by linarith
      _ = (4 : ℝ) ^ (k + 1) := by ring

private lemma summable_one_div_nat_add_one_sq :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
  have h : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ (2 : ℕ))) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h.comp_injective Nat.succ_injective

private lemma summable_majorant (A : ℝ) (hA : 0 ≤ A) :
    Summable (fun n : ℕ ↦ √((2 : ℝ) ^ n / (n ! : ℝ)) * A ^ n * (n + 1 : ℝ)) := by
  have hexp : Summable (fun n : ℕ ↦ (32 * A ^ 2) ^ n / (n ! : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp (32 * A ^ 2)).summable
  have hdom : Summable (fun n : ℕ ↦
      ((32 * A ^ 2) ^ n / (n ! : ℝ) + (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) / 2) :=
    (hexp.add summable_one_div_nat_add_one_sq).div_const 2
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hdom
  let a : ℝ := √((2 : ℝ) ^ n / (n ! : ℝ)) * A ^ n * ((n + 1 : ℝ) ^ 2)
  let b : ℝ := (1 : ℝ) / (n + 1 : ℝ)
  have hab : √((2 : ℝ) ^ n / (n ! : ℝ)) * A ^ n * (n + 1 : ℝ) = a * b := by
    simp only [a, b]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn]
  have hamgm : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith [sq_nonneg (a - b)]
  have ha2 : a ^ 2 ≤ (32 * A ^ 2) ^ n / (n ! : ℝ) := by
    have hsq_sqrt : (√((2 : ℝ) ^ n / (n ! : ℝ))) ^ 2 = (2 : ℝ) ^ n / (n ! : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hpow4 : ((n + 1 : ℝ) ^ 2) ^ 2 ≤ (16 : ℝ) ^ n := by
      have h4 := nat_add_one_sq_le_four_pow n
      have hsq := pow_le_pow_left₀ (by positivity) h4 2
      calc
        ((n + 1 : ℝ) ^ 2) ^ 2 ≤ ((4 : ℝ) ^ n) ^ 2 := hsq
        _ = (16 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrew : a ^ 2 = ((2 : ℝ) ^ n / (n ! : ℝ)) * (A ^ 2) ^ n * ((n + 1 : ℝ) ^ 2) ^ 2 := by
      simp only [a, mul_pow, hsq_sqrt]
      rw [← pow_mul, mul_comm n 2, pow_mul]
    rw [hrew]
    calc
      ((2 : ℝ) ^ n / (n ! : ℝ)) * (A ^ 2) ^ n * ((n + 1 : ℝ) ^ 2) ^ 2
          ≤ ((2 : ℝ) ^ n / (n ! : ℝ)) * (A ^ 2) ^ n * (16 : ℝ) ^ n := by
            exact mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ = (32 * A ^ 2) ^ n / (n ! : ℝ) := by
            have h216 : (2 : ℝ) ^ n * (16 : ℝ) ^ n = (32 : ℝ) ^ n := by
              rw [← mul_pow]; norm_num
            have h32 : (32 * A ^ 2 : ℝ) ^ n = (32 : ℝ) ^ n * (A ^ 2) ^ n := mul_pow 32 (A ^ 2) n
            rw [h32, ← h216]
            ring
  have hb2 : b ^ 2 = (1 : ℝ) / ((n + 1 : ℝ) ^ 2) := by
    simp only [b, one_div, inv_pow]
  rw [hab]
  linarith

/-- Under `bargmannFockMeasure`, the weighted square series `∑' n, ω n ^ 2 / (n + 1)^2` converges
almost surely. -/
theorem ae_summable_sq_div_nat_add_one_sq :
    ∀ᵐ ω ∂bargmannFockMeasure, Summable (fun n : ℕ ↦ ω n ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
  have hprob : IsProbabilityMeasure bargmannFockMeasure := isProbabilityMeasure_bargmannFockMeasure
  have hmeas_n : ∀ n : ℕ,
      Measurable (fun ω : ℕ → ℝ ↦ ENNReal.ofReal (ω n ^ 2 / ((n + 1 : ℝ) ^ 2))) := fun n ↦
    ENNReal.measurable_ofReal.comp
      (((measurable_pi_apply n).pow_const 2).div_const _)
  have hlint :
      ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (ω n ^ 2 / ((n + 1 : ℝ) ^ 2)) ∂bargmannFockMeasure < ⊤ := by
    rw [lintegral_tsum (fun n ↦ (hmeas_n n).aemeasurable)]
    have hterm : ∀ n : ℕ,
        ∫⁻ ω, ENNReal.ofReal (ω n ^ 2 / ((n + 1 : ℝ) ^ 2)) ∂bargmannFockMeasure =
          ENNReal.ofReal ((1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
      intro n
      have hmap : bargmannFockMeasure.map (fun ω : ℕ → ℝ ↦ ω n) = gaussianReal 0 1 := by
        rw [bargmannFockMeasure_def]
        exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussianReal 0 1) n
      have h1 :
          ∫⁻ ω, ENNReal.ofReal (ω n ^ 2 / ((n + 1 : ℝ) ^ 2)) ∂bargmannFockMeasure =
            ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 / ((n + 1 : ℝ) ^ 2)) ∂gaussianReal 0 1 := by
        rw [← hmap, lintegral_map (by fun_prop) (measurable_pi_apply n)]
      rw [h1]
      have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
        simpa [sq] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      have hint : Integrable (fun x : ℝ ↦ x ^ 2 / ((n + 1 : ℝ) ^ 2)) (gaussianReal 0 1) :=
        hint_sq.div_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
        integral_div, TauCeti.Probability.integral_sq_gaussianReal]
      norm_num
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_one_div_nat_add_one_sq]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hmeas_n) hlint.ne] with ω hω
  refine summable_of_sum_le (fun _ ↦ by positivity) (c := (∑' n : ℕ,
    ENNReal.ofReal (ω n ^ 2 / ((n + 1 : ℝ) ^ 2))).toReal) fun s ↦ ?_
  have hsum_le :
      ENNReal.ofReal (∑ n ∈ s, ω n ^ 2 / ((n + 1 : ℝ) ^ 2)) ≤
        ∑' n : ℕ, ENNReal.ofReal (ω n ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    exact sum_le_tsum s
  have := ENNReal.toReal_mono hω.ne hsum_le
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity)] at this

/-! ### 3. The Bargmann–Fock Random Field and Sample Continuity -/

/-- The Bargmann–Fock Gaussian random field on `ℝ` with amplitude `C` and correlation length
`zeta`: equal to `∑' n, bargmannFockBasis C zeta n Z * ω n` on the full-measure event where
`ω n ^ 2 / (n + 1)^2` is summable, and `0` on its null complement. -/
def bargmannFockField (C zeta : ℝ) (Z : ℝ) (ω : ℕ → ℝ) : ℝ :=
  @ite ℝ (Summable (fun n : ℕ ↦ ω n ^ 2 / ((n + 1 : ℝ) ^ 2))) (Classical.propDecidable _)
    (∑' n : ℕ, bargmannFockBasis C zeta n Z * ω n) 0

theorem bargmannFockField_def (C zeta : ℝ) (Z : ℝ) (ω : ℕ → ℝ) :
    bargmannFockField C zeta Z ω =
      @ite ℝ (Summable (fun n : ℕ ↦ ω n ^ 2 / ((n + 1 : ℝ) ^ 2))) (Classical.propDecidable _)
        (∑' n : ℕ, bargmannFockBasis C zeta n Z * ω n) 0 := by
  unfold bargmannFockField
  rfl

private lemma bargmannFockField_of_summable (C zeta Z : ℝ) {ω : ℕ → ℝ}
    (hω : Summable (fun n : ℕ ↦ ω n ^ 2 / ((n + 1 : ℝ) ^ 2))) :
    bargmannFockField C zeta Z ω = ∑' n : ℕ, bargmannFockBasis C zeta n Z * ω n := by
  classical
  rw [bargmannFockField_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hω).elim

private lemma bargmannFockField_of_not_summable (C zeta Z : ℝ) {ω : ℕ → ℝ}
    (hω : ¬ Summable (fun n : ℕ ↦ ω n ^ 2 / ((n + 1 : ℝ) ^ 2))) :
    bargmannFockField C zeta Z ω = 0 := by
  classical
  rw [bargmannFockField_def]
  exact ite_eq_right_iff.mpr fun h ↦ (hω h).elim

private lemma abs_coord_le_of_summable {ω : ℕ → ℝ}
    (hω : Summable (fun n : ℕ ↦ ω n ^ 2 / ((n + 1 : ℝ) ^ 2))) (n : ℕ) :
    |ω n| ≤ (n + 1 : ℝ) * √(∑' k : ℕ, ω k ^ 2 / ((k + 1 : ℝ) ^ 2)) := by
  have hle : ω n ^ 2 / ((n + 1 : ℝ) ^ 2) ≤ ∑' k : ℕ, ω k ^ 2 / ((k + 1 : ℝ) ^ 2) :=
    hω.le_tsum n (fun _ _ ↦ by positivity)
  have hsq : (|ω n| / (n + 1 : ℝ)) ^ 2 ≤ ∑' k : ℕ, ω k ^ 2 / ((k + 1 : ℝ) ^ 2) := by
    simpa [div_pow, sq_abs] using hle
  have hsqrt : |ω n| / (n + 1 : ℝ) ≤ √(∑' k : ℕ, ω k ^ 2 / ((k + 1 : ℝ) ^ 2)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ |ω n| / (n + 1 : ℝ))]
    exact Real.sqrt_le_sqrt hsq
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mp hsqrt |>.trans_eq (mul_comm _ _)

private lemma abs_bargmannFockBasis_mul_le (C zeta : ℝ) {R : ℝ} (hR : 0 ≤ R) {ω : ℕ → ℝ}
    (hω : Summable (fun n : ℕ ↦ ω n ^ 2 / ((n + 1 : ℝ) ^ 2))) (n : ℕ) {Z : ℝ}
    (hZ : Z ∈ Icc (-R) R) :
    ‖bargmannFockBasis C zeta n Z * ω n‖ ≤
      (√C * √(∑' k : ℕ, ω k ^ 2 / ((k + 1 : ℝ) ^ 2))) *
        (√((2 : ℝ) ^ n / (n ! : ℝ)) * (R / |zeta|) ^ n * (n + 1 : ℝ)) := by
  have hZabs : |Z| ≤ R := abs_le.mpr hZ
  have hdiv : |Z / zeta| ≤ R / |zeta| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right hZabs (abs_nonneg zeta)
  have hexp : Real.exp (-(Z / zeta) ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (Z / zeta)]
  rw [Real.norm_eq_abs, bargmannFockBasis_def, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg C), abs_of_nonneg (Real.sqrt_nonneg _),
    abs_pow, abs_of_pos (Real.exp_pos _)]
  have hpow : |Z / zeta| ^ n ≤ (R / |zeta|) ^ n := pow_le_pow_left₀ (abs_nonneg _) hdiv n
  have hcoord := abs_coord_le_of_summable hω n
  calc
    √C * √((2 : ℝ) ^ n / (n ! : ℝ)) * |Z / zeta| ^ n * Real.exp (-(Z / zeta) ^ 2) * |ω n|
        ≤ √C * √((2 : ℝ) ^ n / (n ! : ℝ)) * (R / |zeta|) ^ n * 1 *
            ((n + 1 : ℝ) * √(∑' k : ℕ, ω k ^ 2 / ((k + 1 : ℝ) ^ 2))) := by
          gcongr
    _ = (√C * √(∑' k : ℕ, ω k ^ 2 / ((k + 1 : ℝ) ^ 2))) *
          (√((2 : ℝ) ^ n / (n ! : ℝ)) * (R / |zeta|) ^ n * (n + 1 : ℝ)) := by ring

private lemma summable_bargmannFockBasis_mul_coord (C zeta Z : ℝ) {ω : ℕ → ℝ}
    (hω : Summable (fun n : ℕ ↦ ω n ^ 2 / ((n + 1 : ℝ) ^ 2))) :
    Summable (fun n : ℕ ↦ bargmannFockBasis C zeta n Z * ω n) := by
  have hmaj : Summable (fun n : ℕ ↦
      (√C * √(∑' k : ℕ, ω k ^ 2 / ((k + 1 : ℝ) ^ 2))) *
        (√((2 : ℝ) ^ n / (n ! : ℝ)) * (|Z| / |zeta|) ^ n * (n + 1 : ℝ))) :=
    (summable_majorant (|Z| / |zeta|) (by positivity)).mul_left _
  refine Summable.of_norm_bounded hmaj fun n ↦ ?_
  exact abs_bargmannFockBasis_mul_le C zeta (abs_nonneg Z) hω n
    ⟨neg_abs_le Z, le_abs_self Z⟩

/-- Every realization `Z ↦ bargmannFockField C zeta Z ω` is continuous on `ℝ`. -/
theorem continuous_bargmannFockField (C zeta : ℝ) (ω : ℕ → ℝ) :
    Continuous (fun Z : ℝ ↦ bargmannFockField C zeta Z ω) := by
  by_cases hω : Summable (fun n : ℕ ↦ ω n ^ 2 / ((n + 1 : ℝ) ^ 2))
  · have hfun : (fun Z : ℝ ↦ bargmannFockField C zeta Z ω) =
        fun Z : ℝ ↦ ∑' n : ℕ, bargmannFockBasis C zeta n Z * ω n := by
      ext Z
      exact bargmannFockField_of_summable C zeta Z hω
    rw [hfun, continuous_iff_continuousAt]
    intro Z₀
    let R : ℝ := |Z₀| + 1
    have hR : 0 ≤ R := by positivity
    have hcontOn : ContinuousOn (fun Z : ℝ ↦ ∑' n : ℕ, bargmannFockBasis C zeta n Z * ω n)
        (Icc (-R) R) := by
      refine continuousOn_tsum (fun n ↦ ?_)
        ((summable_majorant (R / |zeta|) (by positivity)).mul_left
          (√C * √(∑' k : ℕ, ω k ^ 2 / ((k + 1 : ℝ) ^ 2))))
        (fun n Z hZ ↦ abs_bargmannFockBasis_mul_le C zeta hR hω n hZ)
      exact ((continuous_bargmannFockBasis C zeta n).mul continuous_const).continuousOn
    refine hcontOn.continuousAt (Icc_mem_nhds ?_ ?_)
    · have := neg_abs_le Z₀; dsimp [R]; linarith
    · have := le_abs_self Z₀; dsimp [R]; linarith
  · have hfun : (fun Z : ℝ ↦ bargmannFockField C zeta Z ω) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext Z
      exact bargmannFockField_of_not_summable C zeta Z hω
    rw [hfun]
    exact continuous_const

/-! ### 4. Characteristic Function of Linear Combinations and Gaussian Process Law -/

private lemma charFun_finset_sum_coord (N : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    ∫ ω, Complex.exp ((t : ℂ) * ((∑ n ∈ Finset.range N, a n * ω n : ℝ) : ℂ) * I)
      ∂bargmannFockMeasure =
      Complex.exp (-(((∑ n ∈ Finset.range N, a n ^ 2 : ℝ) : ℂ)) * (t : ℂ) ^ 2 / 2) := by
  have hrestrict :
      bargmannFockMeasure.map (Finset.range N).restrict =
        Measure.pi (fun _ : Finset.range N ↦ gaussianReal 0 1) := by
    rw [bargmannFockMeasure_def]
    exact Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ gaussianReal 0 1) (I := Finset.range N)
  let g : (Finset.range N → ℝ) → ℂ := fun x ↦
    ∏ n : Finset.range N, Complex.exp ((t * a n : ℂ) * (x n : ℂ) * I)
  have hmeas_g : AEStronglyMeasurable g (Measure.pi (fun _ : Finset.range N ↦ gaussianReal 0 1)) :=
    (by fun_prop : Continuous g).aestronglyMeasurable
  have hrew : (fun ω : ℕ → ℝ ↦
      Complex.exp ((t : ℂ) * ((∑ n ∈ Finset.range N, a n * ω n : ℝ) : ℂ) * I)) =
      fun ω ↦ g ((Finset.range N).restrict ω) := by
    ext ω
    simp only [g, ← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_attach (Finset.range N)]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change (t : ℂ) * ((a n : ℂ) * (ω n : ℂ)) * I = (t : ℂ) * (a n : ℂ) * (ω n : ℂ) * I
    ring
  rw [hrew, ← integral_map (by fun_prop) (by rwa [hrestrict]), hrestrict]
  have hprod :
      ∫ x, (∏ n : Finset.range N, Complex.exp ((t * a n : ℂ) * (x n : ℂ) * I))
        ∂Measure.pi (fun _ : Finset.range N ↦ gaussianReal 0 1) =
      ∏ n : Finset.range N,
        ∫ y : ℝ, Complex.exp ((t * a n : ℂ) * (y : ℂ) * I) ∂gaussianReal 0 1 := by
    simpa using integral_fintype_prod_eq_prod
      (f := fun (n : Finset.range N) (y : ℝ) ↦ Complex.exp ((t * a n : ℂ) * (y : ℂ) * I))
  rw [hprod]
  have hfactor : ∀ n : Finset.range N,
      ∫ y : ℝ, Complex.exp ((t * a n : ℂ) * (y : ℂ) * I) ∂gaussianReal 0 1 =
        Complex.exp (-((a n : ℂ) ^ 2) * (t : ℂ) ^ 2 / 2) := by
    intro n
    have hcf := charFun_gaussianReal (μ := 0) (v := 1) (t * a n)
    rw [charFun_apply_real] at hcf
    have hrew_y : (fun y : ℝ ↦ Complex.exp ((t * a n : ℂ) * (y : ℂ) * I)) =
        fun y : ℝ ↦ Complex.exp (((t * a n : ℝ) : ℂ) * (y : ℂ) * I) := by
      ext y; push_cast; rfl
    rw [hrew_y, hcf]
    congr 1
    push_cast
    ring
  simp_rw [hfactor]
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_attach (Finset.range N)]
  push_cast
  have hsum_eq :
      (∑ x ∈ (Finset.range N).attach, -(a x : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) =
        -(∑ x ∈ (Finset.range N).attach, (a x : ℂ) ^ 2) * (t : ℂ) ^ 2 / 2 := by
    have h1 : ∀ x : Finset.range N,
        -(a x : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2 = (a x : ℂ) ^ 2 * (-((t : ℂ) ^ 2 / 2)) := fun x ↦ by
      ring
    simp_rw [h1, ← Finset.sum_mul]
    ring
  exact hsum_eq

private lemma linearComb_law {C : ℝ} (hC : 0 ≤ C) (zeta : ℝ) (J : Finset ℝ) (c : J → ℝ) :
    let v : ℝ := ∑ i : J, ∑ j : J, c i * c j * gaussianCorrelationKernel C zeta i j
    ∃ hv : 0 ≤ v,
      AEMeasurable (fun ω ↦ ∑ i : J, c i * bargmannFockField C zeta i ω) bargmannFockMeasure ∧
      bargmannFockMeasure.map (fun ω ↦ ∑ i : J, c i * bargmannFockField C zeta i ω) =
        gaussianReal 0 ⟨v, hv⟩ := by
  classical
  have hprob : IsProbabilityMeasure bargmannFockMeasure := isProbabilityMeasure_bargmannFockMeasure
  let a : ℕ → ℝ := fun n ↦ ∑ i : J, c i * bargmannFockBasis C zeta n i
  let v : ℝ := ∑ i : J, ∑ j : J, c i * c j * gaussianCorrelationKernel C zeta i j
  have hhasSum_var : HasSum (fun n : ℕ ↦ a n ^ 2) v := by
    have hsum_ij : ∀ i j : J,
        HasSum (fun n : ℕ ↦ c i * c j *
          (bargmannFockBasis C zeta n i * bargmannFockBasis C zeta n j))
          (c i * c j * gaussianCorrelationKernel C zeta i j) := fun i j ↦
      (hasSum_bargmannFockBasis_mul hC zeta i j).mul_left (c i * c j)
    have h1 := hasSum_sum (s := (Finset.univ : Finset J)) fun i _ ↦
      hasSum_sum (s := (Finset.univ : Finset J)) fun j _ ↦ hsum_ij i j
    refine h1.congr_fun fun n ↦ ?_
    simp only [a, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have htend_var : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n ^ 2) atTop (𝓝 v) :=
    hhasSum_var.tendsto_sum_nat
  have hv : 0 ≤ v :=
    ge_of_tendsto htend_var (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hae_lim : ∀ᵐ ω ∂bargmannFockMeasure,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * ω n) atTop
        (𝓝 (∑ i : J, c i * bargmannFockField C zeta i ω)) := by
    filter_upwards [ae_summable_sq_div_nat_add_one_sq] with ω hω
    have hsum_i : ∀ i : J,
        HasSum (fun n : ℕ ↦ c i * (bargmannFockBasis C zeta n i * ω n))
          (c i * bargmannFockField C zeta i ω) := by
      intro i
      rw [bargmannFockField_of_summable C zeta i hω]
      exact (summable_bargmannFockBasis_mul_coord C zeta i hω).hasSum.mul_left (c i)
    have hsum_all := hasSum_sum (s := (Finset.univ : Finset J)) fun i _ ↦ hsum_i i
    have hrew : (fun n : ℕ ↦ ∑ i : J, c i * (bargmannFockBasis C zeta n i * ω n)) =
        fun n ↦ a n * ω n := by
      ext n
      simp only [a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hrew] at hsum_all
    exact hsum_all.tendsto_sum_nat
  have hae_meas :
      AEMeasurable (fun ω ↦ ∑ i : J, c i * bargmannFockField C zeta i ω) bargmannFockMeasure :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun N ↦ (Finset.measurable_sum _ fun n _ ↦
        measurable_const.mul (measurable_pi_apply n)).aemeasurable)
      hae_lim
  refine ⟨hv, hae_meas, ?_⟩
  let vNN : ℝ≥0 := ⟨v, hv⟩
  have hprob_map : IsProbabilityMeasure
      (bargmannFockMeasure.map (fun ω ↦ ∑ i : J, c i * bargmannFockField C zeta i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hae_meas).mpr hprob
  change bargmannFockMeasure.map (fun ω ↦ ∑ i : J, c i * bargmannFockField C zeta i ω) =
    gaussianReal 0 vNN
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hae_meas (by fun_prop)]
  have hlim_lhs :
      Tendsto (fun N : ℕ ↦
        ∫ ω, Complex.exp ((t : ℂ) * ((∑ n ∈ Finset.range N, a n * ω n : ℝ) : ℂ) * I)
          ∂bargmannFockMeasure)
        atTop
        (𝓝 (∫ ω, Complex.exp
          ((t : ℂ) * ((∑ i : J, c i * bargmannFockField C zeta i ω : ℝ) : ℂ) * I)
          ∂bargmannFockMeasure)) := by
    have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * I)) := by fun_prop
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ hcont.aestronglyMeasurable.comp_aemeasurable
        (Finset.measurable_sum _ fun n _ ↦
          measurable_const.mul (measurable_pi_apply n)).aemeasurable)
      (integrable_const _)
      (fun N ↦ ae_of_all _ fun ω ↦ ?_)
      ?_
    · have harg : (t : ℂ) * ((∑ n ∈ Finset.range N, a n * ω n : ℝ) : ℂ) * I =
          ((t * ∑ n ∈ Finset.range N, a n * ω n : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hae_lim] with ω hω
      exact hcont.continuousAt.tendsto.comp hω
  have hlim_rhs :
      Tendsto (fun N : ℕ ↦
        Complex.exp (-(((∑ n ∈ Finset.range N, a n ^ 2 : ℝ) : ℂ)) * (t : ℂ) ^ 2 / 2))
        atTop (𝓝 (Complex.exp ((t : ℂ) * (0 : ℝ) * I -
          (vNN : ℂ) * (t : ℂ) ^ 2 / 2))) := by
    have hvarC := (Complex.continuous_ofReal.tendsto _).comp htend_var
    have harg : Tendsto
        (fun N : ℕ ↦ -(((∑ n ∈ Finset.range N, a n ^ 2 : ℝ) : ℂ)) * (t : ℂ) ^ 2 / 2)
        atTop (𝓝 ((t : ℂ) * (0 : ℝ) * I - (vNN : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      have hsub := ((hvarC.neg.mul_const ((t : ℂ) ^ 2)).div_const (2 : ℂ))
      have hv_coe : (vNN : ℂ) = (v : ℂ) := rfl
      have heq : (-(v : ℂ) * (t : ℂ) ^ 2 / 2) =
          (t : ℂ) * (0 : ℝ) * I - (vNN : ℂ) * (t : ℂ) ^ 2 / 2 := by
        rw [hv_coe]
        simp only [ofReal_zero, mul_zero, zero_mul, zero_sub]
        ring
      exact heq ▸ hsub
    exact Complex.continuous_exp.continuousAt.tendsto.comp harg
  simp_rw [charFun_finset_sum_coord] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma marginal_law_bargmannFock {C : ℝ} (hC : 0 ≤ C) (zeta Z : ℝ) :
    AEMeasurable (bargmannFockField C zeta Z) bargmannFockMeasure ∧
    bargmannFockMeasure.map (bargmannFockField C zeta Z) =
      gaussianReal 0 ⟨gaussianCorrelationKernel C zeta Z Z,
        gaussianCorrelationKernel_nonneg hC zeta Z Z⟩ := by
  obtain ⟨hv, hae, hmap⟩ := linearComb_law hC zeta {Z} (fun _ ↦ 1)
  have hfun : (fun ω ↦ ∑ i : ({Z} : Finset ℝ), (1 : ℝ) * bargmannFockField C zeta i ω) =
      bargmannFockField C zeta Z := by
    ext ω; simp
  have hv_eq : (∑ i : ({Z} : Finset ℝ), ∑ j : ({Z} : Finset ℝ),
      (1 : ℝ) * 1 * gaussianCorrelationKernel C zeta i j) =
      gaussianCorrelationKernel C zeta Z Z := by simp
  rw [hfun] at hae hmap
  refine ⟨hae, ?_⟩
  rw [hmap]
  congr 1
  exact Subtype.ext hv_eq

private lemma integral_sq_bargmannFock {C : ℝ} (hC : 0 ≤ C) (zeta Z : ℝ) :
    ∫ ω, bargmannFockField C zeta Z ω ^ 2 ∂bargmannFockMeasure =
      gaussianCorrelationKernel C zeta Z Z := by
  obtain ⟨hae, hmap⟩ := marginal_law_bargmannFock hC zeta Z
  let v : ℝ≥0 := ⟨gaussianCorrelationKernel C zeta Z Z,
    gaussianCorrelationKernel_nonneg hC zeta Z Z⟩
  have hsq : ∫ ω, bargmannFockField C zeta Z ω ^ 2 ∂bargmannFockMeasure =
      ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v := by
    rw [← hmap, integral_map hae (by fun_prop)]
  rw [hsq, TauCeti.Probability.integral_sq_gaussianReal]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rfl

/-- The Bargmann–Fock random field is a genuine sample-continuous centered Gaussian random field
with covariance kernel `gaussianCorrelationKernel C zeta`. -/
theorem isCenteredGaussianField_bargmannFock {C : ℝ} (hC : 0 ≤ C) (zeta : ℝ) :
    IsCenteredGaussianField (bargmannFockField C zeta) (gaussianCorrelationKernel C zeta)
      bargmannFockMeasure := by
  classical
  have hprob : IsProbabilityMeasure bargmannFockMeasure := isProbabilityMeasure_bargmannFockMeasure
  have hgp : IsGaussianProcess (bargmannFockField C zeta) bargmannFockMeasure := by
    refine ⟨fun J ↦ ?_⟩
    have hae_pi : AEMeasurable (fun ω (i : J) ↦ bargmannFockField C zeta i ω)
        bargmannFockMeasure :=
      aemeasurable_pi_iff.mpr fun i ↦ (marginal_law_bargmannFock hC zeta i).1
    refine ⟨hae_pi, ?_⟩
    refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
    let c : J → ℝ := fun i ↦ L (Pi.single i 1)
    obtain ⟨hv, _, hmap⟩ := linearComb_law hC zeta J c
    refine ⟨0, ⟨_, hv⟩, ?_⟩
    have hmap_comp :
        (bargmannFockMeasure.map (fun ω (i : J) ↦ bargmannFockField C zeta i ω)).map L =
          bargmannFockMeasure.map (L ∘ fun ω (i : J) ↦ bargmannFockField C zeta i ω) := by
      rw [Measure.map_congr hae_pi.ae_eq_mk,
        Measure.map_map L.continuous.measurable hae_pi.measurable_mk]
      exact Measure.map_congr (hae_pi.ae_eq_mk.symm.mono fun ω hω ↦ congrArg L hω)
    have hcomp : (L ∘ fun ω (i : J) ↦ bargmannFockField C zeta i ω) =
        fun ω ↦ ∑ i : J, c i * bargmannFockField C zeta i ω := by
      ext ω
      simp only [Function.comp_apply, c]
      have hvec : (fun i : J ↦ bargmannFockField C zeta i ω) =
          ∑ i : J, bargmannFockField C zeta i ω • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hvec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    change (bargmannFockMeasure.map (fun ω (i : J) ↦ bargmannFockField C zeta i ω)).map L = _
    rw [hmap_comp, hcomp]
    exact hmap
  refine ⟨hgp, ?_, ?_, continuous_bargmannFockField C zeta⟩
  · intro Z
    obtain ⟨hae, hmap⟩ := marginal_law_bargmannFock hC zeta Z
    have h1 : ∫ ω, bargmannFockField C zeta Z ω ∂bargmannFockMeasure =
        ∫ x : ℝ, x ∂gaussianReal 0 ⟨gaussianCorrelationKernel C zeta Z Z,
          gaussianCorrelationKernel_nonneg hC zeta Z Z⟩ := by
      rw [← hmap, integral_map hae (by fun_prop)]
    rw [h1]
    exact integral_id_gaussianReal
  · intro Z₁ Z₂
    by_cases hZ : Z₁ = Z₂
    · subst hZ
      simpa [sq] using integral_sq_bargmannFock hC zeta Z₁
    · let J : Finset ℝ := {Z₁, Z₂}
      obtain ⟨hv, hae_sum, hmap_sum⟩ := linearComb_law hC zeta J (fun _ ↦ 1)
      have hsum_eq : (fun ω ↦ ∑ i : J, (1 : ℝ) * bargmannFockField C zeta i ω) =
          fun ω ↦ bargmannFockField C zeta Z₁ ω + bargmannFockField C zeta Z₂ ω := by
        ext ω
        simp only [one_mul]
        rw [Finset.sum_coe_sort J (fun z ↦ bargmannFockField C zeta z ω),
          Finset.sum_pair hZ]
      have hvar_eq :
          (∑ i : J, ∑ j : J, (1 : ℝ) * 1 * gaussianCorrelationKernel C zeta i j) =
            gaussianCorrelationKernel C zeta Z₁ Z₁ +
              2 * gaussianCorrelationKernel C zeta Z₁ Z₂ +
              gaussianCorrelationKernel C zeta Z₂ Z₂ := by
        simp only [one_mul]
        rw [Finset.sum_coe_sort J (fun z₁ ↦ ∑ z₂ : J, gaussianCorrelationKernel C zeta z₁ z₂)]
        have hinner : ∀ z₁ : ℝ,
            (∑ z₂ : J, gaussianCorrelationKernel C zeta z₁ z₂) =
              gaussianCorrelationKernel C zeta z₁ Z₁ +
                gaussianCorrelationKernel C zeta z₁ Z₂ := fun z₁ ↦ by
          rw [Finset.sum_coe_sort J (fun z₂ ↦ gaussianCorrelationKernel C zeta z₁ z₂),
            Finset.sum_pair hZ]
        simp_rw [hinner]
        rw [Finset.sum_pair hZ, gaussianCorrelationKernel_comm C zeta Z₂ Z₁]
        ring
      rw [hsum_eq] at hae_sum hmap_sum
      have hint_sq_sum :
          ∫ ω, (bargmannFockField C zeta Z₁ ω + bargmannFockField C zeta Z₂ ω) ^ 2
            ∂bargmannFockMeasure =
            gaussianCorrelationKernel C zeta Z₁ Z₁ +
              2 * gaussianCorrelationKernel C zeta Z₁ Z₂ +
              gaussianCorrelationKernel C zeta Z₂ Z₂ := by
        let v : ℝ≥0 := ⟨∑ i : J, ∑ j : J, (1 : ℝ) * 1 * gaussianCorrelationKernel C zeta i j, hv⟩
        have h1 :
            ∫ ω, (bargmannFockField C zeta Z₁ ω + bargmannFockField C zeta Z₂ ω) ^ 2
              ∂bargmannFockMeasure = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v := by
          rw [← hmap_sum, integral_map hae_sum (by fun_prop)]
        rw [h1, TauCeti.Probability.integral_sq_gaussianReal]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact hvar_eq
      have hmem1 : MemLp (bargmannFockField C zeta Z₁) 2 bargmannFockMeasure :=
        (hgp.hasGaussianLaw_eval Z₁).memLp_two
      have hmem2 : MemLp (bargmannFockField C zeta Z₂) 2 bargmannFockMeasure :=
        (hgp.hasGaussianLaw_eval Z₂).memLp_two
      have h12 : Integrable
          (fun ω ↦ 2 * (bargmannFockField C zeta Z₁ ω * bargmannFockField C zeta Z₂ ω))
          bargmannFockMeasure :=
        (hmem1.integrable_mul hmem2).const_mul 2
      have hexp :
          ∫ ω, (bargmannFockField C zeta Z₁ ω + bargmannFockField C zeta Z₂ ω) ^ 2
            ∂bargmannFockMeasure =
            (∫ ω, bargmannFockField C zeta Z₁ ω ^ 2 ∂bargmannFockMeasure) +
              2 * (∫ ω, bargmannFockField C zeta Z₁ ω * bargmannFockField C zeta Z₂ ω
                ∂bargmannFockMeasure) +
              (∫ ω, bargmannFockField C zeta Z₂ ω ^ 2 ∂bargmannFockMeasure) := by
        have hrew : (fun ω ↦ (bargmannFockField C zeta Z₁ ω + bargmannFockField C zeta Z₂ ω) ^ 2) =
            fun ω ↦ (bargmannFockField C zeta Z₁ ω ^ 2 +
              2 * (bargmannFockField C zeta Z₁ ω * bargmannFockField C zeta Z₂ ω)) +
              bargmannFockField C zeta Z₂ ω ^ 2 := by ext ω; ring
        rw [hrew]
        have ha1 := integral_add (f := fun ω ↦ bargmannFockField C zeta Z₁ ω ^ 2 +
            2 * (bargmannFockField C zeta Z₁ ω * bargmannFockField C zeta Z₂ ω))
          (g := fun ω ↦ bargmannFockField C zeta Z₂ ω ^ 2)
          (hmem1.integrable_sq.add h12) hmem2.integrable_sq
        have ha2 := integral_add (f := fun ω ↦ bargmannFockField C zeta Z₁ ω ^ 2)
          (g := fun ω ↦ 2 * (bargmannFockField C zeta Z₁ ω * bargmannFockField C zeta Z₂ ω))
          hmem1.integrable_sq h12
        rw [ha1, ha2, integral_const_mul]
      rw [hexp, integral_sq_bargmannFock hC zeta Z₁,
        integral_sq_bargmannFock hC zeta Z₂] at hint_sq_sum
      linarith

/-- Existence of a sample-continuous centered Gaussian random field realizing
`gaussianCorrelationKernel C zeta` for every `0 ≤ C` and `zeta : ℝ`. -/
theorem exists_isCenteredGaussianField_gaussianKernel {C : ℝ} (hC : 0 ≤ C) (zeta : ℝ) :
    ∃ (G : ℝ → (ℕ → ℝ) → ℝ) (P : Measure (ℕ → ℝ)),
      IsCenteredGaussianField G (gaussianCorrelationKernel C zeta) P :=
  ⟨bargmannFockField C zeta, bargmannFockMeasure,
    isCenteredGaussianField_bargmannFock hC zeta⟩

end Papers.arxiv_2301_12752
