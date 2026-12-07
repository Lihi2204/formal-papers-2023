module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. M. Poluektov, A. A. Soroka, "Quantum
   distribution functions in systems with an arbitrary number of particles", arXiv:2311.03003
   (v2), https://arxiv.org/abs/2311.03003. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import PaperLib.Analysis.SpecialFunctions.Polygamma

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import PaperLib.Analysis.SpecialFunctions.GaussDigamma
import PaperLib.Analysis.SpecialFunctions.LogGammaFourier
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Appendix A: Gamma Function and Digamma Identities

Formalizes the Gamma and logarithmic-derivative (`digamma`, `ψ`) formulas collected in
Appendix A of `arXiv:2311.03003v2`, together with positivity, monotonicity, convexity,
and boundary limits of `Real.digamma` and trigamma `Real.polygamma 1` on `(0, ∞)` needed
for the Fermi and Bose distribution equations.

## Main declarations

* `gamma_eq_integral_Ioi`, `gamma_eq_integral_log_inv`: Euler and logarithmic-interval
  integral representations of `Real.Gamma` ((A1)).
* `log_gamma_eq_malmsten`: Malmstén integral formula for `Real.log (Real.Gamma x)` ((A2)).
* `log_gamma_sub_stirling_bounds`, `log_gamma_isEquivalent_stirling`: Stirling asymptotic
  estimates for `ln Γ(x)` and `ln Γ(x + 1)` ((A3)).
* `digamma_eq_deriv_log_gamma`, `digamma_eq_deriv_gamma_div`, `digamma_eq_gauss_integral`:
  logarithmic-derivative definition ((A4)) and Gauss integral ((A5)).
* `abs_digamma_sub_log_add_inv_two_mul_le`, `digamma_isEquivalent_log_sub_inv_two_mul`:
  second-order digamma asymptotics ((A6)).
* `digamma_add_one`, `digamma_add_nat_eq_sum`, `digamma_one_sub`, `digamma_one_eq`,
  `digamma_nat`, `digamma_one_add_eq_tsum`: recurrence ((A7)), finite-sum shift
  ((A8)), reflection ((A9)), integer values ((A10)), and
  partial-fraction series ((A11)).
* `hasDerivAt_digamma_of_pos`, `trigamma_pos_of_pos`, `strictAntiOn_trigamma_Ioi`,
  `strictMonoOn_digamma`, `tendsto_digamma_atTop`, `tendsto_digamma_nhdsWithin_zero`:
  analytic properties on `(0, ∞)` used in Sections 2 and 3.

## Source correspondence

* Appendix A ((A1)–(A11), `Q-distribution-functions_2.tex:571-663`).
-/

public section

namespace Papers.arxiv_2311_03003

open Filter MeasureTheory Real Set Topology
open scoped Asymptotics

private theorem pos_ne_neg_nat {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h ↦ by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem add_one_pos_ne_neg_nat {x : ℝ} (hx : -1 < x) :
    ∀ m : ℕ, x + 1 ≠ -(m : ℝ) := fun m h ↦ by
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Euler's integral representation `Γ(x) = ∫_{t > 0} e^{-t} t^{x - 1} dt` for `x > 0`. -/
theorem gamma_eq_integral_Ioi {x : ℝ} (hx : 0 < x) :
    Gamma x = ∫ t in Ioi (0 : ℝ), exp (-t) * t ^ (x - 1) :=
  Gamma_eq_integral hx

/-- Logarithmic-interval integral representation
`Γ(x) = ∫_{0 < t ≤ 1} (ln (1 / t))^{x - 1} dt` for `x > 0`. -/
theorem gamma_eq_integral_log_inv {x : ℝ} (hx : 0 < x) :
    Gamma x = ∫ t in Ioc (0 : ℝ) 1, (log (1 / t)) ^ (x - 1) := by
  let f : ℝ → ℝ := fun u ↦ exp (-u)
  have hf_img : f '' Ioi (0 : ℝ) = Ioo 0 1 := by
    ext t
    simp only [mem_image, mem_Ioi, mem_Ioo, f]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨-log t, neg_pos.mpr (log_neg ht0 ht1), ?_⟩
      rw [neg_neg, exp_log ht0]
  have hf_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-exp (-u)) (Ioi 0) u :=
    fun u _ ↦ by simpa [f] using ((hasDerivAt_id u).neg.exp).hasDerivWithinAt
  have hf_inj : InjOn f (Ioi 0) := fun u _ v _ huv ↦ neg_inj.mp (exp_injective huv)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj
    (fun t : ℝ ↦ (log (1 / t)) ^ (x - 1))
  rw [hf_img] at hcov
  rw [Gamma_eq_integral hx, integral_Ioc_eq_integral_Ioo, hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hneg : |-exp (-u)| = exp (-u) := by rw [abs_neg, abs_of_pos (exp_pos _)]
  have hlog : log (1 / f u) = u := by
    simp only [f, one_div, log_inv, log_exp, neg_neg]
  simp only [smul_eq_mul, hneg, hlog]

/-- Malmstén's integral formula for `ln Γ(x)` on `(0, ∞)`. -/
theorem log_gamma_eq_malmsten {x : ℝ} (hx : 0 < x) :
    log (Gamma x) = ∫ t in Ioi (0 : ℝ),
      ((x - 1) * exp (-t) - (exp (-t) - exp (-x * t)) / (1 - exp (-t))) / t := by
  rw [log_Gamma_eq_malmsten_integral hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-- Explicit Binet-Stirling bounds `0 < ln Γ(x) - ((x - 1/2) ln x - x + (1/2) ln(2π)) < 1 / (12x)`
for all `x > 0`. -/
theorem log_gamma_sub_stirling_bounds {x : ℝ} (hx : 0 < x) :
    0 < log (Gamma x) - ((x - 1 / 2) * log x - x + log (2 * π) / 2) ∧
      log (Gamma x) - ((x - 1 / 2) * log x - x + log (2 * π) / 2) < 1 / (12 * x) := by
  have heq : log (Gamma x) - ((x - 1 / 2) * log x - x + log (2 * π) / 2) = binetMu x := by
    rw [log_Gamma_eq_binetMu hx]
    ring
  rw [heq]
  exact ⟨binetMu_pos hx, binetMu_lt_inv_twelve_mul hx⟩

/-- Shifted Stirling bounds `0 < ln Γ(x + 1) - ((x + 1/2) ln x - x + (1/2) ln(2π)) < 1 / (12x)`
for all `x > 0`. -/
theorem log_gamma_add_one_sub_stirling_bounds {x : ℝ} (hx : 0 < x) :
    0 < log (Gamma (x + 1)) - ((x + 1 / 2) * log x - x + log (2 * π) / 2) ∧
      log (Gamma (x + 1)) - ((x + 1 / 2) * log x - x + log (2 * π) / 2) < 1 / (12 * x) := by
  have hrec : log (Gamma (x + 1)) = log x + log (Gamma x) := by
    rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne']
  have heq : log (Gamma (x + 1)) - ((x + 1 / 2) * log x - x + log (2 * π) / 2) =
      log (Gamma x) - ((x - 1 / 2) * log x - x + log (2 * π) / 2) := by
    rw [hrec]
    ring
  rw [heq]
  exact log_gamma_sub_stirling_bounds hx

/-- Stirling asymptotic limit `ln Γ(x) - ((x - 1/2) ln x - x + (1/2) ln(2π)) → 0` as `x → ∞`. -/
theorem tendsto_log_gamma_sub_stirling :
    Tendsto (fun x : ℝ ↦ log (Gamma x) - ((x - 1 / 2) * log x - x + log (2 * π) / 2))
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 12)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (log_gamma_sub_stirling_bounds hx).1.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (log_gamma_sub_stirling_bounds hx).2.le

/-- Asymptotic equivalence `ln Γ(x) ~ (x - 1/2) ln x - x + (1/2) ln(2π)` as `x → ∞`. -/
theorem log_gamma_isEquivalent_stirling :
    (fun x : ℝ ↦ log (Gamma x)) ~[atTop] fun x : ℝ ↦
      (x - 1 / 2) * log x - x + log (2 * π) / 2 := by
  change (fun x : ℝ ↦ log (Gamma x) - ((x - 1 / 2) * log x - x + log (2 * π) / 2)) =o[atTop]
    fun x : ℝ ↦ (x - 1 / 2) * log x - x + log (2 * π) / 2
  refine Asymptotics.IsLittleO.trans_isBigO
    ((Asymptotics.isLittleO_one_iff ℝ).mpr tendsto_log_gamma_sub_stirling) ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have htop : Tendsto (fun x : ℝ ↦ (x - 1 / 2) * log x - x + log (2 * π) / 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      tendsto_log_atTop.eventually_ge_atTop (6 + |log (2 * π)|)] with x hx1 hx6
    have hlog6 : 6 + |log (2 * π)| ≤ log x := hx6
    have h1 : (6 + |log (2 * π)|) * (x - 1 / 2) ≤ (x - 1 / 2) * log x := by nlinarith
    have h2 : -|log (2 * π)| ≤ log (2 * π) := neg_abs_le _
    have h3 : (1 / 2 : ℝ) * |log (2 * π)| ≤ (x - 1 / 2) * |log (2 * π)| := by
      nlinarith [abs_nonneg (log (2 * π))]
    dsimp only [id_eq]
    linarith
  filter_upwards [htop.eventually_ge_atTop 1] with x hx
  rw [norm_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact hx

/-- At every `x > 0`, `ψ(x)` equals `d/dx ln Γ(x)`. -/
theorem digamma_eq_deriv_log_gamma {x : ℝ} (hx : 0 < x) :
    digamma x = deriv (log ∘ Gamma) x :=
  digamma_eq_deriv_log_Gamma (pos_ne_neg_nat hx)

/-- At every `x > 0`, `y ↦ ln Γ(y)` has derivative `ψ(x)` at `x`. -/
theorem hasDerivAt_log_gamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ log (Gamma y)) (digamma x) x :=
  hasDerivAt_log_Gamma (pos_ne_neg_nat hx)

/-- `ψ(x) = Γ(x)⁻¹ * dΓ(x)/dx`. -/
theorem digamma_eq_deriv_gamma_div (x : ℝ) :
    digamma x = (Gamma x)⁻¹ * deriv Gamma x := by
  rw [digamma_def, logDeriv_apply, div_eq_inv_mul]

/-- Gauss's integral representation `ψ(x) = ∫_{t > 0} (e^{-t} / t - e^{-xt} / (1 - e^{-t})) dt`
for `x > 0`. -/
theorem digamma_eq_gauss_integral {x : ℝ} (hx : 0 < x) :
    digamma x = ∫ t in Ioi (0 : ℝ), (exp (-t) / t - exp (-x * t) / (1 - exp (-t))) :=
  digamma_eq_integral_Ioi hx

/-- Second-order explicit bound `|ψ(x) - (ln x - 1 / (2x))| ≤ 2 / x^2` for all `x > 0`. -/
theorem abs_digamma_sub_log_add_inv_two_mul_le {x : ℝ} (hx : 0 < x) :
    |digamma x - (log x - 1 / (2 * x))| ≤ 2 / x ^ 2 := by
  have harg : |((x : ℂ)).arg| ≤ π - π / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
    linarith [pi_pos]
  have h := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    pi_div_two_pos (by linarith [pi_pos]) harg
  rw [cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.digamma_ofReal,
    ← Complex.ofReal_log hx.le, Complex.norm_real, Real.norm_of_nonneg hx.le] at h
  rw [show (2 * (x : ℂ))⁻¹ = (((2 * x)⁻¹ : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h
  convert h using 2
  ring

/-- Shifted second-order digamma bound `|ψ(x + 1) - (ln x + 1 / (2x))| ≤ 2 / x^2` for `x > 0`. -/
theorem abs_digamma_add_one_sub_log_sub_inv_two_mul_le {x : ℝ} (hx : 0 < x) :
    |digamma (x + 1) - (log x + 1 / (2 * x))| ≤ 2 / x ^ 2 := by
  rw [digamma_apply_add_one (pos_ne_neg_nat hx)]
  have heq : digamma x + 1 / x - (log x + 1 / (2 * x)) = digamma x - (log x - 1 / (2 * x)) := by
    ring
  rw [heq]
  exact abs_digamma_sub_log_add_inv_two_mul_le hx

/-- Asymptotic equivalence `ψ(x) ~ ln x - 1 / (2x)` as `x → ∞`. -/
theorem digamma_isEquivalent_log_sub_inv_two_mul :
    digamma ~[atTop] fun x : ℝ ↦ log x - 1 / (2 * x) := by
  change (fun x : ℝ ↦ digamma x - (log x - 1 / (2 * x))) =o[atTop]
    fun x : ℝ ↦ log x - 1 / (2 * x)
  have ht : Tendsto (fun x : ℝ ↦ digamma x - (log x - 1 / (2 * x))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simpa only [Real.norm_eq_abs] using abs_digamma_sub_log_add_inv_two_mul_le hx
  refine Asymptotics.IsLittleO.trans_isBigO ((Asymptotics.isLittleO_one_iff ℝ).mpr ht) ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have htop : Tendsto (fun x : ℝ ↦ log x - 1 / (2 * x)) atTop atTop := by
    have h := tendsto_log_atTop.atTop_add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).neg
    simpa [sub_eq_add_neg] using h
  filter_upwards [htop.eventually_ge_atTop 1] with x hx
  rw [norm_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact hx

/-- Digamma recurrence `ψ(x + 1) = ψ(x) + 1 / x` for `x > 0`. -/
theorem digamma_add_one {x : ℝ} (hx : 0 < x) : digamma (x + 1) = digamma x + 1 / x :=
  digamma_apply_add_one (pos_ne_neg_nat hx)

/-- Finite-sum shift formula `ψ(x + n) = ∑_{k=1}^{n-1} 1 / (n - k + x) + ψ(x + 1)`
for `x > -1` and `n ≥ 1`. -/
theorem digamma_add_nat_eq_sum {x : ℝ} (hx : -1 < x) {n : ℕ} (hn : 1 ≤ n) :
    digamma (x + n) = (∑ k ∈ Finset.Icc 1 (n - 1), 1 / (((n - k : ℕ) : ℝ) + x)) +
      digamma (x + 1) := by
  have h := digamma_apply_add_nat (add_one_pos_ne_neg_nat hx) (n - 1)
  have hxn : x + 1 + ((n - 1 : ℕ) : ℝ) = x + n := by
    have : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    linarith
  rw [hxn] at h
  rw [h, add_comm]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ n - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    refine ⟨n - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hsub : n - (n - 1 - k) = k + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one, one_div]
    ring_nf

/-- Reflection formula `ψ(1 - x) = ψ(x) + π cot(π x)` for non-integer `x`. -/
theorem digamma_one_sub {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) :
    digamma (1 - x) = digamma x + π * cot (π * x) :=
  Real.digamma_one_sub hx

/-- Value `ψ(1) = -γ`. -/
theorem digamma_one_eq : digamma 1 = -eulerMascheroniConstant :=
  Real.digamma_one

/-- Digamma at positive integers `ψ(n) = -γ + ∑_{k=1}^{n-1} k⁻¹` for `n ≥ 1`. -/
theorem digamma_nat {n : ℕ} (hn : 1 ≤ n) :
    digamma n = -eulerMascheroniConstant + ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℝ)⁻¹ := by
  have h := digamma_apply_add_nat (pos_ne_neg_nat zero_lt_one) (n - 1)
  have hn1 : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = n := by exact_mod_cast Nat.add_sub_cancel' hn
  rw [hn1, Real.digamma_one] at h
  rw [h]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ hab
    omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rw [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ) (k : ℝ)]

/-- The partial-fraction series `k ↦ x / (k * (k + x))` over `ℕ+` sums to `ψ(1 + x) + γ`
whenever `x > -1`. -/
theorem hasSum_digamma_one_add {x : ℝ} (hx : -1 < x) :
    HasSum (fun k : ℕ+ ↦ x / ((k : ℝ) * ((k : ℝ) + x)))
      (digamma (1 + x) + eulerMascheroniConstant) := by
  have hreg : ∀ m : ℕ, ((1 + x : ℝ) : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc := (Complex.summable_gaussSeries (1 + x : ℝ)).hasSum
  have hval := Complex.digamma_eq_gaussSeries hreg
  rw [Complex.digamma_ofReal] at hval
  have hre := Complex.reCLM.hasSum hc
  have hre_val : Complex.reCLM (∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1) -
      1 / (((1 + x : ℝ) : ℂ) + n))) = digamma (1 + x) + eulerMascheroniConstant := by
    have hsum_eq : ∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1) - 1 / (((1 + x : ℝ) : ℂ) + n)) =
        ((digamma (1 + x) + eulerMascheroniConstant : ℝ) : ℂ) := by
      rw [Complex.ofReal_add (digamma (1 + x))]
      linear_combination -hval
    rw [hsum_eq, Complex.reCLM_apply, Complex.ofReal_re]
  rw [hre_val] at hre
  have hsumR : HasSum (fun n : ℕ ↦ x / (((n : ℝ) + 1) * ((n : ℝ) + 1 + x)))
      (digamma (1 + x) + eulerMascheroniConstant) := by
    refine hre.congr_fun fun n ↦ ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnx : (n : ℝ) + 1 + x ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : (((1 : ℂ) / ((n : ℂ) + 1) - 1 / (((1 + x : ℝ) : ℂ) + n))).re =
        1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + x) := by
      have heq : (1 : ℂ) / ((n : ℂ) + 1) - 1 / (((1 + x : ℝ) : ℂ) + n) =
          ((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + x) : ℝ) : ℂ) := by
        push_cast; ring_nf
      rw [heq, Complex.ofReal_re]
    rw [Complex.reCLM_apply, h1]
    field_simp [hn1, hnx]
    ring
  refine ((Equiv.pnatEquivNat.hasSum_iff).mpr hsumR).congr_fun fun k ↦ ?_
  dsimp [Equiv.pnatEquivNat]
  have hk1 : (k.natPred : ℝ) + 1 = (k : ℝ) := by exact_mod_cast PNat.natPred_add_one k
  rw [hk1]

/-- Series expansion `ψ(1 + x) = -γ + ∑'_{k : ℕ+} x / (k * (k + x))` for `x > -1`. -/
theorem digamma_one_add_eq_tsum {x : ℝ} (hx : -1 < x) :
    digamma (1 + x) = -eulerMascheroniConstant +
      ∑' k : ℕ+, x / ((k : ℝ) * ((k : ℝ) + x)) := by
  have ht := (hasSum_digamma_one_add hx).tsum_eq
  linarith

/-- Differentiability of `Real.digamma` with derivative `Real.polygamma 1` on `(0, ∞)`. -/
theorem hasDerivAt_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt digamma (polygamma 1 x) x := by
  rw [polygamma_one]
  have hfun : polygamma 0 = digamma := funext polygamma_zero
  have hd := (differentiableAt_polygamma 0
    (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])).hasDerivAt
  rw [hfun] at hd
  exact hd

/-- Positivity of the trigamma function `0 < Real.polygamma 1 x` on `(0, ∞)`. -/
theorem trigamma_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < polygamma 1 x := by
  simpa using neg_one_pow_mul_polygamma_pos (le_refl 1) hx

/-- `Real.polygamma 1` (trigamma) is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_trigamma_Ioi : StrictAntiOn (polygamma 1) (Ioi 0) := by
  have hcont : ContinuousOn (polygamma 1) (Ioi 0) := (contDiffOn_polygamma_Ioi 1).continuousOn
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hpos := neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) hx
  rw [← polygamma_succ 1 x]
  linarith [show (-1 : ℝ) ^ (2 + 1) * polygamma 2 x = -polygamma 2 x by ring]

/-- `Real.digamma` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_digamma : StrictMonoOn digamma (Ioi 0) :=
  strictMonoOn_digamma_Ioi

/-- `Real.digamma` is continuous on `(0, ∞)`. -/
theorem continuousOn_digamma_Ioi : ContinuousOn digamma (Ioi 0) := by
  simpa [funext polygamma_zero] using (contDiffOn_polygamma_Ioi 0).continuousOn

/-- `Real.digamma x → +∞` as `x → +∞`. -/
theorem tendsto_digamma_atTop : Tendsto digamma atTop atTop := by
  have hle : ∀ᶠ x in atTop, log x - 1 / x ≤ digamma x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    linarith [(abs_le.mp (abs_digamma_sub_log_le hx)).1]
  have hlog : Tendsto (fun x : ℝ ↦ log x - 1 / x) atTop atTop := by
    have h := tendsto_log_atTop.atTop_add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).neg
    simpa [sub_eq_add_neg] using h
  exact tendsto_atTop_mono' atTop hle hlog

/-- `Real.digamma x → -∞` as `x → 0⁺`. -/
theorem tendsto_digamma_nhdsWithin_zero : Tendsto digamma (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun x : ℝ ↦ digamma (x + 1)) (𝓝[>] 0) (𝓝 (digamma 1)) := by
    have hcont : ContinuousAt digamma 1 :=
      continuousOn_digamma_Ioi.continuousAt (Ioi_mem_nhds zero_lt_one)
    have hadd : Tendsto (fun x : ℝ ↦ x + 1) (𝓝[>] 0) (𝓝 1) := by
      have hc : Tendsto (fun x : ℝ ↦ x + 1) (𝓝 0) (𝓝 (0 + 1)) :=
        tendsto_id.add tendsto_const_nhds
      rw [zero_add] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    exact hcont.tendsto.comp hadd
  have hinv : Tendsto (fun x : ℝ ↦ -(1 / x)) (𝓝[>] 0) atBot := by
    have h := (tendsto_neg_atTop_atBot (G := ℝ)).comp tendsto_inv_nhdsGT_zero
    simpa only [one_div, Function.comp_def] using h
  have hsub : Tendsto (fun x : ℝ ↦ digamma (x + 1) + -(1 / x)) (𝓝[>] 0) atBot :=
    h1.add_atBot hinv
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [digamma_add_one hx]
  ring

end Papers.arxiv_2311_03003
