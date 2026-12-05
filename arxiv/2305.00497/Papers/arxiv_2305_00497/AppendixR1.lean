module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00497.WobblingKink
import PaperLib.Analysis.SpecialFunctions.SechPowerFourier
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Analytical Evaluation of the Time-Independent Radiation Term `R₁(x)` (Appendix A.1)

This module formalizes Appendix A.1 (`\label{AppendixA}`, Eqs. `(A.1)–(A.15)`) of
S. Navarro-Obregón, L. M. Nieto, and J. M. Queiruga, *Inclusion of radiation in the CCM approach
of the $\phi^4$ model* (`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)):

- Decomposition `(A.1)–(A.4)` of `leadingRadiation` into `radR1` and `radR2` via `radR0`, with
  integrability established using the exponential decay of `1 / sinh(π q / 2)` and the removable
  resonance at `q = ±2√2`.
- Exact imaginary part of `etaRad`, counterexample `im_etaRad_literal_ne` at `q = 1, x = π / 2`
  refuting the literal form of `(A.6)` omitting `1 / √((q^2 + 1)(q^2 + 4))`, and half-line parity
  reduction `(A.5)–(A.8)` to the Fourier integrals `r1AlphaInt`, `r1BetaInt`, `r1GammaInt`.
- Differentiation of `Real.integral_Ioi_mul_cos_div_sinh_pi_half` under the integral sign to
  evaluate the inhomogeneous source integrals in `(A.9)`, `(A.11)`, `(A.13)`.
- Closed forms `r1Alpha` `(A.10)`, `r1Beta` `(A.12)`, `r1Gamma` `(A.14)`, their boundary values,
  parities, uniform boundedness, ODE verification, uniqueness of bounded solutions of
  `v'' - a^2 v = 0` (`a > 0`) and `(D^2 - 4)(D^2 - 1) v = 0`, and exact identification with
  `r1AlphaInt`, `r1BetaInt`, `r1GammaInt`.
- Final closed form `radR1Closed` `(A.15)` valid for all `x : ℝ`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open Real (sech)
open scoped Topology

/-! ## Section 1: Exponential-Decay Bounds, `etaRad` Bounds, and Parametric Differentiation -/

private lemma integrable_exp_neg_half_abs :
    Integrable (fun q : ℝ ↦ Real.exp (-(1 / 2 * |q|))) := by
  simpa using TauCeti.integrable_exp_neg_mul_abs (half_pos zero_lt_one)
private lemma abs_pow_div_sinh_le (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ,
      |q ^ n / Real.sinh (Real.pi * q / 2)| ≤ C * Real.exp (-(1 / 2 * |q|)) := by
  set a : ℝ := Real.pi / 2
  have ha32 : 3 / 2 < a := by simp only [a]; linarith [Real.pi_gt_three]
  have ha_pos : 0 < a := by linarith
  set C : ℝ := max (Real.exp 1 / a) (4 * (n.factorial : ℝ))
  refine ⟨C, lt_max_of_lt_left (div_pos (Real.exp_pos 1) ha_pos), fun q ↦ ?_⟩
  rw [show Real.pi * q / 2 = a * q by simp only [a]; ring]
  rcases eq_or_ne q 0 with rfl | hq
  · simp only [zero_pow (by omega : n ≠ 0), zero_div, abs_zero]; positivity
  have hu : 0 < a * |q| := mul_pos ha_pos (abs_pos.mpr hq)
  have habs_sinh : |Real.sinh (a * q)| = Real.sinh (a * |q|) := by
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · rw [abs_of_neg (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg ha_pos hlt)),
        abs_of_neg hlt, mul_neg, Real.sinh_neg]
    · rw [abs_of_pos hgt, abs_of_pos (Real.sinh_pos_iff.mpr (by nlinarith))]
  rw [abs_div, abs_pow, habs_sinh]
  rcases le_or_gt |q| 1 with hle1 | hgt1
  · have hpow : |q| ^ n ≤ |q| := by
      have h := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (abs_nonneg q) hle1 : |q| ^ (n - 1) ≤ 1) (abs_nonneg q)
      rwa [← pow_succ, Nat.sub_add_cancel hn, one_mul] at h
    have hdiv : |q| ^ n / Real.sinh (a * |q|) ≤ 1 / a :=
      (div_le_div_of_nonneg_right hpow (Real.sinh_pos_iff.mpr hu).le).trans
        ((div_le_div_iff₀ (Real.sinh_pos_iff.mpr hu) ha_pos).mpr
          (by linarith [Real.self_le_sinh_iff.mpr hu.le]))
    have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-(1 / 2 * |q|)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    exact ((by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul hdiv hexp1 zero_le_one (by positivity) :
      |q| ^ n / Real.sinh (a * |q|) ≤ (Real.exp 1 / a) * Real.exp (-(1 / 2 * |q|)))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hexp_ge2 : 2 ≤ Real.exp (a * |q|) := (by linarith [Real.add_one_le_exp 1] :
        (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by nlinarith))
    have hsh_ge : Real.exp (a * |q|) / 4 ≤ Real.sinh (a * |q|) := by
      have hneg : Real.exp (-(a * |q|)) ≤ Real.exp (a * |q|) / 2 := by
        rw [Real.exp_neg]; exact (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
      rw [Real.sinh_eq]; linarith
    have hpow_le : |q| ^ n ≤ (n.factorial : ℝ) * Real.exp |q| := by
      have h := Real.pow_div_factorial_le_exp |q| (abs_nonneg q) n
      rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)), mul_comm] at h
    exact ((div_le_div₀ (by positivity) hpow_le (by positivity) hsh_ge).trans_eq
      (show (n.factorial : ℝ) * Real.exp |q| / (Real.exp (a * |q|) / 4) =
          (4 * (n.factorial : ℝ)) * Real.exp (|q| - a * |q|) by
        rw [Real.exp_sub]; field_simp [(Real.exp_pos _).ne'])).trans
      (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_pos _).le (by positivity))
private lemma norm_etaRad_le_four (q x : ℝ) : ‖etaRad q x‖ ≤ 4 := by
  rw [etaRad_apply, norm_mul, norm_div, show Complex.I * (q : ℂ) * (x : ℂ) =
      ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by norm_num) ?_
  have ht := abs_le.mp (Real.abs_tanh_le_one x)
  have h1 : ‖((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) : ℂ)‖ ≤ q ^ 2 + 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (Real.tanh x), sq_nonneg q]
  have h2 : ‖3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)‖ ≤ 3 * |q| := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_tanh_le_one x)
  have hsq := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg q] :
    (q ^ 2 + 2) ^ 2 ≤ (q ^ 2 + 1) * (q ^ 2 + 4))
  nlinarith [sq_nonneg (|q| - 1 / 2), sq_abs q, norm_sub_le
    ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) : ℂ) (3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ))]
private noncomputable def trigMode (isCos : Bool) (t : ℝ) : ℝ :=
  if isCos then Real.cos t else Real.sin t
private lemma abs_trigMode_le_one (isCos : Bool) (t : ℝ) : |trigMode isCos t| ≤ 1 := by
  cases isCos <;> simp [trigMode, Real.abs_sin_le_one, Real.abs_cos_le_one]
private lemma continuous_trigMode (isCos : Bool) : Continuous (trigMode isCos) := by
  cases isCos
  · rw [show trigMode false = Real.sin from funext fun _ ↦ rfl]; exact Real.continuous_sin
  · rw [show trigMode true = Real.cos from funext fun _ ↦ rfl]; exact Real.continuous_cos
private lemma hasDerivAt_Ioi_fourier_trig (isCos : Bool) {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    {C₀ C₁ : ℝ} (hb₀ : ∀ q ∈ Ioi (0 : ℝ), |g q| ≤ C₀ * Real.exp (-(1 / 2 * |q|)))
    (hb₁ : ∀ q ∈ Ioi (0 : ℝ), |q * g q| ≤ C₁ * Real.exp (-(1 / 2 * |q|))) (x : ℝ) :
    IntegrableOn (fun q ↦ g q * trigMode isCos (q * x)) (Ioi 0) ∧
      HasDerivAt (fun y ↦ ∫ q in Ioi (0 : ℝ), g q * trigMode isCos (q * y))
        ((if isCos then -1 else 1) *
          ∫ q in Ioi (0 : ℝ), (q * g q) * trigMode (!isCos) (q * x)) x := by
  let ψ : ℝ → ℝ := fun t ↦ (if isCos then -1 else 1) * trigMode (!isCos) t
  have hψc : Continuous ψ := continuous_const.mul (continuous_trigMode (!isCos))
  have hψb : ∀ t, |ψ t| ≤ 1 := fun t ↦ by
    cases isCos <;> simp [ψ, trigMode, Real.abs_sin_le_one, Real.abs_cos_le_one]
  have hd : ∀ t, HasDerivAt (fun s ↦ trigMode isCos s) (ψ t) t := fun t ↦ by
    cases isCos <;> [simpa [trigMode, ψ] using Real.hasDerivAt_sin t;
      simpa [trigMode, ψ] using Real.hasDerivAt_cos t]
  have hint : ∀ y : ℝ, IntegrableOn (fun q ↦ g q * trigMode isCos (q * y)) (Ioi 0) := fun y ↦ by
    refine (integrable_exp_neg_half_abs.integrableOn.const_mul C₀).mono'
      ((hg.mul ((continuous_trigMode isCos).comp
        (continuous_id.mul continuous_const)).continuousOn).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_trigMode_le_one isCos _)).trans (hb₀ q hq)
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y q ↦ g q * trigMode isCos (q * y)) (F' := fun y q ↦ (q * g q) * ψ (q * y))
    (bound := fun q ↦ C₁ * Real.exp (-(1 / 2 * |q|)))
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    (.of_forall fun y ↦ (hint y).aestronglyMeasurable) (hint x)
    (((continuousOn_id.mul hg).mul
      (hψc.comp (continuous_id.mul continuous_const)).continuousOn).aestronglyMeasurable
      measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq y _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hψb (q * y))).trans (hb₁ q hq))
    (integrable_exp_neg_half_abs.integrableOn.const_mul C₁)
    (.of_forall fun q y _ ↦ (((hd (q * y)).comp y
      ((hasDerivAt_id y).const_mul q)).const_mul (g q)).congr_deriv (by ring))
  refine ⟨hint x, hdiff.2.congr_deriv ?_⟩
  rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun q ↦ by dsimp only [ψ]; ring)

/-! ## Section 2: Radiation Decomposition `(A.1)–(A.4)` -/

/-- Spectral envelope `R₀(q)` defined in `(A.4)`. -/
noncomputable def radR0 (A₀ q : ℝ) : ℝ :=
  3 * A₀ ^ 2 / 64 * (q ^ 2 * (q ^ 2 - 2)) /
    (Real.sqrt (q ^ 2 + 1) * omegaRad q * (4 * omegaShape ^ 2 - omegaRad q ^ 2) *
      Real.sinh (Real.pi * q / 2))
theorem radR0_def : radR0 = fun A₀ q ↦ 3 * A₀ ^ 2 / 64 * (q ^ 2 * (q ^ 2 - 2)) /
    (Real.sqrt (q ^ 2 + 1) * omegaRad q * (4 * omegaShape ^ 2 - omegaRad q ^ 2) *
      Real.sinh (Real.pi * q / 2)) := by rfl
@[simp] theorem radR0_apply (A₀ q : ℝ) : radR0 A₀ q = 3 * A₀ ^ 2 / 64 * (q ^ 2 * (q ^ 2 - 2)) /
    (Real.sqrt (q ^ 2 + 1) * omegaRad q * (4 * omegaShape ^ 2 - omegaRad q ^ 2) *
      Real.sinh (Real.pi * q / 2)) := by rfl
theorem radR0_neg (A₀ q : ℝ) : radR0 A₀ (-q) = -radR0 A₀ q := by
  simp only [radR0_apply, neg_sq, omegaRad_neg, mul_neg, neg_div, Real.sinh_neg, div_neg]

/-- Time-independent radiation contribution `R₁(x)` defined in `(A.2)`. -/
noncomputable def radR1 (A₀ x : ℝ) : ℂ :=
  Complex.I * ∫ q : ℝ, (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
    etaRad q x
theorem radR1_def : radR1 = fun A₀ x ↦ Complex.I * ∫ q : ℝ,
    (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) * etaRad q x := by rfl
@[simp] theorem radR1_apply (A₀ x : ℝ) : radR1 A₀ x = Complex.I * ∫ q : ℝ,
    (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) * etaRad q x := by rfl

/-- Time-dependent radiation contribution `R₂(x, t)` defined in `(A.3)`. -/
noncomputable def radR2 (A₀ x t : ℝ) : ℂ :=
  -Complex.I * ∫ q : ℝ, (radR0 A₀ q : ℂ) *
    ((omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
      (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t) : ℝ) : ℂ) *
    etaRad q x
theorem radR2_def : radR2 = fun A₀ x t ↦ -Complex.I * ∫ q : ℝ, (radR0 A₀ q : ℂ) *
    ((omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
      (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t) : ℝ) : ℂ) *
    etaRad q x := by rfl
@[simp] theorem radR2_apply (A₀ x t : ℝ) : radR2 A₀ x t = -Complex.I * ∫ q : ℝ,
    (radR0 A₀ q : ℂ) * ((omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
      (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t) : ℝ) : ℂ) *
    etaRad q x := by rfl

theorem radR0_mul_res_ae (A₀ : ℝ) :
    ∀ᵐ q : ℝ, radR0 A₀ q * (4 * omegaShape ^ 2 - omegaRad q ^ 2) =
      3 * A₀ ^ 2 / 64 * (q ^ 2 * (q ^ 2 - 2)) /
        (Real.sqrt (q ^ 2 + 1) * omegaRad q * Real.sinh (Real.pi * q / 2)) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (2 * Real.sqrt 2)),
    compl_mem_ae_iff.mpr (measure_singleton (-(2 * Real.sqrt 2)))] with q hq1 hq2
  have hq8 : q ^ 2 ≠ 8 := fun h ↦ (mul_eq_zero.mp (by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] :
      (q - 2 * Real.sqrt 2) * (q + 2 * Real.sqrt 2) = 0)).elim
    (fun hs ↦ hq1 (sub_eq_zero.mp hs)) (fun ha ↦ hq2 (eq_neg_of_add_eq_zero_left ha))
  have hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 ≠ 0 := by
    rw [omegaShape_sq, omegaRad_sq]; intro h; exact hq8 (by linarith)
  rw [radR0_apply]; field_simp [hres]

private lemma abs_sub_two_mul_le (a b : ℝ) : |a - 2 * b| ≤ |a| + 2 * |b| :=
  (abs_sub _ _).trans_eq (by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num])
private lemma bound_q2_sub_two_div_sinh :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ,
      |q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2)| ≤ C * Real.exp (-(1 / 2 * |q|)) := by
  obtain ⟨C₂, _, hb₂⟩ := abs_pow_div_sinh_le 2 (by decide)
  obtain ⟨C₄, _, hb₄⟩ := abs_pow_div_sinh_le 4 (by decide)
  refine ⟨C₄ + 2 * C₂, by positivity, fun q ↦ ?_⟩
  rw [show q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2) =
      q ^ 4 / Real.sinh (Real.pi * q / 2) - 2 * (q ^ 2 / Real.sinh (Real.pi * q / 2)) by ring]
  linarith [abs_sub_two_mul_le (q ^ 4 / Real.sinh (Real.pi * q / 2))
    (q ^ 2 / Real.sinh (Real.pi * q / 2)), hb₄ q, hb₂ q]
private lemma one_le_sqrt_q2_add_one (q : ℝ) : 1 ≤ Real.sqrt (q ^ 2 + 1) :=
  Real.one_le_sqrt.mpr (by linarith [sq_nonneg q])

theorem integrable_radR1_integrand (A₀ x : ℝ) :
    Integrable (fun q : ℝ ↦
      (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) * etaRad q x) := by
  obtain ⟨C, _, hC⟩ := bound_q2_sub_two_div_sinh
  refine (integrable_exp_neg_half_abs.const_mul (4 * (3 * A₀ ^ 2 / 64 * C))).mono'
    (Measurable.aestronglyMeasurable
      (by simp_rw [radR0_apply, omegaRad_apply, etaRad_apply]; fun_prop)) ?_
  filter_upwards [radR0_mul_res_ae A₀] with q hq
  have hden : 1 ≤ Real.sqrt (q ^ 2 + 1) * omegaRad q := by
    nlinarith [one_le_sqrt_q2_add_one q, two_le_omegaRad q]
  rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, hq,
    show 3 * A₀ ^ 2 / 64 * (q ^ 2 * (q ^ 2 - 2)) /
        (Real.sqrt (q ^ 2 + 1) * omegaRad q * Real.sinh (Real.pi * q / 2)) =
      (3 * A₀ ^ 2 / 64) * (q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2)) /
        (Real.sqrt (q ^ 2 + 1) * omegaRad q) by ring, abs_div, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 3 * A₀ ^ 2 / 64), abs_of_pos (by linarith :
      0 < Real.sqrt (q ^ 2 + 1) * omegaRad q)]
  have h1 : 3 * A₀ ^ 2 / 64 * |q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2)| /
      (Real.sqrt (q ^ 2 + 1) * omegaRad q) ≤ 3 * A₀ ^ 2 / 64 * C * Real.exp (-(1 / 2 * |q|)) :=
    (div_le_self (by positivity) hden).trans
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hC q) (by positivity))
  exact (mul_le_mul h1 (norm_etaRad_le_four q x) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

private lemma abs_radR2_kernel_le (q t : ℝ) :
    |(omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
        (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t)) /
        (omegaRad q * (4 * omegaShape ^ 2 - omegaRad q ^ 2))| ≤ |t| + 1 / 2 := by
  by_cases hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 = 0
  · rw [hres, mul_zero, div_zero, abs_zero]; positivity
  have hsum : 0 < 2 * omegaShape + omegaRad q :=
    add_pos (mul_pos two_pos omegaShape_pos) (omegaRad_pos q)
  have hdiff : 2 * omegaShape - omegaRad q ≠ 0 :=
    fun hd ↦ hres (by linear_combination (2 * omegaShape + omegaRad q) * hd)
  rw [show (omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
        (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t)) /
        (omegaRad q * (4 * omegaShape ^ 2 - omegaRad q ^ 2)) =
      (omegaRad q / (2 * omegaShape + omegaRad q)) *
        ((Real.cos (2 * omegaShape * t) - Real.cos (omegaRad q * t)) /
          (2 * omegaShape - omegaRad q)) + Real.cos (omegaRad q * t) / omegaRad q by
    rw [show 4 * omegaShape ^ 2 - omegaRad q ^ 2 =
      (2 * omegaShape - omegaRad q) * (2 * omegaShape + omegaRad q) by ring]
    field_simp [(omegaRad_pos q).ne', hdiff, hsum.ne']; ring]
  have hcd : |(Real.cos (2 * omegaShape * t) - Real.cos (omegaRad q * t)) /
      (2 * omegaShape - omegaRad q)| ≤ |t| := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hdiff)]
    exact (Real.abs_cos_sub_cos_le _ _).trans_eq (by rw [← sub_mul, abs_mul, mul_comm])
  have hf : |omegaRad q / (2 * omegaShape + omegaRad q)| ≤ 1 := by
    rw [abs_of_pos (div_pos (omegaRad_pos q) hsum), div_le_one hsum]; linarith [omegaShape_pos]
  have hc2 : |Real.cos (omegaRad q * t) / omegaRad q| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (omegaRad_pos q)]
    refine (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (omegaRad_pos q).le).trans ?_
    rw [one_div]; exact (inv_anti₀ (by norm_num) (two_le_omegaRad q)).trans_eq (by norm_num)
  have hadd := (abs_add_le ((omegaRad q / (2 * omegaShape + omegaRad q)) *
    ((Real.cos (2 * omegaShape * t) - Real.cos (omegaRad q * t)) /
      (2 * omegaShape - omegaRad q))) (Real.cos (omegaRad q * t) / omegaRad q)).trans_eq
    (by rw [abs_mul])
  linarith [mul_le_mul hf hcd (abs_nonneg _) zero_le_one]

theorem integrable_radR2_integrand (A₀ x t : ℝ) :
    Integrable (fun q : ℝ ↦ (radR0 A₀ q : ℂ) *
      ((omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
        (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t) : ℝ) : ℂ) *
      etaRad q x) := by
  obtain ⟨C, _, hC⟩ := bound_q2_sub_two_div_sinh
  refine (integrable_exp_neg_half_abs.const_mul
    (4 * (3 * A₀ ^ 2 / 64 * C * (|t| + 1 / 2)))).mono'
    (Measurable.aestronglyMeasurable
      (by simp_rw [radR0_apply, omegaRad_apply, etaRad_apply]; fun_prop))
    (.of_forall fun q ↦ ?_)
  rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    show radR0 A₀ q * (omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
        (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t)) =
      (3 * A₀ ^ 2 / 64) * (q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2)) /
        Real.sqrt (q ^ 2 + 1) *
        ((omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
          (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t)) /
          (omegaRad q * (4 * omegaShape ^ 2 - omegaRad q ^ 2))) by
      rw [radR0_apply]; simp only [div_eq_mul_inv, mul_inv]; ring,
    abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * A₀ ^ 2 / 64),
    abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  have h1 : 3 * A₀ ^ 2 / 64 * |q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2)| /
      Real.sqrt (q ^ 2 + 1) ≤ 3 * A₀ ^ 2 / 64 * C * Real.exp (-(1 / 2 * |q|)) :=
    (div_le_self (by positivity) (one_le_sqrt_q2_add_one q)).trans
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hC q) (by positivity))
  exact (mul_le_mul (mul_le_mul h1 (abs_radR2_kernel_le q t) (abs_nonneg _) (by positivity))
    (norm_etaRad_le_four q x) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma forcedRadAmplitude_eq_radR0_split (A₀ q t : ℝ) :
    forcedRadAmplitude A₀ q t =
      Complex.I * (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) +
        (-Complex.I) * (radR0 A₀ q : ℂ) * ((omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
          (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t) : ℝ) : ℂ) := by
  by_cases hq0 : q = 0
  · subst hq0; rw [forcedRadAmplitude_apply, shapeSourceOverlap_zero, radR0_apply]; simp
  by_cases hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 = 0
  · rw [forcedRadAmplitude_apply, radR0_apply, hres]; simp
  have hsh : Real.sinh (Real.pi * q / 2) ≠ 0 :=
    Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hq0) two_ne_zero)
  have hsq : Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) = omegaRad q / Real.sqrt (q ^ 2 + 1) := by
    rw [Real.sqrt_div (by positivity), omegaRad_apply]
  rw [forcedRadAmplitude_apply, shapeSourceOverlap_eq hq0, hsq, radR0_apply]; push_cast
  field_simp [(by exact_mod_cast Real.pi_ne_zero : (Real.pi : ℂ) ≠ 0),
    (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (q ^ 2 + 1)).ne' :
      (Real.sqrt (q ^ 2 + 1) : ℂ) ≠ 0),
    (by exact_mod_cast (omegaRad_pos q).ne' : (omegaRad q : ℂ) ≠ 0),
    (by exact_mod_cast hres : (4 * (omegaShape : ℂ) ^ 2 - (omegaRad q : ℂ) ^ 2) ≠ 0),
    (by exact_mod_cast hsh : (Real.sinh (Real.pi * q / 2) : ℂ) ≠ 0)]
  ring

theorem integrable_forcedRadAmplitude_mul_etaRad (A₀ x t : ℝ) :
    Integrable (fun q : ℝ ↦ forcedRadAmplitude A₀ q t * etaRad q x) := by
  refine (((integrable_radR1_integrand A₀ x).const_mul Complex.I).add
    ((integrable_radR2_integrand A₀ x t).const_mul (-Complex.I))).congr (.of_forall fun q ↦ ?_)
  simp only [Pi.add_apply, forcedRadAmplitude_eq_radR0_split]; ring

/-- Decomposition `(A.1)`: `R(x, t) = R₁(x) + R₂(x, t)`. -/
theorem leadingRadiation_eq_radR1_add_radR2 (A₀ x t : ℝ) :
    leadingRadiation A₀ x t = radR1 A₀ x + radR2 A₀ x t := by
  rw [leadingRadiation_apply, radR1_apply, radR2_apply, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((integrable_radR1_integrand A₀ x).const_mul _)
      ((integrable_radR2_integrand A₀ x t).const_mul _)]
  exact integral_congr_ae (.of_forall fun q ↦ by
    dsimp only; rw [forcedRadAmplitude_eq_radR0_split]; ring)

/-! ## Section 3: `Im(η_q(x))`, Counterexample to `(A.6)`, and Parity Split `(A.5)–(A.8)` -/

/-- Exact imaginary part of the scattering eigenmode `η_q(x)`, supplying the missing
`1 / √((q^2 + 1)(q^2 + 4))` normalization factor omitted in literal `(A.6)`. -/
theorem im_etaRad (q x : ℝ) :
    (etaRad q x).im =
      (-(q ^ 2 + 1) * Real.sin (q * x) - 3 * q * Real.tanh x * Real.cos (q * x) +
        3 * Real.tanh x ^ 2 * Real.sin (q * x)) / Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) := by
  rw [etaRad_apply, show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.mul_im, Complex.mul_re,
    Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.im_ofNat, Complex.re_ofNat]
  ring

/-- Counterexample at `q = 1, x = π / 2` refuting the literal source print `(A.6)`,
which omits the normalization factor `1 / √((q^2 + 1)(q^2 + 4))`. -/
theorem im_etaRad_literal_ne :
    (etaRad 1 (Real.pi / 2)).im ≠
      -((1 : ℝ) ^ 2 + 1) * Real.sin (1 * (Real.pi / 2)) -
        3 * 1 * Real.tanh (Real.pi / 2) * Real.cos (1 * (Real.pi / 2)) +
        3 * Real.tanh (Real.pi / 2) ^ 2 * Real.sin (1 * (Real.pi / 2)) := by
  rw [im_etaRad]
  set rhs : ℝ := -((1 : ℝ) ^ 2 + 1) * Real.sin (1 * (Real.pi / 2)) -
      3 * 1 * Real.tanh (Real.pi / 2) * Real.cos (1 * (Real.pi / 2)) +
      3 * Real.tanh (Real.pi / 2) ^ 2 * Real.sin (1 * (Real.pi / 2))
  have hexp32 : 4 < Real.exp (3 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hcosh_gt : 2 < Real.cosh (Real.pi / 2) := by
    have he := hexp32.trans_le (Real.exp_le_exp.mpr
      (by linarith [Real.pi_gt_three] : 3 / 2 ≤ Real.pi / 2))
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(Real.pi / 2))]
  have ht2 : 3 / 4 < Real.tanh (Real.pi / 2) ^ 2 := by
    have hsech : sech (Real.pi / 2) ^ 2 < 1 / 4 := by
      rw [Real.sech_def, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
    linarith [Real.tanh_sq_add_sech_sq (Real.pi / 2)]
  have hrhs_pos : 0 < rhs := by
    dsimp only [rhs]; simp only [one_mul, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero,
      sub_zero, mul_one]; norm_num at ht2 ⊢; linarith
  have hs_gt : 1 < Real.sqrt (((1 : ℝ) ^ 2 + 1) * ((1 : ℝ) ^ 2 + 4)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  intro h; have heq := h; rw [div_eq_iff (by linarith)] at heq; nlinarith [hrhs_pos, hs_gt]

/-- First half-line Fourier integral `α(x)` in `(A.7)`–`(A.8)`. -/
noncomputable def r1AlphaInt (x : ℝ) : ℝ :=
  ∫ q in Set.Ioi (0 : ℝ),
    q ^ 2 * (q ^ 2 - 2) * Real.sin (q * x) / ((q ^ 2 + 4) * Real.sinh (Real.pi * q / 2))
theorem r1AlphaInt_def : r1AlphaInt = fun x ↦ ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (q ^ 2 - 2) *
    Real.sin (q * x) / ((q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) := by rfl
@[simp] theorem r1AlphaInt_apply (x : ℝ) : r1AlphaInt x = ∫ q in Set.Ioi (0 : ℝ),
    q ^ 2 * (q ^ 2 - 2) * Real.sin (q * x) /
      ((q ^ 2 + 4) * Real.sinh (Real.pi * q / 2)) := by rfl

/-- Second half-line Fourier integral `β(x)` in `(A.7)`–`(A.8)`. -/
noncomputable def r1BetaInt (x : ℝ) : ℝ :=
  ∫ q in Set.Ioi (0 : ℝ), q ^ 3 * (q ^ 2 - 2) * Real.cos (q * x) /
    ((q ^ 2 + 4) * (q ^ 2 + 1) * Real.sinh (Real.pi * q / 2))
theorem r1BetaInt_def : r1BetaInt = fun x ↦ ∫ q in Set.Ioi (0 : ℝ), q ^ 3 * (q ^ 2 - 2) *
    Real.cos (q * x) / ((q ^ 2 + 4) * (q ^ 2 + 1) * Real.sinh (Real.pi * q / 2)) := by rfl
@[simp] theorem r1BetaInt_apply (x : ℝ) : r1BetaInt x = ∫ q in Set.Ioi (0 : ℝ),
    q ^ 3 * (q ^ 2 - 2) * Real.cos (q * x) /
      ((q ^ 2 + 4) * (q ^ 2 + 1) * Real.sinh (Real.pi * q / 2)) := by rfl

/-- Third half-line Fourier integral `γ(x)` in `(A.7)`–`(A.8)`. -/
noncomputable def r1GammaInt (x : ℝ) : ℝ :=
  ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (q ^ 2 - 2) * Real.sin (q * x) /
    ((q ^ 2 + 4) * (q ^ 2 + 1) * Real.sinh (Real.pi * q / 2))
theorem r1GammaInt_def : r1GammaInt = fun x ↦ ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (q ^ 2 - 2) *
    Real.sin (q * x) / ((q ^ 2 + 4) * (q ^ 2 + 1) * Real.sinh (Real.pi * q / 2)) := by rfl
@[simp] theorem r1GammaInt_apply (x : ℝ) : r1GammaInt x = ∫ q in Set.Ioi (0 : ℝ),
    q ^ 2 * (q ^ 2 - 2) * Real.sin (q * x) /
      ((q ^ 2 + 4) * (q ^ 2 + 1) * Real.sinh (Real.pi * q / 2)) := by rfl

/-- Half-line parity reduction `(A.5)` expressing `R₁(x)` in terms of `Im(η_q(x))`. -/
theorem radR1_eq_halfline_im (A₀ x : ℝ) :
    radR1 A₀ x = ((-2 * ∫ q in Set.Ioi (0 : ℝ),
      radR0 A₀ q * (4 * omegaShape ^ 2 - omegaRad q ^ 2) * (etaRad q x).im : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun q ↦ Complex.I *
    ((radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) * etaRad q x)
  let g : ℝ → ℂ := fun q ↦
    ((-2 * (radR0 A₀ q * (4 * omegaShape ^ 2 - omegaRad q ^ 2) * (etaRad q x).im) : ℝ) : ℂ)
  have hf_int : Integrable f := (integrable_radR1_integrand A₀ x).const_mul Complex.I
  have hfg : (fun q ↦ f q + f (-q)) = g := funext fun q ↦ by
    dsimp only [f, g]; rw [radR0_neg, omegaRad_neg, etaRad_neg_eq_conj]
    set c : ℂ := (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ)
    rw [show Complex.I * (c * etaRad q x) + Complex.I * ((-radR0 A₀ q : ℝ) *
          ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (etaRad q x)) =
        Complex.I * c * (etaRad q x - starRingEnd ℂ (etaRad q x)) by
          simp only [c]; push_cast; ring,
      Complex.sub_conj, show Complex.I * c * (↑(2 * (etaRad q x).im) * Complex.I) =
        Complex.I ^ 2 * (2 * c * ((etaRad q x).im : ℂ)) by push_cast; ring, Complex.I_sq]
    simp only [c]; push_cast; ring
  have hg_int : Integrable g := hfg ▸ hf_int.add hf_int.comp_neg
  have hg_even : ∀ q : ℝ, g (-q) = g q := fun q ↦ by
    dsimp only [g]; rw [radR0_neg, omegaRad_neg, etaRad_neg_eq_conj, Complex.conj_im]
    congr 1; ring
  have hneg : (∫ q : ℝ, f (-q)) = ∫ q : ℝ, f q := by
    simpa using MeasureTheory.Measure.integral_comp_mul_left f (-1)
  have hsum : (2 : ℂ) * ∫ q : ℝ, f q = ∫ q : ℝ, g q := by
    rw [two_mul]; nth_rw 2 [← hneg]; rw [← integral_add hf_int hf_int.comp_neg, hfg]
  have hsplit : ∫ q : ℝ, g q = (2 : ℂ) * ∫ q in Set.Ioi (0 : ℝ), g q := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hg_int.integrableOn hg_int.integrableOn,
      setIntegral_congr_fun measurableSet_Iic fun q _ ↦ (hg_even q).symm,
      integral_comp_neg_Iic, neg_zero, two_mul]
  have hg_real : IntegrableOn (fun q : ℝ ↦
      radR0 A₀ q * (4 * omegaShape ^ 2 - omegaRad q ^ 2) * (etaRad q x).im) (Ioi 0) :=
    (show (fun q : ℝ ↦ radR0 A₀ q * (4 * omegaShape ^ 2 - omegaRad q ^ 2) * (etaRad q x).im) =
      fun q ↦ -(1 / 2) * (g q).re from funext fun q ↦ by simp only [g, Complex.ofReal_re]; ring) ▸
      (Complex.reCLM.integrable_comp hg_int.integrableOn).const_mul (-(1 / 2))
  rw [show radR1 A₀ x = ∫ q : ℝ, f q by rw [radR1_apply, ← integral_const_mul],
    mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (hsum.trans hsplit)]
  have hclm := Complex.ofRealCLM.integral_comp_comm (hg_real.const_mul (-2))
  simp only [Complex.ofRealCLM_apply, integral_const_mul] at hclm; exact hclm

private lemma bound_rat_div_sinh (p : ℕ) (hp : 1 ≤ p) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Ioi (0 : ℝ),
      |q ^ p * (q ^ 2 - 2) / ((q ^ 2 + 4) * (q ^ 2 + 1) ^ k * Real.sinh (Real.pi * q / 2))| ≤
        C * Real.exp (-(1 / 2 * |q|)) := by
  obtain ⟨Cp, _, hbp⟩ := abs_pow_div_sinh_le p hp
  obtain ⟨Cp2, _, hbp2⟩ := abs_pow_div_sinh_le (p + 2) (by omega)
  refine ⟨Cp2 + 2 * Cp, by positivity, fun q _ ↦ ?_⟩
  have hden : 1 ≤ (q ^ 2 + 4) * (q ^ 2 + 1) ^ k :=
    one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg q])
      (one_le_pow₀ (by linarith [sq_nonneg q]))
  rw [show q ^ p * (q ^ 2 - 2) / ((q ^ 2 + 4) * (q ^ 2 + 1) ^ k * Real.sinh (Real.pi * q / 2)) =
      (q ^ (p + 2) / Real.sinh (Real.pi * q / 2) - 2 * (q ^ p / Real.sinh (Real.pi * q / 2))) /
        ((q ^ 2 + 4) * (q ^ 2 + 1) ^ k) by simp only [div_eq_mul_inv, mul_inv]; ring,
    abs_div, abs_of_pos (by positivity : 0 < (q ^ 2 + 4) * (q ^ 2 + 1) ^ k)]
  refine (div_le_self (abs_nonneg _) hden).trans ?_
  linarith [abs_sub_two_mul_le (q ^ (p + 2) / Real.sinh (Real.pi * q / 2))
    (q ^ p / Real.sinh (Real.pi * q / 2)), hbp2 q, hbp q]
private lemma contOn_rat_div_sinh (p k : ℕ) :
    ContinuousOn (fun q : ℝ ↦ q ^ p * (q ^ 2 - 2) /
      ((q ^ 2 + 4) * (q ^ 2 + 1) ^ k * Real.sinh (Real.pi * q / 2))) (Ioi 0) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦ by
    have hsh := Real.sinh_ne_zero.mpr (div_pos (mul_pos Real.pi_pos hq) two_pos).ne'; positivity
private noncomputable def fourierRat (isCos : Bool) (p k : ℕ) (x : ℝ) : ℝ :=
  ∫ q in Ioi (0 : ℝ), q ^ p * (q ^ 2 - 2) /
    ((q ^ 2 + 4) * (q ^ 2 + 1) ^ k * Real.sinh (Real.pi * q / 2)) * trigMode isCos (q * x)
private lemma hasDerivAt_fourierRat (isCos : Bool) (p k : ℕ) (hp : 1 ≤ p) (x : ℝ) :
    IntegrableOn (fun q : ℝ ↦ q ^ p * (q ^ 2 - 2) /
        ((q ^ 2 + 4) * (q ^ 2 + 1) ^ k * Real.sinh (Real.pi * q / 2)) * trigMode isCos (q * x))
        (Ioi 0) ∧
      HasDerivAt (fourierRat isCos p k)
        ((if isCos then -1 else 1) * fourierRat (!isCos) (p + 1) k x) x := by
  obtain ⟨C₀, _, hC₀⟩ := bound_rat_div_sinh p hp k
  obtain ⟨C₁, _, hC₁⟩ := bound_rat_div_sinh (p + 1) (by omega) k
  have h := hasDerivAt_Ioi_fourier_trig isCos (contOn_rat_div_sinh p k) hC₀ (fun q hq ↦ by
    simpa only [show q * (q ^ p * (q ^ 2 - 2) / ((q ^ 2 + 4) * (q ^ 2 + 1) ^ k *
      Real.sinh (Real.pi * q / 2))) = q ^ (p + 1) * (q ^ 2 - 2) /
      ((q ^ 2 + 4) * (q ^ 2 + 1) ^ k * Real.sinh (Real.pi * q / 2)) by ring] using hC₁ q hq) x
  refine ⟨h.1, h.2.congr_deriv ?_⟩
  dsimp only [fourierRat]; congr 1; exact integral_congr_ae (.of_forall fun q ↦ by ring)
private lemma hasDerivAt_fourierRat_simp {isCos : Bool} {p k : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    HasDerivAt (fourierRat isCos p k)
      (if isCos then -fourierRat false (p + 1) k x else fourierRat true (p + 1) k x) x := by
  have h := (hasDerivAt_fourierRat isCos p k hp x).2; cases isCos <;> simpa using h

theorem integrableOn_r1AlphaInt (x : ℝ) :
    IntegrableOn (fun q : ℝ ↦ q ^ 2 * (q ^ 2 - 2) * Real.sin (q * x) /
      ((q ^ 2 + 4) * Real.sinh (Real.pi * q / 2))) (Ioi 0) :=
  (hasDerivAt_fourierRat false 2 0 (by decide) x).1.congr
    (.of_forall fun _ ↦ by dsimp only; simp [trigMode]; ring)
theorem integrableOn_r1BetaInt (x : ℝ) :
    IntegrableOn (fun q : ℝ ↦ q ^ 3 * (q ^ 2 - 2) * Real.cos (q * x) /
      ((q ^ 2 + 4) * (q ^ 2 + 1) * Real.sinh (Real.pi * q / 2))) (Ioi 0) :=
  (hasDerivAt_fourierRat true 3 1 (by decide) x).1.congr
    (.of_forall fun _ ↦ by dsimp only; simp [trigMode]; ring)
theorem integrableOn_r1GammaInt (x : ℝ) :
    IntegrableOn (fun q : ℝ ↦ q ^ 2 * (q ^ 2 - 2) * Real.sin (q * x) /
      ((q ^ 2 + 4) * (q ^ 2 + 1) * Real.sinh (Real.pi * q / 2))) (Ioi 0) :=
  (hasDerivAt_fourierRat false 2 1 (by decide) x).1.congr
    (.of_forall fun _ ↦ by dsimp only; simp [trigMode]; ring)

/-- Integral splitting `(A.7)–(A.8)` expressing
`R₁(x)` in terms of `r1AlphaInt`, `r1BetaInt`, and `r1GammaInt`. -/
theorem radR1_eq_r1PartsInt (A₀ x : ℝ) :
    radR1 A₀ x = ((3 * A₀ ^ 2 / 32 * (r1AlphaInt x + 3 * Real.tanh x * r1BetaInt x -
      3 * Real.tanh x ^ 2 * r1GammaInt x) : ℝ) : ℂ) := by
  rw [radR1_eq_halfline_im]; congr 1
  have h1 := integrableOn_r1AlphaInt x
  have h2 := (integrableOn_r1BetaInt x).const_mul (3 * Real.tanh x)
  have h3 := (integrableOn_r1GammaInt x).const_mul (3 * Real.tanh x ^ 2)
  rw [r1AlphaInt_apply, r1BetaInt_apply, r1GammaInt_apply, ← integral_const_mul (3 * Real.tanh x),
    ← integral_const_mul (3 * Real.tanh x ^ 2), ← integral_add h1 h2,
    ← integral_sub _ h3, ← integral_const_mul (3 * A₀ ^ 2 / 32), ← integral_const_mul (-2 : ℝ)]
  swap; · exact h1.add h2
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (radR0_mul_res_ae A₀),
    ae_restrict_mem measurableSet_Ioi] with q hq hq0
  rw [← mul_assoc (-2 : ℝ) (radR0 A₀ q * (4 * omegaShape ^ 2 - omegaRad q ^ 2)) _, hq, im_etaRad]
  have hs : Real.sqrt (q ^ 2 + 1) * omegaRad q * Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) =
      (q ^ 2 + 1) * (q ^ 2 + 4) := by
    rw [omegaRad_apply, ← Real.sqrt_mul (by positivity), ← sq, Real.sq_sqrt (by positivity)]
  have hq1 : q ^ 2 + 1 ≠ 0 := by positivity
  have hq4 : q ^ 2 + 4 ≠ 0 := by positivity
  have hsh : Real.sinh (Real.pi * q / 2) ≠ 0 :=
    Real.sinh_ne_zero.mpr (div_pos (mul_pos Real.pi_pos hq0) two_pos).ne'
  rw [show -2 * (3 * A₀ ^ 2 / 64 * (q ^ 2 * (q ^ 2 - 2)) /
        (Real.sqrt (q ^ 2 + 1) * omegaRad q * Real.sinh (Real.pi * q / 2))) *
        ((-(q ^ 2 + 1) * Real.sin (q * x) - 3 * q * Real.tanh x * Real.cos (q * x) +
          3 * Real.tanh x ^ 2 * Real.sin (q * x)) / Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4))) =
      3 * A₀ ^ 2 / 32 * (q ^ 2 * (q ^ 2 - 2)) *
        ((q ^ 2 + 1) * Real.sin (q * x) + 3 * q * Real.tanh x * Real.cos (q * x) -
          3 * Real.tanh x ^ 2 * Real.sin (q * x)) /
        ((Real.sqrt (q ^ 2 + 1) * omegaRad q * Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4))) *
          Real.sinh (Real.pi * q / 2)) by ring, hs]
  field_simp [hq1, hq4, hsh]

/-! ## Section 4: Differentiating `sech^2` Fourier Integral and Integral ODEs -/

private lemma contOn_pow_div_sinh (p : ℕ) :
    ContinuousOn (fun q : ℝ ↦ q ^ p / Real.sinh (Real.pi * q / 2)) (Ioi 0) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦
    Real.sinh_ne_zero.mpr (div_pos (mul_pos Real.pi_pos hq) two_pos).ne'
private lemma hasDerivAt_Ioi_pow_trig (isCos : Bool) (p : ℕ) (hp : 1 ≤ p) (x : ℝ) :
    IntegrableOn (fun q : ℝ ↦
        q ^ p * trigMode isCos (q * x) / Real.sinh (Real.pi * q / 2)) (Ioi 0) ∧
      HasDerivAt (fun y ↦ ∫ q in Ioi (0 : ℝ),
        q ^ p * trigMode isCos (q * y) / Real.sinh (Real.pi * q / 2))
        ((if isCos then -1 else 1) * ∫ q in Ioi (0 : ℝ),
          q ^ (p + 1) * trigMode (!isCos) (q * x) / Real.sinh (Real.pi * q / 2)) x := by
  obtain ⟨C₀, _, hC₀⟩ := abs_pow_div_sinh_le p hp
  obtain ⟨C₁, _, hC₁⟩ := abs_pow_div_sinh_le (p + 1) (by omega)
  have h := hasDerivAt_Ioi_fourier_trig isCos (contOn_pow_div_sinh p) (fun q _ ↦ hC₀ q)
    (fun q _ ↦ by
      simpa only [show q * (q ^ p / Real.sinh (Real.pi * q / 2)) =
        q ^ (p + 1) / Real.sinh (Real.pi * q / 2) by ring] using hC₁ q) x
  simp_rw [div_mul_eq_mul_div] at h
  exact ⟨h.1, h.2.congr_deriv (by congr 1; exact integral_congr_ae (.of_forall fun q ↦ by ring))⟩
private lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (sech x ^ 2) x :=
  Real.hasDerivAt_tanh_sech_sq x
private lemma integral_Ioi_q2_sin_div_sinh (x : ℝ) :
    (∫ q in Ioi (0 : ℝ), q ^ 2 * Real.sin (q * x) / Real.sinh (Real.pi * q / 2)) =
      2 * Real.tanh x * sech x ^ 2 := by
  have hd := (hasDerivAt_Ioi_pow_trig true 1 le_rfl x).2
  simp only [trigMode, ↓reduceIte, Bool.not_true, Bool.false_eq_true, neg_one_mul] at hd
  rw [show (fun y ↦ ∫ q in Ioi (0 : ℝ), q ^ 1 * Real.cos (q * y) / Real.sinh (Real.pi * q / 2)) =
      fun y ↦ sech y ^ 2 from funext fun y ↦ by
        simpa [pow_one, Real.sech_def] using Real.integral_Ioi_mul_cos_div_sinh_pi_half y] at hd
  have heq := hd.unique ((Real.hasDerivAt_sech x).fun_pow 2)
  rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one] at heq; linear_combination -heq
private lemma integral_Ioi_q3_cos_div_sinh (x : ℝ) :
    (∫ q in Ioi (0 : ℝ), q ^ 3 * Real.cos (q * x) / Real.sinh (Real.pi * q / 2)) =
      6 * sech x ^ 4 - 4 * sech x ^ 2 := by
  have h1 : Real.tanh x ^ 2 = 1 - sech x ^ 2 := Real.one_sub_tanh_sq_eq_sech_sq x |>.symm ▸ by ring
  have hd := (hasDerivAt_Ioi_pow_trig false 2 (by decide) x).2
  simp only [trigMode, Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul] at hd
  rw [funext integral_Ioi_q2_sin_div_sinh] at hd
  exact hd.unique ((((hasDerivAt_tanh' x).const_mul 2).mul
    ((Real.hasDerivAt_sech x).fun_pow 2)).congr_deriv (by linear_combination -4 * sech x ^ 2 * h1))
private lemma integral_Ioi_q4_sin_div_sinh (x : ℝ) :
    (∫ q in Ioi (0 : ℝ), q ^ 4 * Real.sin (q * x) / Real.sinh (Real.pi * q / 2)) =
      24 * Real.tanh x * sech x ^ 4 - 8 * Real.tanh x * sech x ^ 2 := by
  have hd := (hasDerivAt_Ioi_pow_trig true 3 (by decide) x).2
  simp only [trigMode, ↓reduceIte, Bool.not_true, Bool.false_eq_true, neg_one_mul] at hd
  rw [funext integral_Ioi_q3_cos_div_sinh] at hd
  have heq := hd.unique ((((Real.hasDerivAt_sech x).fun_pow 4).const_mul 6).sub
    (((Real.hasDerivAt_sech x).fun_pow 2).const_mul 4))
  rw [show (4 : ℕ) - 1 = 3 by rfl, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at heq
  linear_combination -heq
private lemma integral_Ioi_q5_cos_div_sinh (x : ℝ) :
    (∫ q in Ioi (0 : ℝ), q ^ 5 * Real.cos (q * x) / Real.sinh (Real.pi * q / 2)) =
      120 * sech x ^ 6 - 120 * sech x ^ 4 + 16 * sech x ^ 2 := by
  have h1 : Real.tanh x ^ 2 = 1 - sech x ^ 2 := by linarith [Real.tanh_sq_add_sech_sq x]
  have hd := (hasDerivAt_Ioi_pow_trig false 4 (by decide) x).2
  simp only [trigMode, Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul] at hd
  rw [funext integral_Ioi_q4_sin_div_sinh] at hd
  exact hd.unique (((((hasDerivAt_tanh' x).const_mul 24).mul
    ((Real.hasDerivAt_sech x).fun_pow 4)).sub
    (((hasDerivAt_tanh' x).const_mul 8).mul ((Real.hasDerivAt_sech x).fun_pow 2))).congr_deriv
      (by linear_combination (-96 * sech x ^ 4 + 16 * sech x ^ 2) * h1))
private lemma sech_cosh_sq_identities (x : ℝ) :
    Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 ∧
    Real.cosh (4 * x) = 8 * Real.cosh x ^ 4 - 8 * Real.cosh x ^ 2 + 1 ∧
    sech x ^ 2 * Real.cosh x ^ 2 = 1 ∧ sech x ^ 6 * Real.cosh x ^ 2 = sech x ^ 4 ∧
    sech x ^ 6 * Real.cosh x ^ 4 = sech x ^ 2 := by
  have hc2 : Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
    linarith [Real.cosh_two_mul x, Real.cosh_sq_sub_sinh_sq x]
  have hc4 : Real.cosh (4 * x) = 8 * Real.cosh x ^ 4 - 8 * Real.cosh x ^ 2 + 1 := by
    rw [show 4 * x = 2 * (2 * x) by ring, Real.cosh_two_mul]
    have h2 := Real.cosh_sq_sub_sinh_sq (2 * x); rw [hc2] at h2 ⊢; linarith
  have hsc : sech x * Real.cosh x = 1 := by
    rw [Real.sech_def]; exact inv_mul_cancel₀ (Real.cosh_pos x).ne'
  have hsc2 : sech x ^ 2 * Real.cosh x ^ 2 = 1 := by
    linear_combination (sech x * Real.cosh x + 1) * hsc
  have hsc4 : sech x ^ 4 * Real.cosh x ^ 4 = 1 := by
    linear_combination (sech x ^ 2 * Real.cosh x ^ 2 + 1) * hsc2
  exact ⟨hc2, hc4, hsc2, by linear_combination sech x ^ 4 * hsc2,
    by linear_combination sech x ^ 2 * hsc4⟩

/-- Evaluation of the source Fourier sine integral in `(A.9)` and `(A.13)`. -/
theorem integral_Ioi_q2_sub_two_sin_div_sinh_pi_half (x : ℝ) :
    (∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (q ^ 2 - 2) * Real.sin (q * x) /
        Real.sinh (Real.pi * q / 2)) =
      6 * (3 - Real.cosh (2 * x)) * Real.tanh x * sech x ^ 4 := by
  have i2 := (hasDerivAt_Ioi_pow_trig false 2 (by decide) x).1
  have i4 := (hasDerivAt_Ioi_pow_trig false 4 (by decide) x).1
  simp only [trigMode, Bool.false_eq_true, ↓reduceIte] at i2 i4
  rw [show (fun q : ℝ ↦ q ^ 2 * (q ^ 2 - 2) * Real.sin (q * x) / Real.sinh (Real.pi * q / 2)) =
      fun q ↦ q ^ 4 * Real.sin (q * x) / Real.sinh (Real.pi * q / 2) -
        2 * (q ^ 2 * Real.sin (q * x) / Real.sinh (Real.pi * q / 2)) from funext fun _ ↦ by ring,
    integral_sub i4 (i2.const_mul 2), integral_const_mul,
    integral_Ioi_q4_sin_div_sinh, integral_Ioi_q2_sin_div_sinh]
  obtain ⟨hc2, _, hsc2, _, _⟩ := sech_cosh_sq_identities x
  rw [hc2]; linear_combination 12 * Real.tanh x * sech x ^ 2 * hsc2

/-- Evaluation of the source Fourier cosine integral in `(A.11)`. -/
theorem integral_Ioi_q3_sub_two_cos_div_sinh_pi_half (x : ℝ) :
    (∫ q in Set.Ioi (0 : ℝ), q ^ 3 * (q ^ 2 - 2) * Real.cos (q * x) /
        Real.sinh (Real.pi * q / 2)) =
      3 * (21 - 18 * Real.cosh (2 * x) + Real.cosh (4 * x)) * sech x ^ 6 := by
  have i3 := (hasDerivAt_Ioi_pow_trig true 3 (by decide) x).1
  have i5 := (hasDerivAt_Ioi_pow_trig true 5 (by decide) x).1
  simp only [trigMode, ↓reduceIte] at i3 i5
  rw [show (fun q : ℝ ↦ q ^ 3 * (q ^ 2 - 2) * Real.cos (q * x) / Real.sinh (Real.pi * q / 2)) =
      fun q ↦ q ^ 5 * Real.cos (q * x) / Real.sinh (Real.pi * q / 2) -
        2 * (q ^ 3 * Real.cos (q * x) / Real.sinh (Real.pi * q / 2)) from funext fun _ ↦ by ring,
    integral_sub i5 (i3.const_mul 2), integral_const_mul,
    integral_Ioi_q5_cos_div_sinh, integral_Ioi_q3_cos_div_sinh]
  obtain ⟨hc2, hc4, _, h62, h64⟩ := sech_cosh_sq_identities x
  rw [hc2, hc4]; linear_combination 132 * h62 - 24 * h64

private lemma contDiff_of_hasDerivAt_succ {n : ℕ} {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hc : ContDiff ℝ n f') : ContDiff ℝ (n + 1 : ℕ) f := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ (hd x).differentiableAt, fun h ↦ absurd h (by simp),
    by rwa [show deriv f = f' from funext fun x ↦ (hd x).deriv]⟩
private lemma contDiff_fourierRat (n : ℕ) :
    ∀ (isCos : Bool) (p k : ℕ), 1 ≤ p → ContDiff ℝ n (fourierRat isCos p k) := by
  induction n with
  | zero => intro isCos p k hp; exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_fourierRat isCos p k hp x).2.continuousAt)
  | succ n ih =>
    intro isCos p k hp; have hc := ih (!isCos) (p + 1) k (by omega)
    exact contDiff_of_hasDerivAt_succ (fun x ↦ hasDerivAt_fourierRat_simp hp x)
      (by cases isCos <;> [exact hc; exact hc.neg])
private lemma bound_fourierRat (isCos : Bool) (p k : ℕ) (hp : 1 ≤ p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |fourierRat isCos p k x| ≤ M := by
  obtain ⟨C, hC, hbd⟩ := bound_rat_div_sinh p hp k
  refine ⟨C * ∫ q in Ioi (0 : ℝ), Real.exp (-(1 / 2 * |q|)),
    mul_nonneg hC.le (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le),
    fun x ↦ ?_⟩
  rw [fourierRat, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_; rw [← integral_const_mul]
  refine setIntegral_mono_on (hasDerivAt_fourierRat isCos p k hp x).1.norm
    (integrable_exp_neg_half_abs.integrableOn.const_mul C) measurableSet_Ioi fun q hq ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_trigMode_le_one isCos _)).trans (hbd q hq)
private lemma iteratedDeriv_two_fourierRat {isCos : Bool} {p k : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    iteratedDeriv 2 (fourierRat isCos p k) x = -fourierRat isCos (p + 2) k x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  cases isCos
  · rw [show deriv (fourierRat false p k) = fourierRat true (p + 1) k from
        funext fun y ↦ (hasDerivAt_fourierRat_simp hp y).deriv,
      (hasDerivAt_fourierRat_simp (isCos := true) (by omega) x).deriv]; simp
  · rw [show deriv (fourierRat true p k) = fun y ↦ -fourierRat false (p + 1) k y from
        funext fun y ↦ (hasDerivAt_fourierRat_simp hp y).deriv,
      ((hasDerivAt_fourierRat_simp (isCos := false) (by omega) x).fun_neg).deriv]; simp
private lemma iteratedDeriv_four_fourierRat {isCos : Bool} {p k : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    iteratedDeriv 4 (fourierRat isCos p k) x = fourierRat isCos (p + 4) k x := by
  have h2 : iteratedDeriv 2 (fourierRat isCos p k) = fun y ↦ -fourierRat isCos (p + 2) k y :=
    funext (iteratedDeriv_two_fourierRat hp)
  have h4 : iteratedDeriv 4 (fourierRat isCos p k) x =
      iteratedDeriv 2 (iteratedDeriv 2 (fourierRat isCos p k)) x := by
    simp only [iteratedDeriv_eq_iterate]; rfl
  rw [h4, h2, iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun y ↦ -fourierRat isCos
      (p + 2) k y) = fun y ↦ -deriv (fourierRat isCos (p + 2) k) y from funext fun _ ↦
      deriv.fun_neg, deriv.fun_neg, show deriv (deriv (fourierRat isCos (p + 2) k)) x =
      iteratedDeriv 2 (fourierRat isCos (p + 2) k) x by
        rw [iteratedDeriv_succ, iteratedDeriv_one], iteratedDeriv_two_fourierRat (by omega),
    neg_neg]
private lemma r1AlphaInt_eq_fourierRat : r1AlphaInt = fourierRat false 2 0 := by
  ext x; rw [r1AlphaInt_apply, fourierRat]; congr 1; ext q; simp [trigMode]; ring
private lemma r1BetaInt_eq_fourierRat : r1BetaInt = fourierRat true 3 1 := by
  ext x; rw [r1BetaInt_apply, fourierRat]; congr 1; ext q; simp [trigMode]; ring
private lemma r1GammaInt_eq_fourierRat : r1GammaInt = fourierRat false 2 1 := by
  ext x; rw [r1GammaInt_apply, fourierRat]; congr 1; ext q; simp [trigMode]; ring

theorem r1AlphaInt_zero : r1AlphaInt 0 = 0 := by simp [r1AlphaInt_apply]
theorem r1AlphaInt_neg (x : ℝ) : r1AlphaInt (-x) = -r1AlphaInt x := by
  rw [r1AlphaInt_apply, r1AlphaInt_apply, ← integral_neg]
  exact integral_congr_ae (.of_forall fun q ↦ by simp [mul_neg, Real.sin_neg]; ring)
theorem r1BetaInt_neg (x : ℝ) : r1BetaInt (-x) = r1BetaInt x := by
  rw [r1BetaInt_apply, r1BetaInt_apply]
  exact integral_congr_ae (.of_forall fun q ↦ by simp [mul_neg, Real.cos_neg])
theorem r1GammaInt_zero : r1GammaInt 0 = 0 := by simp [r1GammaInt_apply]
theorem r1GammaInt_neg (x : ℝ) : r1GammaInt (-x) = -r1GammaInt x := by
  rw [r1GammaInt_apply, r1GammaInt_apply, ← integral_neg]
  exact integral_congr_ae (.of_forall fun q ↦ by simp [mul_neg, Real.sin_neg]; ring)

theorem contDiff_r1AlphaInt {n : ℕ} : ContDiff ℝ n r1AlphaInt :=
  r1AlphaInt_eq_fourierRat ▸ contDiff_fourierRat n false 2 0 (by decide)
theorem contDiff_r1BetaInt {n : ℕ} : ContDiff ℝ n r1BetaInt :=
  r1BetaInt_eq_fourierRat ▸ contDiff_fourierRat n true 3 1 (by decide)
theorem contDiff_r1GammaInt {n : ℕ} : ContDiff ℝ n r1GammaInt :=
  r1GammaInt_eq_fourierRat ▸ contDiff_fourierRat n false 2 1 (by decide)

private lemma bound_fourierRat_d2 (isCos : Bool) (p : ℕ) (hp : 1 ≤ p) :
    ∃ M : ℝ, ∀ x : ℝ, |fourierRat isCos p 1 x| ≤ M ∧
      |iteratedDeriv 2 (fourierRat isCos p 1) x| ≤ M := by
  obtain ⟨M₀, _, h₀⟩ := bound_fourierRat isCos p 1 hp
  obtain ⟨M₂, _, h₂⟩ := bound_fourierRat isCos (p + 2) 1 (by omega)
  refine ⟨max M₀ M₂, fun x ↦ ⟨(h₀ x).trans (le_max_left _ _), ?_⟩⟩
  rw [iteratedDeriv_two_fourierRat hp, abs_neg]; exact (h₂ x).trans (le_max_right _ _)
theorem r1AlphaInt_bounded : ∃ M : ℝ, ∀ x : ℝ, |r1AlphaInt x| ≤ M := by
  obtain ⟨M, _, hM⟩ := bound_fourierRat false 2 0 (by decide)
  exact ⟨M, fun x ↦ r1AlphaInt_eq_fourierRat ▸ hM x⟩
theorem r1BetaInt_bounded :
    ∃ M : ℝ, ∀ x : ℝ, |r1BetaInt x| ≤ M ∧ |iteratedDeriv 2 r1BetaInt x| ≤ M :=
  r1BetaInt_eq_fourierRat ▸ bound_fourierRat_d2 true 3 (by decide)
theorem r1GammaInt_bounded :
    ∃ M : ℝ, ∀ x : ℝ, |r1GammaInt x| ≤ M ∧ |iteratedDeriv 2 r1GammaInt x| ≤ M :=
  r1GammaInt_eq_fourierRat ▸ bound_fourierRat_d2 false 2 (by decide)

/-- Differential equation `(A.9)` satisfied by the integral representation `r1AlphaInt`. -/
theorem r1AlphaInt_ode (x : ℝ) :
    deriv (deriv r1AlphaInt) x - 4 * r1AlphaInt x =
      -6 * (3 - Real.cosh (2 * x)) * Real.tanh x * sech x ^ 4 := by
  have h2 : deriv (deriv (fourierRat false 2 0)) x =
      iteratedDeriv 2 (fourierRat false 2 0) x := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [r1AlphaInt_eq_fourierRat, h2, iteratedDeriv_two_fourierRat (by decide)]
  have hs : fourierRat false 4 0 x + 4 * fourierRat false 2 0 x =
      6 * (3 - Real.cosh (2 * x)) * Real.tanh x * sech x ^ 4 := by
    dsimp only [fourierRat]
    rw [← integral_const_mul (4 : ℝ),
      ← integral_add (hasDerivAt_fourierRat false 4 0 (by decide) x).1
        ((hasDerivAt_fourierRat false 2 0 (by decide) x).1.const_mul 4),
      ← integral_Ioi_q2_sub_two_sin_div_sinh_pi_half x]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    have hden : q ^ 2 + 4 ≠ 0 := by positivity
    simp only [pow_zero, mul_one, trigMode, Bool.false_eq_true, ↓reduceIte]; field_simp [hden]
  linarith

private lemma fourierRat_quartic_ode (isCos : Bool) (p : ℕ) (hp : 1 ≤ p) (x : ℝ) :
    iteratedDeriv 4 (fourierRat isCos p 1) x - 5 * iteratedDeriv 2 (fourierRat isCos p 1) x +
        4 * fourierRat isCos p 1 x =
      ∫ q in Ioi (0 : ℝ), q ^ p * (q ^ 2 - 2) * trigMode isCos (q * x) /
        Real.sinh (Real.pi * q / 2) := by
  rw [iteratedDeriv_four_fourierRat hp, iteratedDeriv_two_fourierRat hp]
  have h1 := (hasDerivAt_fourierRat isCos (p + 4) 1 (by omega) x).1
  have h2 := (hasDerivAt_fourierRat isCos (p + 2) 1 (by omega) x).1.const_mul (5 : ℝ)
  have h3 := (hasDerivAt_fourierRat isCos p 1 hp x).1.const_mul (4 : ℝ)
  dsimp only [fourierRat]
  rw [mul_neg, sub_neg_eq_add, ← integral_const_mul 5, ← integral_const_mul 4,
    ← integral_add h1 h2, ← integral_add _ h3]
  swap; · exact h1.add h2
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  have hden : (q ^ 2 + 4) * (q ^ 2 + 1) ≠ 0 := by positivity
  simp only [pow_one]; field_simp [hden]; ring

/-- Differential equation `(A.11)` satisfied by the integral representation `r1BetaInt`. -/
theorem r1BetaInt_ode (x : ℝ) :
    iteratedDeriv 4 r1BetaInt x - 5 * iteratedDeriv 2 r1BetaInt x + 4 * r1BetaInt x =
      3 * (21 - 18 * Real.cosh (2 * x) + Real.cosh (4 * x)) * sech x ^ 6 := by
  rw [r1BetaInt_eq_fourierRat, fourierRat_quartic_ode true 3 (by decide) x]
  simpa [trigMode] using integral_Ioi_q3_sub_two_cos_div_sinh_pi_half x

/-- Differential equation `(A.13)` satisfied by the integral representation `r1GammaInt`. -/
theorem r1GammaInt_ode (x : ℝ) :
    iteratedDeriv 4 r1GammaInt x - 5 * iteratedDeriv 2 r1GammaInt x + 4 * r1GammaInt x =
      6 * (3 - Real.cosh (2 * x)) * Real.tanh x * sech x ^ 4 := by
  rw [r1GammaInt_eq_fourierRat, fourierRat_quartic_ode false 2 (by decide) x]
  simpa [trigMode] using integral_Ioi_q2_sub_two_sin_div_sinh_pi_half x

/-! ## Section 5: Closed Forms `(A.10)`, `(A.12)`, `(A.14)` and Bounded ODE Uniqueness -/

/-- Closed-form expression for `α(x)` in `(A.10)`. -/
noncomputable def r1Alpha (x : ℝ) : ℝ :=
  6 * Real.exp (2 * x) * Real.log (1 + Real.exp (-2 * x)) -
    6 * Real.exp (-2 * x) * Real.log (1 + Real.exp (2 * x)) - 2 * Real.tanh x * (3 - sech x ^ 2)
theorem r1Alpha_def : r1Alpha = fun x ↦ 6 * Real.exp (2 * x) * Real.log (1 + Real.exp (-2 * x)) -
    6 * Real.exp (-2 * x) * Real.log (1 + Real.exp (2 * x)) -
    2 * Real.tanh x * (3 - sech x ^ 2) := by rfl
@[simp] theorem r1Alpha_apply (x : ℝ) : r1Alpha x =
    6 * Real.exp (2 * x) * Real.log (1 + Real.exp (-2 * x)) -
      6 * Real.exp (-2 * x) * Real.log (1 + Real.exp (2 * x)) -
      2 * Real.tanh x * (3 - sech x ^ 2) := by rfl

/-- Closed-form expression for `β(x)` in `(A.12)`. -/
noncomputable def r1Beta (x : ℝ) : ℝ :=
  -4 * Real.exp (2 * x) * Real.log (1 + Real.exp (-2 * x)) -
    4 * Real.exp (-2 * x) * Real.log (1 + Real.exp (2 * x)) +
    5 - 4 / (1 + Real.exp (2 * x)) ^ 2 + Real.pi * Real.exp x / 2 - 2 * Real.tanh x -
    2 * Real.sinh x * Real.arctan (Real.exp x)
theorem r1Beta_def : r1Beta = fun x ↦ -4 * Real.exp (2 * x) * Real.log (1 + Real.exp (-2 * x)) -
    4 * Real.exp (-2 * x) * Real.log (1 + Real.exp (2 * x)) +
    5 - 4 / (1 + Real.exp (2 * x)) ^ 2 + Real.pi * Real.exp x / 2 - 2 * Real.tanh x -
    2 * Real.sinh x * Real.arctan (Real.exp x) := by rfl
@[simp] theorem r1Beta_apply (x : ℝ) : r1Beta x =
    -4 * Real.exp (2 * x) * Real.log (1 + Real.exp (-2 * x)) -
      4 * Real.exp (-2 * x) * Real.log (1 + Real.exp (2 * x)) +
      5 - 4 / (1 + Real.exp (2 * x)) ^ 2 + Real.pi * Real.exp x / 2 - 2 * Real.tanh x -
      2 * Real.sinh x * Real.arctan (Real.exp x) := by rfl

/-- Closed-form expression for `γ(x)` in `(A.14)`. -/
noncomputable def r1Gamma (x : ℝ) : ℝ :=
  2 * Real.exp (-2 * x) * Real.log (1 + Real.exp (2 * x)) -
    2 * Real.exp (2 * x) * Real.log (1 + Real.exp (-2 * x)) -
    Real.exp (-2 * x) * (1 + Real.tanh x) + 1 + Real.pi * Real.exp x / 2 -
    2 * Real.cosh x * Real.arctan (Real.exp x)
theorem r1Gamma_def : r1Gamma = fun x ↦ 2 * Real.exp (-2 * x) * Real.log (1 + Real.exp (2 * x)) -
    2 * Real.exp (2 * x) * Real.log (1 + Real.exp (-2 * x)) -
    Real.exp (-2 * x) * (1 + Real.tanh x) + 1 + Real.pi * Real.exp x / 2 -
    2 * Real.cosh x * Real.arctan (Real.exp x) := by rfl
@[simp] theorem r1Gamma_apply (x : ℝ) : r1Gamma x =
    2 * Real.exp (-2 * x) * Real.log (1 + Real.exp (2 * x)) -
      2 * Real.exp (2 * x) * Real.log (1 + Real.exp (-2 * x)) -
      Real.exp (-2 * x) * (1 + Real.tanh x) + 1 + Real.pi * Real.exp x / 2 -
      2 * Real.cosh x * Real.arctan (Real.exp x) := by rfl

private noncomputable def logExpPos (x : ℝ) : ℝ :=
  Real.exp (2 * x) * Real.log (1 + Real.exp (-2 * x))
private noncomputable def arcExpPos (x : ℝ) : ℝ :=
  Real.exp x * Real.arctan (Real.exp (-x))
private noncomputable def logPart (a b y : ℝ) : ℝ := a * logExpPos y + b * logExpPos (-y)
private noncomputable def arcPart (a b y : ℝ) : ℝ := a * arcExpPos y + b * arcExpPos (-y)
private noncomputable def hypPart (c d e f g y : ℝ) : ℝ :=
  c + d * Real.tanh y + e * sech y ^ 2 + f * sech y ^ 4 + g * (Real.tanh y * sech y ^ 2)

private lemma logExpPos_bounds (x : ℝ) : 0 ≤ logExpPos x ∧ logExpPos x ≤ 1 := by
  have h1 : 0 ≤ Real.log (1 + Real.exp (-2 * x)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-2 * x)])
  have h2 : Real.log (1 + Real.exp (-2 * x)) ≤ Real.exp (-2 * x) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-2 * x))]
  exact ⟨mul_nonneg (Real.exp_pos _).le h1,
    (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; simp)⟩

private lemma arcExpPos_bounds (x : ℝ) : 0 ≤ arcExpPos x ∧ arcExpPos x ≤ 1 :=
  ⟨mul_nonneg (Real.exp_pos _).le (Real.arctan_nonneg.mpr (Real.exp_pos _).le),
    (mul_le_mul_of_nonneg_left (Real.arctan_le_self (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)⟩

private lemma hyperbolic_exp_identities (x : ℝ) :
    1 + Real.tanh x = 2 / (1 + Real.exp (-2 * x)) ∧
    Real.exp (-2 * x) * (1 + Real.tanh x) = 1 - Real.tanh x ∧
    5 - 4 / (1 + Real.exp (2 * x)) ^ 2 - 2 * Real.tanh x = 3 + sech x ^ 2 := by
  have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h1 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2 : Real.exp (-2 * x) = (Real.exp x ^ 2)⁻¹ := by rw [neg_mul, Real.exp_neg, h1]
  have hp1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have ht : Real.tanh x = (Real.exp x - (Real.exp x)⁻¹) / (Real.exp x + (Real.exp x)⁻¹) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    field_simp [hexp, hp1]
  have hs : sech x = 2 / (Real.exp x + (Real.exp x)⁻¹) := by
    rw [Real.sech_def, Real.cosh_eq, Real.exp_neg]; field_simp [hexp, hp1]
  have hid1 : 1 + Real.tanh x = 2 / (1 + Real.exp (-2 * x)) := by
    rw [ht, h2]; field_simp [hexp, hp1, (by positivity : 1 + (Real.exp x ^ 2)⁻¹ ≠ 0)]; ring
  exact ⟨hid1, by rw [ht, h2]; field_simp [hexp, hp1]; ring,
    by rw [ht, hs, h1]; field_simp [hexp, hp1, (by positivity : 1 + Real.exp x ^ 2 ≠ 0)]; ring⟩
private lemma arcExp_sinh_cosh (x : ℝ) :
    Real.pi * Real.exp x / 2 - 2 * Real.sinh x * Real.arctan (Real.exp x) =
      arcExpPos x + arcExpPos (-x) ∧
    Real.pi * Real.exp x / 2 - 2 * Real.cosh x * Real.arctan (Real.exp x) =
      arcExpPos x - arcExpPos (-x) := by
  have hinv := Real.arctan_inv_of_pos (Real.exp_pos x); rw [← Real.exp_neg] at hinv
  rw [arcExpPos, arcExpPos, neg_neg, hinv, Real.sinh_eq, Real.cosh_eq]; exact ⟨by ring, by ring⟩
private lemma r1Alpha_eq_parts :
    r1Alpha = fun y ↦ logPart 6 (-6) y + hypPart 0 (-6) 0 0 2 y := funext fun y ↦ by
  simp only [r1Alpha_apply, logPart, logExpPos, hypPart, mul_neg, neg_mul, neg_neg]; ring
private lemma r1Beta_eq_parts :
    r1Beta = fun y ↦ logPart (-4) (-4) y + arcPart 1 1 y + hypPart 3 0 1 0 0 y :=
  funext fun y ↦ by
    have h := (arcExp_sinh_cosh y).1; have h2 := (hyperbolic_exp_identities y).2.2
    simp only [r1Beta_apply, logPart, arcPart, hypPart, logExpPos, mul_neg, neg_mul, neg_neg] at *
    linarith
private lemma r1Gamma_eq_parts :
    r1Gamma = fun y ↦ logPart (-2) 2 y + arcPart 1 (-1) y + hypPart 0 1 0 0 0 y :=
  funext fun y ↦ by
    have h := (arcExp_sinh_cosh y).2; have h2 := (hyperbolic_exp_identities y).2.1
    simp only [r1Gamma_apply, logPart, arcPart, hypPart,
      logExpPos, mul_neg, neg_mul, neg_neg] at *
    linarith

theorem r1Alpha_zero : r1Alpha 0 = 0 := by simp [r1Alpha_apply]
theorem r1Alpha_neg (x : ℝ) : r1Alpha (-x) = -r1Alpha x := by
  simp only [r1Alpha_eq_parts, logPart, hypPart, neg_neg, Real.tanh_neg, Real.sech_neg]; ring
theorem r1Beta_neg (x : ℝ) : r1Beta (-x) = r1Beta x := by
  simp only [r1Beta_eq_parts, logPart, arcPart, hypPart, neg_neg, Real.sech_neg]; ring
theorem r1Gamma_zero : r1Gamma 0 = 0 := by
  simp only [r1Gamma_eq_parts, logPart, arcPart, hypPart, neg_zero, Real.tanh_zero]; ring
theorem r1Gamma_neg (x : ℝ) : r1Gamma (-x) = -r1Gamma x := by
  simp only [r1Gamma_eq_parts, logPart, arcPart, hypPart, neg_neg, Real.tanh_neg]; ring

private lemma hasDerivAt_logExpPos (x : ℝ) :
    HasDerivAt logExpPos (2 * logExpPos x - (1 + Real.tanh x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y)) (2 * Real.exp (2 * x)) x :=
    ((Real.hasDerivAt_exp (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-2 * y)) (-2 * Real.exp (-2 * x)) x :=
    ((hasDerivAt_const x 1).add ((Real.hasDerivAt_exp (-2 * x)).comp x
      ((hasDerivAt_id x).const_mul (-2)))).congr_deriv (by ring)
  have hexp : Real.exp (2 * x) * Real.exp (-(2 * x)) = 1 := by rw [← Real.exp_add]; simp
  refine (h1.mul ((Real.hasDerivAt_log (by positivity)).comp x h2)).congr_deriv ?_
  rw [(hyperbolic_exp_identities x).1, logExpPos]
  have hpos : 1 + Real.exp (-(2 * x)) ≠ 0 := by positivity
  simp only [Function.comp_apply, neg_mul]; field_simp [hpos]; linear_combination -hexp
private lemma hasDerivAt_arcExpPos (x : ℝ) :
    HasDerivAt arcExpPos (arcExpPos x - (1 + Real.tanh x) / 2) x := by
  have he2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).congr_deriv (by ring)
  have hexp1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hexp2 : Real.exp (-x) ^ 2 = Real.exp (-(2 * x)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  refine ((Real.hasDerivAt_exp x).mul
    ((Real.hasDerivAt_arctan (Real.exp (-x))).comp x he2)).congr_deriv ?_
  rw [(hyperbolic_exp_identities x).1, arcExpPos, hexp2]
  have hpos : 1 + Real.exp (-(2 * x)) ≠ 0 := by positivity
  simp only [Function.comp_apply, neg_mul]; field_simp [hpos]; linear_combination -hexp1
private lemma contDiff_of_lin_hasDerivAt {f g : ℝ → ℝ} (a : ℝ) (hg : ContDiff ℝ ⊤ g)
    (hd : ∀ x : ℝ, HasDerivAt f (a * f x + g x) x) : ∀ n : ℕ, ContDiff ℝ n f
  | 0 => contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt)
  | n + 1 => contDiff_of_hasDerivAt_succ hd
      ((contDiff_const.mul (contDiff_of_lin_hasDerivAt a hg hd n)).add (hg.of_le (by simp)))

private lemma contDiff_logExpPos (n : ℕ) : ContDiff ℝ n logExpPos :=
  contDiff_of_lin_hasDerivAt 2 ((contDiff_const (c := (1 : ℝ))).add Real.contDiff_tanh).neg
    (fun x ↦ (hasDerivAt_logExpPos x).congr_deriv (by simp; ring)) n
private lemma contDiff_arcExpPos (n : ℕ) : ContDiff ℝ n arcExpPos :=
  contDiff_of_lin_hasDerivAt 1
    (((contDiff_const (c := (1 : ℝ))).add Real.contDiff_tanh).div_const 2).neg
    (fun x ↦ (hasDerivAt_arcExpPos x).congr_deriv (by simp; ring)) n
private lemma contDiff_logPart (a b : ℝ) (n : ℕ) : ContDiff ℝ n (logPart a b) :=
  (contDiff_const.mul (contDiff_logExpPos n)).add
    (contDiff_const.mul ((contDiff_logExpPos n).comp contDiff_neg))
private lemma contDiff_arcPart (a b : ℝ) (n : ℕ) : ContDiff ℝ n (arcPart a b) :=
  (contDiff_const.mul (contDiff_arcExpPos n)).add
    (contDiff_const.mul ((contDiff_arcExpPos n).comp contDiff_neg))
private lemma contDiff_hypPart (c d e f g : ℝ) (n : ℕ) : ContDiff ℝ n (hypPart c d e f g) :=
  ((((contDiff_const.add (contDiff_const.mul Real.contDiff_tanh)).add
    (contDiff_const.mul (Real.contDiff_sech.pow 2))).add
      (contDiff_const.mul (Real.contDiff_sech.pow 4))).add
    (contDiff_const.mul (Real.contDiff_tanh.mul (Real.contDiff_sech.pow 2))))

private lemma contDiff_r1Alpha (n : ℕ) : ContDiff ℝ n r1Alpha :=
  r1Alpha_eq_parts ▸ (contDiff_logPart 6 (-6) n).add (contDiff_hypPart 0 (-6) 0 0 2 n)
private lemma contDiff_r1Beta (n : ℕ) : ContDiff ℝ n r1Beta :=
  r1Beta_eq_parts ▸ ((contDiff_logPart (-4) (-4) n).add (contDiff_arcPart 1 1 n)).add
    (contDiff_hypPart 3 0 1 0 0 n)
private lemma contDiff_r1Gamma (n : ℕ) : ContDiff ℝ n r1Gamma :=
  r1Gamma_eq_parts ▸ ((contDiff_logPart (-2) 2 n).add (contDiff_arcPart 1 (-1) n)).add
    (contDiff_hypPart 0 1 0 0 0 n)

theorem hasDerivAt_r1Gamma (x : ℝ) : HasDerivAt r1Gamma (r1Beta x) x := by
  rw [r1Gamma_eq_parts, r1Beta_eq_parts]
  have hln : HasDerivAt (fun y : ℝ ↦ logExpPos (-y)) (-2 * logExpPos (-x) + (1 - Real.tanh x))
      x := ((hasDerivAt_logExpPos (-x)).comp x (hasDerivAt_id x).neg).congr_deriv
    (by simp only [Real.tanh_neg]; ring)
  have han : HasDerivAt (fun y : ℝ ↦ arcExpPos (-y)) (-arcExpPos (-x) + (1 - Real.tanh x) / 2)
      x := ((hasDerivAt_arcExpPos (-x)).comp x (hasDerivAt_id x).neg).congr_deriv
    (by simp only [Real.tanh_neg]; ring)
  have hL := (((hasDerivAt_logExpPos x).const_mul (-2)).add (hln.const_mul 2)).congr_deriv
    (show -2 * (2 * logExpPos x - (1 + Real.tanh x)) + 2 * (-2 * logExpPos (-x) +
      (1 - Real.tanh x)) = -4 * logExpPos x - 4 * logExpPos (-x) + 4 by ring)
  have hA := (((hasDerivAt_arcExpPos x).const_mul 1).add (han.const_mul (-1))).congr_deriv
    (show 1 * (arcExpPos x - (1 + Real.tanh x) / 2) + (-1) * (-arcExpPos (-x) +
      (1 - Real.tanh x) / 2) = arcExpPos x + arcExpPos (-x) - 1 by ring)
  have hH : HasDerivAt (hypPart 0 1 0 0 0) (sech x ^ 2) x :=
    (hasDerivAt_tanh' x).congr_of_eventuallyEq (.of_forall fun _ ↦ by simp [hypPart])
  refine ((hL.add hA).add hH).congr_deriv ?_; dsimp only [logPart, arcPart, hypPart]; ring

theorem deriv_r1Gamma (x : ℝ) : deriv r1Gamma x = r1Beta x := (hasDerivAt_r1Gamma x).deriv

private lemma deriv_even_is_odd {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (heven : ∀ x : ℝ, f (-x) = f x) (x : ℝ) : deriv f (-x) = -deriv f x := by
  have hd : HasDerivAt (fun y : ℝ ↦ f (-y)) (-deriv f (-x)) x :=
    ((hf (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg).congr_deriv (by ring)
  rw [show (fun y : ℝ ↦ f (-y)) = f from funext heven] at hd; linarith [hd.deriv]
private lemma deriv_odd_is_even {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hodd : ∀ x : ℝ, f (-x) = -f x) (x : ℝ) : deriv f (-x) = deriv f x := by
  have hd : HasDerivAt (fun y : ℝ ↦ f (-y)) (-deriv f (-x)) x :=
    ((hf (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg).congr_deriv (by ring)
  rw [show (fun y : ℝ ↦ f (-y)) = fun y ↦ -f y from funext hodd] at hd
  linarith [hd.unique (hf x).hasDerivAt.fun_neg]

theorem deriv_r1Beta_zero : deriv r1Beta 0 = 0 := by
  have h := deriv_even_is_odd ((contDiff_r1Beta 1).differentiable one_ne_zero) r1Beta_neg 0
  rw [neg_zero] at h; linarith

theorem iteratedDeriv_three_r1Beta_zero : iteratedDeriv 3 r1Beta 0 = 0 := by
  have hc3 : ContDiff ℝ 3 r1Beta := contDiff_r1Beta 3
  have hc2 : ContDiff ℝ 2 (deriv r1Beta) := hc3.deriv'
  have h3 := deriv_even_is_odd hc2.differentiable_deriv_two (deriv_odd_is_even
    (hc2.differentiable (by decide))
    (deriv_even_is_odd (hc3.differentiable (by decide)) r1Beta_neg)) 0
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; rw [neg_zero] at h3; linarith

theorem secondDeriv_r1Gamma_zero : deriv (deriv r1Gamma) 0 = 0 := by
  rw [funext deriv_r1Gamma, deriv_r1Beta_zero]

private noncomputable def opD2Sub (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv f) x - a * f x
private lemma opD2Sub_add {a : ℝ} {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : ℝ) : opD2Sub a (fun y ↦ f y + g y) x = opD2Sub a f x + opD2Sub a g x := by
  rw [opD2Sub, show deriv (fun y ↦ f y + g y) = fun y ↦ deriv f y + deriv g y from funext fun y ↦
      deriv_fun_add (hf.differentiable (by decide) y) (hg.differentiable (by decide) y),
    deriv_fun_add (hf.differentiable_deriv_two x) (hg.differentiable_deriv_two x)]
  simp only [opD2Sub]; ring
private lemma opD2Sub_const_mul {a c : ℝ} {f : ℝ → ℝ} (x : ℝ) :
    opD2Sub a (fun y ↦ c * f y) x = c * opD2Sub a f x := by
  rw [opD2Sub, show deriv (fun y ↦ c * f y) = fun y ↦ c * deriv f y from
      funext fun _ ↦ deriv_const_mul_field c, deriv_const_mul_field]
  simp only [opD2Sub]; ring
private lemma opD2Sub_sub {a : ℝ} {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : ℝ) : opD2Sub a (fun y ↦ f y - g y) x = opD2Sub a f x - opD2Sub a g x := by
  rw [opD2Sub, show deriv (fun y ↦ f y - g y) = fun y ↦ deriv f y - deriv g y from funext fun y ↦
      deriv_fun_sub (hf.differentiable (by decide) y) (hg.differentiable (by decide) y),
    deriv_fun_sub (hf.differentiable_deriv_two x) (hg.differentiable_deriv_two x)]
  simp only [opD2Sub]; ring
private lemma opD2Sub_comp_neg {a : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    opD2Sub a (fun y ↦ f (-y)) x = opD2Sub a f (-x) := by
  have hd1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hd : deriv (fun y ↦ f (-y)) = fun y ↦ -deriv f (-y) := funext fun y ↦
    (((hf.differentiable (by decide) (-y)).hasDerivAt.comp y
      (hasDerivAt_id y).neg).congr_deriv (by ring)).deriv
  have hd2 : deriv (fun y ↦ -deriv f (-y)) x = deriv (deriv f) (-x) :=
    (((hd1.differentiable (by decide) (-x)).hasDerivAt.comp x
      (hasDerivAt_id x).neg).fun_neg.congr_deriv (by ring)).deriv
  rw [opD2Sub, hd, hd2, opD2Sub]
private lemma opD2Sub_comp {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x : ℝ) :
    opD2Sub a (opD2Sub b f) x =
      iteratedDeriv 4 f x - (a + b) * iteratedDeriv 2 f x + a * b * f x := by
  have hd1 : ContDiff ℝ 3 (deriv f) := hf.deriv'
  have hd2 : ContDiff ℝ 2 (deriv (deriv f)) := hd1.deriv'
  have hd3 : ContDiff ℝ 1 (deriv (deriv (deriv f))) := hd2.deriv'
  have hop : opD2Sub b f = fun y ↦ deriv (deriv f) y - b * f y := rfl
  dsimp only [opD2Sub]
  rw [hop, show deriv (fun y ↦ deriv (deriv f) y - b * f y) =
      fun y ↦ deriv (deriv (deriv f)) y - b * deriv f y from funext fun y ↦ by
        rw [deriv_fun_sub (hd2.differentiable (by decide) y)
          ((hf.differentiable (by decide) y).const_mul b), deriv_const_mul_field],
    deriv_fun_sub (hd3.differentiable (by decide) x)
      ((hd1.differentiable (by decide) x).const_mul b), deriv_const_mul_field,
    iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]; ring
private noncomputable def opQ (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 4 f x - 5 * iteratedDeriv 2 f x + 4 * f x
private lemma opQ_eq_comp {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x : ℝ) :
    opQ f x = opD2Sub 4 (opD2Sub 1 f) x := by
  have := opD2Sub_comp (a := 4) (b := 1) hf x; dsimp only [opQ]; linarith
private lemma contDiff_opD2Sub_one {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 2 (opD2Sub 1 f) :=
  (hf.deriv'.deriv').sub (contDiff_const.mul (hf.of_le (by norm_num)))
private lemma opQ_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (x : ℝ) :
    opQ (fun y ↦ f y + g y) x = opQ f x + opQ g x := by
  rw [opQ_eq_comp (hf.add hg) x, show opD2Sub 1 (fun y ↦ f y + g y) = fun y ↦
      opD2Sub 1 f y + opD2Sub 1 g y from funext fun y ↦ opD2Sub_add (hf.of_le (by norm_num))
        (hg.of_le (by norm_num)) y, opD2Sub_add (contDiff_opD2Sub_one hf)
      (contDiff_opD2Sub_one hg) x, ← opQ_eq_comp hf x, ← opQ_eq_comp hg x]
private lemma opQ_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (x : ℝ) :
    opQ (fun y ↦ f y - g y) x = opQ f x - opQ g x := by
  rw [opQ_eq_comp (hf.sub hg) x, show opD2Sub 1 (fun y ↦ f y - g y) = fun y ↦
      opD2Sub 1 f y - opD2Sub 1 g y from funext fun y ↦ opD2Sub_sub (hf.of_le (by norm_num))
        (hg.of_le (by norm_num)) y, opD2Sub_sub (contDiff_opD2Sub_one hf)
      (contDiff_opD2Sub_one hg) x, ← opQ_eq_comp hf x, ← opQ_eq_comp hg x]

private lemma opD2Sub_four_logPart (a b x : ℝ) :
    opD2Sub 4 (logPart a b) x = hypPart (-2 * a - 2 * b) (-2 * a + 2 * b) (-a - b) 0 0 x := by
  have hpos : ∀ y : ℝ, opD2Sub 4 logExpPos y = -2 - 2 * Real.tanh y - sech y ^ 2 := fun y ↦ by
    rw [opD2Sub, funext fun z ↦ (hasDerivAt_logExpPos z).deriv,
      (((hasDerivAt_logExpPos y).const_mul 2).fun_sub
        ((hasDerivAt_const y 1).fun_add (hasDerivAt_tanh' y))).deriv]; ring
  have hcneg : ContDiff ℝ 2 (fun y ↦ logExpPos (-y)) := (contDiff_logExpPos 2).comp contDiff_neg
  rw [show logPart a b = fun y ↦ a * logExpPos y + b * logExpPos (-y) from rfl,
    opD2Sub_add (contDiff_const.mul (contDiff_logExpPos 2)) (contDiff_const.mul hcneg),
    opD2Sub_const_mul, opD2Sub_const_mul, hpos x, opD2Sub_comp_neg (contDiff_logExpPos 2) x,
    hpos (-x), Real.tanh_neg, Real.sech_neg]; dsimp only [hypPart]; ring
private lemma opD2Sub_one_arcPart (a b x : ℝ) :
    opD2Sub 1 (arcPart a b) x = hypPart ((-a - b) / 2) ((-a + b) / 2) ((-a - b) / 2) 0 0 x := by
  have hpos : ∀ y : ℝ, opD2Sub 1 arcExpPos y = -(1 + Real.tanh y) / 2 - sech y ^ 2 / 2 :=
    fun y ↦ by rw [opD2Sub, funext fun z ↦ (hasDerivAt_arcExpPos z).deriv,
      ((hasDerivAt_arcExpPos y).fun_sub (((hasDerivAt_const y 1).fun_add
        (hasDerivAt_tanh' y)).div_const 2)).deriv]; ring
  have hcneg : ContDiff ℝ 2 (fun y ↦ arcExpPos (-y)) := (contDiff_arcExpPos 2).comp contDiff_neg
  rw [show arcPart a b = fun y ↦ a * arcExpPos y + b * arcExpPos (-y) from rfl,
    opD2Sub_add (contDiff_const.mul (contDiff_arcExpPos 2)) (contDiff_const.mul hcneg),
    opD2Sub_const_mul, opD2Sub_const_mul, hpos x, opD2Sub_comp_neg (contDiff_arcExpPos 2) x,
    hpos (-x), Real.tanh_neg, Real.sech_neg]; dsimp only [hypPart]; ring
private lemma deriv2_tanh_sech_blocks (x : ℝ) :
    deriv (deriv Real.tanh) x = -2 * Real.tanh x * sech x ^ 2 ∧
    deriv (deriv (fun y ↦ sech y ^ 2)) x = 4 * sech x ^ 2 - 6 * sech x ^ 4 ∧
    deriv (deriv (fun y ↦ sech y ^ 4)) x = 16 * sech x ^ 4 - 20 * sech x ^ 6 ∧
    deriv (deriv (fun y ↦ Real.tanh y * sech y ^ 2)) x =
      -12 * Real.tanh x * sech x ^ 4 + 4 * Real.tanh x * sech x ^ 2 := by
  have hs2 : ∀ y : ℝ, HasDerivAt (fun z ↦ sech z ^ 2) (-2 * Real.tanh y * sech y ^ 2) y :=
    fun y ↦ ((Real.hasDerivAt_sech y).fun_pow 2).congr_deriv (by ring)
  have hs4 : ∀ y : ℝ, HasDerivAt (fun z ↦ sech z ^ 4) (-4 * Real.tanh y * sech y ^ 4) y :=
    fun y ↦ ((Real.hasDerivAt_sech y).fun_pow 4).congr_deriv (by ring)
  have ht1 : Real.tanh x ^ 2 = 1 - sech x ^ 2 := by linarith [Real.tanh_sq_add_sech_sq x]
  have hts : ∀ y : ℝ, HasDerivAt (fun z ↦ Real.tanh z * sech z ^ 2)
      (3 * sech y ^ 4 - 2 * sech y ^ 2) y := fun y ↦ ((hasDerivAt_tanh' y).mul
    (hs2 y)).congr_deriv (by linear_combination -2 * sech y ^ 2 *
      (by linarith [Real.tanh_sq_add_sech_sq y] : Real.tanh y ^ 2 = 1 - sech y ^ 2))
  exact ⟨by rw [funext fun y ↦ (hasDerivAt_tanh' y).deriv]; exact (hs2 x).deriv,
    by rw [funext fun y ↦ (hs2 y).deriv]; exact ((((hasDerivAt_tanh' x).const_mul (-2)).mul
      ((Real.hasDerivAt_sech x).fun_pow 2)).congr_deriv
      (by linear_combination 4 * sech x ^ 2 * ht1)).deriv,
    by rw [funext fun y ↦ (hs4 y).deriv]; exact ((((hasDerivAt_tanh' x).const_mul (-4)).mul
      ((Real.hasDerivAt_sech x).fun_pow 4)).congr_deriv
      (by linear_combination 16 * sech x ^ 4 * ht1)).deriv,
    by
      rw [funext fun y ↦ (hts y).deriv]
      exact ((((Real.hasDerivAt_sech x).fun_pow 4).const_mul 3).sub
        (((Real.hasDerivAt_sech x).fun_pow 2).const_mul 2)).congr_deriv (by ring) |>.deriv⟩
private lemma opD2Sub_hypPart (k c d e f g x : ℝ) :
    opD2Sub k (hypPart c d e f g) x =
      -k * c + d * (-2 * Real.tanh x * sech x ^ 2 - k * Real.tanh x) +
      e * ((4 - k) * sech x ^ 2 - 6 * sech x ^ 4) +
      f * ((16 - k) * sech x ^ 4 - 20 * sech x ^ 6) +
      g * (-12 * Real.tanh x * sech x ^ 4 + (4 - k) * Real.tanh x * sech x ^ 2) := by
  have hc1 : ContDiff ℝ 2 (fun y : ℝ ↦ c + d * Real.tanh y) :=
    contDiff_const.add (contDiff_const.mul Real.contDiff_tanh)
  have hc2 : ContDiff ℝ 2 (fun y : ℝ ↦ e * sech y ^ 2) :=
    contDiff_const.mul (Real.contDiff_sech.pow 2)
  have hc3 : ContDiff ℝ 2 (fun y : ℝ ↦ f * sech y ^ 4) :=
    contDiff_const.mul (Real.contDiff_sech.pow 4)
  have hc4 : ContDiff ℝ 2 (fun y : ℝ ↦ g * (Real.tanh y * sech y ^ 2)) :=
    contDiff_const.mul (Real.contDiff_tanh.mul (Real.contDiff_sech.pow 2))
  rw [show hypPart c d e f g = fun y ↦ c + d * Real.tanh y + e * sech y ^ 2 + f * sech y ^ 4 +
      g * (Real.tanh y * sech y ^ 2) from rfl, opD2Sub_add ((hc1.add hc2).add hc3) hc4,
    opD2Sub_add (hc1.add hc2) hc3, opD2Sub_add hc1 hc2, opD2Sub_add contDiff_const
    (contDiff_const.mul Real.contDiff_tanh), opD2Sub_const_mul, opD2Sub_const_mul,
    opD2Sub_const_mul, opD2Sub_const_mul]
  dsimp only [opD2Sub]; rw [show deriv (deriv (fun _ : ℝ ↦ c)) x = 0 by simp,
    (deriv2_tanh_sech_blocks x).1, (deriv2_tanh_sech_blocks x).2.1,
    (deriv2_tanh_sech_blocks x).2.2.1, (deriv2_tanh_sech_blocks x).2.2.2]; ring
private lemma iteratedDeriv2_add3 {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : ContDiff ℝ 2 f₁) (h₂ : ContDiff ℝ 2 f₂) (h₃ : ContDiff ℝ 2 f₃) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ f₁ y + f₂ y + f₃ y) x =
      deriv (deriv f₁) x + deriv (deriv f₂) x + deriv (deriv f₃) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 := opD2Sub_add (a := 0) (h₁.add h₂) h₃ x; have h2 := opD2Sub_add (a := 0) h₁ h₂ x
  simp only [opD2Sub, zero_mul, sub_zero] at h1 h2; linarith
private lemma sech_sq_bounds (x : ℝ) : 0 ≤ sech x ^ 2 ∧ sech x ^ 2 ≤ 1 :=
  ⟨sq_nonneg _, Real.sech_sq_le_one x⟩

theorem r1Alpha_bounded : ∃ M : ℝ, ∀ x : ℝ, |r1Alpha x| ≤ M := by
  refine ⟨20, fun x ↦ ?_⟩
  obtain ⟨_, _⟩ := logExpPos_bounds x; obtain ⟨_, _⟩ := logExpPos_bounds (-x)
  have ht := abs_le.mp (Real.abs_tanh_le_one x); obtain ⟨_, _⟩ := sech_sq_bounds x
  have : -1 ≤ Real.tanh x * sech x ^ 2 ∧ Real.tanh x * sech x ^ 2 ≤ 1 :=
    ⟨by nlinarith, by nlinarith⟩
  rw [r1Alpha_eq_parts]; dsimp only [logPart, hypPart]; rw [abs_le]; constructor <;> linarith

theorem r1Beta_bounded :
    ∃ M : ℝ, ∀ x : ℝ, |r1Beta x| ≤ M ∧ |iteratedDeriv 2 r1Beta x| ≤ M := by
  refine ⟨80, fun x ↦ ?_⟩
  obtain ⟨_, _⟩ := logExpPos_bounds x; obtain ⟨_, _⟩ := logExpPos_bounds (-x)
  obtain ⟨_, _⟩ := arcExpPos_bounds x; obtain ⟨_, _⟩ := arcExpPos_bounds (-x)
  obtain ⟨_, _⟩ := sech_sq_bounds x
  have : 0 ≤ sech x ^ 4 ∧ sech x ^ 4 ≤ 1 :=
    ⟨by positivity, by rw [show sech x ^ 4 = (sech x ^ 2) ^ 2 by ring]; nlinarith⟩
  have hL := opD2Sub_four_logPart (-4) (-4) x; have hA := opD2Sub_one_arcPart 1 1 x
  have hH := opD2Sub_hypPart 0 3 0 1 0 0 x; dsimp only [opD2Sub, hypPart] at hL hA hH
  rw [r1Beta_eq_parts, iteratedDeriv2_add3 (contDiff_logPart (-4) (-4) 2)
    (contDiff_arcPart 1 1 2) (contDiff_hypPart 3 0 1 0 0 2) x]
  dsimp only [logPart, arcPart, hypPart] at hL hA ⊢
  exact ⟨by rw [abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith⟩

theorem r1Gamma_bounded :
    ∃ M : ℝ, ∀ x : ℝ, |r1Gamma x| ≤ M ∧ |iteratedDeriv 2 r1Gamma x| ≤ M := by
  refine ⟨30, fun x ↦ ?_⟩
  obtain ⟨_, _⟩ := logExpPos_bounds x; obtain ⟨_, _⟩ := logExpPos_bounds (-x)
  obtain ⟨_, _⟩ := arcExpPos_bounds x; obtain ⟨_, _⟩ := arcExpPos_bounds (-x)
  have ht := abs_le.mp (Real.abs_tanh_le_one x); obtain ⟨_, _⟩ := sech_sq_bounds x
  have : -2 ≤ -2 * Real.tanh x * sech x ^ 2 ∧ -2 * Real.tanh x * sech x ^ 2 ≤ 2 :=
    ⟨by nlinarith, by nlinarith⟩
  have hL := opD2Sub_four_logPart (-2) 2 x; have hA := opD2Sub_one_arcPart 1 (-1) x
  have hH := opD2Sub_hypPart 0 0 1 0 0 0 x; dsimp only [opD2Sub, hypPart] at hL hA hH
  rw [r1Gamma_eq_parts, iteratedDeriv2_add3 (contDiff_logPart (-2) 2 2)
    (contDiff_arcPart 1 (-1) 2) (contDiff_hypPart 0 1 0 0 0 2) x]
  dsimp only [logPart, arcPart, hypPart] at hL hA ⊢
  exact ⟨by rw [abs_le]; constructor <;> linarith, by rw [abs_le]; constructor <;> linarith⟩

/-- Differential equation `(A.9)` satisfied by the closed-form function `r1Alpha`. -/
theorem r1Alpha_ode (x : ℝ) :
    deriv (deriv r1Alpha) x - 4 * r1Alpha x =
      -6 * (3 - Real.cosh (2 * x)) * Real.tanh x * sech x ^ 4 := by
  change opD2Sub 4 r1Alpha x = _
  rw [r1Alpha_eq_parts, opD2Sub_add (contDiff_logPart 6 (-6) 2) (contDiff_hypPart 0 (-6) 0 0 2 2),
    opD2Sub_four_logPart 6 (-6) x, opD2Sub_hypPart 4 0 (-6) 0 0 2 x]
  dsimp only [hypPart]; obtain ⟨hc2, _, hsc2, _, _⟩ := sech_cosh_sq_identities x
  rw [hc2]; linear_combination -12 * Real.tanh x * sech x ^ 2 * hsc2

private lemma quartic_opD2Sub_1 {f : ℝ → ℝ} {c d e g h₀ : ℝ} (hf : ContDiff ℝ 4 f)
    (hg : opD2Sub 1 f = hypPart c d e g h₀) (x : ℝ) :
    opQ f x = -4 * c + d * (-2 * Real.tanh x * sech x ^ 2 - 4 * Real.tanh x) +
      e * (-6 * sech x ^ 4) + g * (12 * sech x ^ 4 - 20 * sech x ^ 6) +
      h₀ * (-12 * Real.tanh x * sech x ^ 4) := by
  have h := opD2Sub_comp (a := 4) (b := 1) hf x; have hc := opD2Sub_hypPart 4 c d e g h₀ x
  dsimp only [opQ]; rw [hg] at h; linarith
private lemma opQ_logPart (a b x : ℝ) :
    opQ (logPart a b) x = 2 * (a + b) + (-2 * a + 2 * b) *
      (-2 * Real.tanh x * sech x ^ 2 - Real.tanh x) +
      (-a - b) * (3 * sech x ^ 2 - 6 * sech x ^ 4) := by
  have h := opD2Sub_comp (a := 1) (b := 4) (contDiff_logPart a b 4) x
  have hc := opD2Sub_hypPart 1 (-2 * a - 2 * b) (-2 * a + 2 * b) (-a - b) 0 0 x
  rw [funext (opD2Sub_four_logPart a b)] at h; dsimp only [opQ] at *; linarith
private lemma opQ_arcPart (a b x : ℝ) :
    opQ (arcPart a b) x = 2 * (a + b) + ((-a + b) / 2) *
      (-2 * Real.tanh x * sech x ^ 2 - 4 * Real.tanh x) + ((-a - b) / 2) * (-6 * sech x ^ 4) := by
  linarith [quartic_opD2Sub_1 (contDiff_arcPart a b 4) (funext (opD2Sub_one_arcPart a b)) x]
private lemma opQ_hypPart (c d e x : ℝ) :
    opQ (hypPart c d e 0 0) x = 4 * c + 4 * d * Real.tanh x + 2 * d * Real.tanh x * sech x ^ 2 +
      24 * d * Real.tanh x * sech x ^ 4 - 90 * e * sech x ^ 4 + 120 * e * sech x ^ 6 := by
  have hg : opD2Sub 1 (hypPart c d e 0 0) = hypPart (-c) (-d) (3 * e) (-6 * e) (-2 * d) :=
    funext fun y ↦ by rw [opD2Sub_hypPart]; dsimp only [hypPart]; ring
  linarith [quartic_opD2Sub_1 (contDiff_hypPart c d e 0 0 4) hg x]

/-- Differential equation `(A.11)` satisfied by the closed-form function `r1Beta`. -/
theorem r1Beta_ode (x : ℝ) :
    iteratedDeriv 4 r1Beta x - 5 * iteratedDeriv 2 r1Beta x + 4 * r1Beta x =
      3 * (21 - 18 * Real.cosh (2 * x) + Real.cosh (4 * x)) * sech x ^ 6 := by
  change opQ r1Beta x = _
  rw [r1Beta_eq_parts, opQ_add ((contDiff_logPart (-4) (-4) 4).add (contDiff_arcPart 1 1 4))
      (contDiff_hypPart 3 0 1 0 0 4) x, opQ_add (contDiff_logPart (-4) (-4) 4)
      (contDiff_arcPart 1 1 4) x, opQ_logPart (-4) (-4) x, opQ_arcPart 1 1 x, opQ_hypPart 3 0 1 x]
  obtain ⟨hc2, hc4, _, h62, h64⟩ := sech_cosh_sq_identities x
  rw [hc2, hc4]; linear_combination 132 * h62 - 24 * h64

/-- Differential equation `(A.13)` satisfied by the closed-form function `r1Gamma`. -/
theorem r1Gamma_ode (x : ℝ) :
    iteratedDeriv 4 r1Gamma x - 5 * iteratedDeriv 2 r1Gamma x + 4 * r1Gamma x =
      6 * (3 - Real.cosh (2 * x)) * Real.tanh x * sech x ^ 4 := by
  change opQ r1Gamma x = _
  rw [r1Gamma_eq_parts, opQ_add ((contDiff_logPart (-2) 2 4).add (contDiff_arcPart 1 (-1) 4))
      (contDiff_hypPart 0 1 0 0 0 4) x, opQ_add (contDiff_logPart (-2) 2 4)
      (contDiff_arcPart 1 (-1) 4) x, opQ_logPart (-2) 2 x, opQ_arcPart 1 (-1) x,
    opQ_hypPart 0 1 0 x]
  obtain ⟨hc2, _, hsc2, _, _⟩ := sech_cosh_sq_identities x
  rw [hc2]; linear_combination 12 * Real.tanh x * sech x ^ 2 * hsc2

private lemma eq_zero_of_exp_sub_bounded {a C D B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (h : ∀ y : ℝ, 0 ≤ y → |C * Real.exp (a * y) - D * Real.exp (-a * y)| ≤ B) : C = 0 := by
  by_contra hne
  let y : ℝ := (B + |D| + 1) / (a * |C|)
  have hy : 0 ≤ y := by positivity
  have h1 : a * y + 1 ≤ Real.exp (a * y) := Real.add_one_le_exp (a * y)
  have hD : |D * Real.exp (-a * y)| ≤ |D| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have htri : |C| * Real.exp (a * y) ≤ B + |D| := by
    have hle := abs_add_le (C * Real.exp (a * y) - D * Real.exp (-a * y)) (D * Real.exp (-a * y))
    rw [sub_add_cancel] at hle; rw [← abs_of_pos (Real.exp_pos (a * y)), ← abs_mul]
    linarith [h y hy]
  have hCpos : 0 < |C| := abs_pos.mpr hne
  have hid : |C| * (a * y) = B + |D| + 1 := by dsimp only [y]; field_simp [ha.ne', hCpos.ne']
  nlinarith [mul_le_mul_of_nonneg_left h1 hCpos.le]

/-- Uniqueness of bounded `C²` solutions of `v'' - a^2 v = 0` (`a > 0`) on `ℝ`. -/
theorem eq_zero_of_bounded_secondDeriv_sub_sq {v : ℝ → ℝ} {a M : ℝ} (ha : 0 < a)
    (hv : ContDiff ℝ 2 v) (hode : ∀ x : ℝ, deriv (deriv v) x - a ^ 2 * v x = 0)
    (hbd : ∀ x : ℝ, |v x| ≤ M) (x : ℝ) : v x = 0 := by
  have hd1 : ContDiff ℝ 1 (deriv v) := hv.deriv'
  have hv1 : ∀ y, HasDerivAt v (deriv v y) y :=
    fun y ↦ (hv.differentiable (by decide) y).hasDerivAt
  have hv2 : ∀ y, HasDerivAt (deriv v) (a ^ 2 * v y) y := fun y ↦
    ((hd1.differentiable (by decide) y).hasDerivAt).congr_deriv (by linarith [hode y])
  have hexp_d : ∀ b y : ℝ, HasDerivAt (fun z ↦ Real.exp (b * z)) (b * Real.exp (b * y)) y :=
    fun b y ↦ ((Real.hasDerivAt_exp (b * y)).comp y ((hasDerivAt_id y).const_mul b)).congr_deriv
      (by ring)
  have hconst : ∀ f : ℝ → ℝ, (∀ z, HasDerivAt f 0 z) → ∀ y, f y = f 0 := fun f h y ↦
    is_const_of_deriv_eq_zero (fun z ↦ (h z).differentiableAt) (fun z ↦ (h z).deriv) y 0
  let f₁ : ℝ → ℝ := fun y ↦ Real.exp (a * y) * (deriv v y - a * v y)
  let f₂ : ℝ → ℝ := fun y ↦ Real.exp (-a * y) * (deriv v y + a * v y)
  have hC₁ := hconst f₁ fun y ↦
    ((hexp_d a y).mul ((hv2 y).sub ((hv1 y).const_mul a))).congr_deriv (by simp; ring)
  have hC₂ := hconst f₂ fun y ↦
    ((hexp_d (-a) y).mul ((hv2 y).add ((hv1 y).const_mul a))).congr_deriv (by simp; ring)
  have hcomb : ∀ y, 2 * a * v y = f₂ 0 * Real.exp (a * y) - f₁ 0 * Real.exp (-a * y) := fun y ↦ by
    have hexp : Real.exp (a * y) * Real.exp (-a * y) = 1 := by rw [← Real.exp_add]; simp
    have h1 := congrArg (· * Real.exp (-a * y)) (hC₁ y)
    have h2 := congrArg (· * Real.exp (a * y)) (hC₂ y)
    dsimp only [f₁, f₂] at h1 h2 ⊢
    linear_combination h2 - h1 + (deriv v y - a * v y) * hexp - (deriv v y + a * v y) * hexp
  have hB : 0 ≤ 2 * a * M := by have := (abs_nonneg (v 0)).trans (hbd 0); positivity
  have hbd2 : ∀ y, |2 * a * v y| ≤ 2 * a * M := fun y ↦ by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hbd y) (by positivity)
  have hC₂0 : f₂ 0 = 0 := eq_zero_of_exp_sub_bounded ha hB fun y _ ↦ hcomb y ▸ hbd2 y
  have hC₁0 : f₁ 0 = 0 := eq_zero_of_exp_sub_bounded ha hB fun y _ ↦ by
    rw [show f₁ 0 * Real.exp (a * y) - f₂ 0 * Real.exp (-a * y) =
        -(f₂ 0 * Real.exp (a * (-y)) - f₁ 0 * Real.exp (-a * (-y))) by ring_nf,
      abs_neg, ← hcomb (-y)]; exact hbd2 (-y)
  exact (mul_eq_zero.mp (by rw [hcomb x, hC₁0, hC₂0]; ring : 2 * a * v x = 0)).resolve_left
    (by positivity)

/-- Uniqueness of bounded `C⁴` solutions of `v'''' - 5 v'' + 4 v = 0` on `ℝ`. -/
theorem eq_zero_of_bounded_quartic_ode {v : ℝ → ℝ} {M : ℝ} (hv : ContDiff ℝ 4 v)
    (hode : ∀ x : ℝ, iteratedDeriv 4 v x - 5 * iteratedDeriv 2 v x + 4 * v x = 0)
    (hbd0 : ∀ x : ℝ, |v x| ≤ M) (hbd2 : ∀ x : ℝ, |iteratedDeriv 2 v x| ≤ M) (x : ℝ) :
    v x = 0 := by
  let w : ℝ → ℝ := opD2Sub 4 v
  have hw_ode : ∀ y : ℝ, deriv (deriv w) y - 1 ^ 2 * w y = 0 := fun y ↦ by
    have h := opD2Sub_comp (a := 1) (b := 4) hv y
    dsimp only [w, opD2Sub] at h ⊢; rw [one_pow, one_mul]; linarith [hode y]
  have hw_bd : ∀ y : ℝ, |w y| ≤ 5 * M := fun y ↦ by
    have h2 : |deriv (deriv v) y| ≤ M := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hbd2 y
    dsimp only [w, opD2Sub]
    exact ((abs_sub _ _).trans_eq (by rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num])).trans
      (by linarith [hbd0 y])
  have hw0 : ∀ y : ℝ, deriv (deriv v) y - 2 ^ 2 * v y = 0 := fun y ↦ by
    simpa [w, opD2Sub, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      eq_zero_of_bounded_secondDeriv_sub_sq one_pos
        ((hv.deriv'.deriv').sub (contDiff_const.mul (hv.of_le (by norm_num)))) hw_ode hw_bd y
  exact eq_zero_of_bounded_secondDeriv_sub_sq two_pos (hv.of_le (by norm_num)) hw0 hbd0 x

/-- Exact evaluation `r1AlphaInt x = r1Alpha x` for all `x : ℝ` `(A.10)`. -/
theorem r1AlphaInt_eq_r1Alpha (x : ℝ) : r1AlphaInt x = r1Alpha x := by
  obtain ⟨M₁, hM₁⟩ := r1AlphaInt_bounded; obtain ⟨M₂, hM₂⟩ := r1Alpha_bounded
  exact sub_eq_zero.mp (eq_zero_of_bounded_secondDeriv_sub_sq (M := M₁ + M₂) two_pos
    (contDiff_r1AlphaInt.sub (contDiff_r1Alpha 2))
    (fun y ↦ by
      have h := opD2Sub_sub (a := 4) contDiff_r1AlphaInt (contDiff_r1Alpha 2) y
      simp only [opD2Sub] at h; linarith [r1AlphaInt_ode y, r1Alpha_ode y])
    (fun y ↦ (abs_sub (r1AlphaInt y) (r1Alpha y)).trans (by linarith [hM₁ y, hM₂ y])) x)

private lemma eq_of_bounded_quartic_ode_eq {f g rhs : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g)
    (hodef : ∀ y : ℝ, iteratedDeriv 4 f y - 5 * iteratedDeriv 2 f y + 4 * f y = rhs y)
    (hodeg : ∀ y : ℝ, iteratedDeriv 4 g y - 5 * iteratedDeriv 2 g y + 4 * g y = rhs y)
    (hbdf : ∃ M : ℝ, ∀ y : ℝ, |f y| ≤ M ∧ |iteratedDeriv 2 f y| ≤ M)
    (hbdg : ∃ M : ℝ, ∀ y : ℝ, |g y| ≤ M ∧ |iteratedDeriv 2 g y| ≤ M) (x : ℝ) : f x = g x := by
  obtain ⟨M₁, hM₁⟩ := hbdf; obtain ⟨M₂, hM₂⟩ := hbdg
  refine sub_eq_zero.mp (eq_zero_of_bounded_quartic_ode (M := M₁ + M₂) (hf.sub hg)
    (fun y ↦ by have h := opQ_sub hf hg y; dsimp only [opQ] at h; linarith [hodef y, hodeg y])
    (fun y ↦ (abs_sub (f y) (g y)).trans (by linarith [(hM₁ y).1, (hM₂ y).1])) (fun y ↦ ?_) x)
  have h := opD2Sub_sub (a := 0) (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) y
  have hf2 : |deriv (deriv f) y| ≤ M₁ := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hM₁ y).2
  have hg2 : |deriv (deriv g) y| ≤ M₂ := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hM₂ y).2
  simp only [opD2Sub, zero_mul, sub_zero] at h
  rw [iteratedDeriv_succ, iteratedDeriv_one, h]; exact (abs_sub _ _).trans (by linarith)

/-- Exact evaluation `r1BetaInt x = r1Beta x` for all `x : ℝ` `(A.12)`. -/
theorem r1BetaInt_eq_r1Beta (x : ℝ) : r1BetaInt x = r1Beta x :=
  eq_of_bounded_quartic_ode_eq contDiff_r1BetaInt (contDiff_r1Beta 4)
    r1BetaInt_ode r1Beta_ode r1BetaInt_bounded r1Beta_bounded x

/-- Exact evaluation `r1GammaInt x = r1Gamma x` for all `x : ℝ` `(A.14)`. -/
theorem r1GammaInt_eq_r1Gamma (x : ℝ) : r1GammaInt x = r1Gamma x :=
  eq_of_bounded_quartic_ode_eq contDiff_r1GammaInt (contDiff_r1Gamma 4)
    r1GammaInt_ode r1Gamma_ode r1GammaInt_bounded r1Gamma_bounded x

/-! ## Section 6: Final Closed Form `(A.15)` -/

/-- Exact closed-form evaluation of `R₁(x)` in `(A.15)`:
`3 A₀^2 / (64 cosh(x)^2) * (3 π sinh(x) + 16 tanh(x) - 24 x)`. -/
noncomputable def radR1Closed (A₀ x : ℝ) : ℝ :=
  3 * A₀ ^ 2 / (64 * Real.cosh x ^ 2) * (3 * Real.pi * Real.sinh x + 16 * Real.tanh x - 24 * x)
theorem radR1Closed_def : radR1Closed = fun A₀ x ↦
    3 * A₀ ^ 2 / (64 * Real.cosh x ^ 2) *
      (3 * Real.pi * Real.sinh x + 16 * Real.tanh x - 24 * x) := by rfl
@[simp] theorem radR1Closed_apply (A₀ x : ℝ) : radR1Closed A₀ x =
    3 * A₀ ^ 2 / (64 * Real.cosh x ^ 2) *
      (3 * Real.pi * Real.sinh x + 16 * Real.tanh x - 24 * x) := by rfl
theorem radR1Closed_zero (A₀ : ℝ) : radR1Closed A₀ 0 = 0 := by simp
theorem radR1Closed_neg (A₀ x : ℝ) : radR1Closed A₀ (-x) = -radR1Closed A₀ x := by
  simp only [radR1Closed_apply, Real.cosh_neg, Real.sinh_neg, Real.tanh_neg]; ring

/-- Closed-form combination identity assembling `(A.10)`, `(A.12)`, `(A.14)` into `(A.15)`. -/
theorem r1Closed_comb_eq (x : ℝ) :
    r1Alpha x + 3 * Real.tanh x * r1Beta x - 3 * Real.tanh x ^ 2 * r1Gamma x =
      (3 * Real.pi * Real.sinh x + 16 * Real.tanh x - 24 * x) / (2 * Real.cosh x ^ 2) := by
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hlog : Real.log (1 + Real.exp (-2 * x)) - Real.log (1 + Real.exp (2 * x)) = -2 * x := by
    rw [show 1 + Real.exp (-2 * x) = Real.exp (-2 * x) * (1 + Real.exp (2 * x)) by
      rw [mul_add, mul_one, ← Real.exp_add, show -2 * x + 2 * x = 0 by ring, Real.exp_zero,
        add_comm], Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]; ring
  have hexp0 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hexp1 : (1 - Real.tanh x) * Real.exp x = (Real.cosh x)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp [hch]; linear_combination 2 * hexp0
  have hexp2 : (1 + Real.tanh x) * Real.exp (-x) = (Real.cosh x)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp [hch]; linear_combination 2 * hexp0
  have hL1 : (1 - Real.tanh x) ^ 2 * Real.exp (2 * x) = sech x ^ 2 := by
    rw [two_mul, Real.exp_add, ← sq, ← mul_pow, hexp1, Real.sech_def, inv_pow]
  have hL2 : (1 + Real.tanh x) ^ 2 * Real.exp (-2 * x) = sech x ^ 2 := by
    rw [show -2 * x = -x + -x by ring, Real.exp_add, ← sq, ← mul_pow, hexp2, Real.sech_def]
  have hL_comb : 6 * (1 - Real.tanh x) ^ 2 * logExpPos x -
      6 * (1 + Real.tanh x) ^ 2 * logExpPos (-x) = -12 * x * sech x ^ 2 := by
    simp only [logExpPos, mul_neg, neg_mul, neg_neg]; simp only [neg_mul] at hL2 hlog
    linear_combination 6 * Real.log (1 + Real.exp (-(2 * x))) * hL1 -
      6 * Real.log (1 + Real.exp (2 * x)) * hL2 + 6 * sech x ^ 2 * hlog
  have hArc_comb : 3 * Real.tanh x * (arcExpPos x + arcExpPos (-x)) -
      3 * Real.tanh x ^ 2 * (arcExpPos x - arcExpPos (-x)) =
      3 * Real.pi * Real.sinh x / (2 * Real.cosh x ^ 2) := by
    rw [← (arcExp_sinh_cosh x).1, ← (arcExp_sinh_cosh x).2]
    have hc : Real.tanh x * Real.sinh x - Real.tanh x ^ 2 * Real.cosh x = 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]; ring
    have hs : (Real.tanh x - Real.tanh x ^ 2) * Real.exp x = Real.sinh x / Real.cosh x ^ 2 := by
      rw [show (Real.tanh x - Real.tanh x ^ 2) * Real.exp x =
        Real.tanh x * ((1 - Real.tanh x) * Real.exp x) by ring, hexp1, Real.tanh_eq_sinh_div_cosh]
      ring
    linear_combination 3 * Real.pi / 2 * hs - 6 * Real.arctan (Real.exp x) * hc
  have hsqt : Real.tanh x ^ 2 = 1 - sech x ^ 2 := by linarith [Real.tanh_sq_add_sech_sq x]
  have hcomb : r1Alpha x + 3 * Real.tanh x * r1Beta x - 3 * Real.tanh x ^ 2 * r1Gamma x =
      -12 * x * sech x ^ 2 + 3 * Real.pi * Real.sinh x / (2 * Real.cosh x ^ 2) +
        8 * Real.tanh x * sech x ^ 2 := by
    simp only [r1Alpha_eq_parts, r1Beta_eq_parts, r1Gamma_eq_parts, logPart, arcPart, hypPart]
    linear_combination hL_comb + hArc_comb - 3 * Real.tanh x * hsqt
  rw [hcomb, Real.sech_def, inv_pow]; field_simp [hch]; ring

/-- Final exact closed-form theorem `(A.15)`:
`radR1 A₀ x = (radR1Closed A₀ x : ℂ)` for all `A₀, x : ℝ`. -/
theorem radR1_eq_radR1Closed (A₀ x : ℝ) : radR1 A₀ x = (radR1Closed A₀ x : ℂ) := by
  rw [radR1_eq_r1PartsInt, r1AlphaInt_eq_r1Alpha, r1BetaInt_eq_r1Beta, r1GammaInt_eq_r1Gamma,
    r1Closed_comb_eq, radR1Closed_apply]; congr 1; ring

end Papers.arxiv_2305_00497
