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

public import Papers.arxiv_2305_00497.AppendixR1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Alternative Asymptotic Derivation Setup and Dispersion Linearization (Appendix A.2)

This module formalizes the setup of the alternative radiation derivation in Appendix A.2
(`\label{AppendixA}`, Eqs. `(A.16)`, `(A.30)–(A.35)`) of S. Navarro-Obregón, L. M. Nieto, and
J. M. Queiruga, *Inclusion of radiation in the CCM approach of the $\phi^4$ model*
(`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)):

- Alternative spectral amplitude `radAltR0Tilde` `(A.31)`, mode envelope `radAltEtaTilde`
  `(A.32)`, integrand `radAltIntegrand`, equivalence with `radR0` `(A.4)` and `etaRad`, integral
  splitting `(A.16)` of `radR2` `(A.3)`, and explicit pointwise & integral counterexamples
  verifying `+4 i ω_s^2` rather than `-4 i ω_s^2` as printed in `(A.30)`.
- Linear dispersion approximation `radAltOmegaLin` `(A.33)` with exact error identity, quadratic
  bounds, the `(A.34)`–`(A.35)` approximations, and the `I₁ + I₂` parity-recombination identity
  preparing `(A.36)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open scoped Topology

/-! ## Section 1: Alternative Derivation Setup `(A.16)`, `(A.30)–(A.35)` -/

/-- Rescaled spectral amplitude `R̃₀(q)` defined in `(A.31)`. -/
noncomputable def radAltR0Tilde (A₀ q : ℝ) : ℝ :=
  if q = 0 then 0 else
    3 * A₀ ^ 2 / 64 * Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) * (q ^ 2 * (q ^ 2 - 2)) /
      (omegaRad q ^ 2 * Real.sinh (Real.pi * q / 2))

theorem radAltR0Tilde_def : radAltR0Tilde = fun A₀ q ↦
    if q = 0 then 0 else
      3 * A₀ ^ 2 / 64 * Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) * (q ^ 2 * (q ^ 2 - 2)) /
        (omegaRad q ^ 2 * Real.sinh (Real.pi * q / 2)) := by rfl

@[simp] theorem radAltR0Tilde_apply (A₀ q : ℝ) : radAltR0Tilde A₀ q =
    if q = 0 then 0 else
      3 * A₀ ^ 2 / 64 * Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) * (q ^ 2 * (q ^ 2 - 2)) /
        (omegaRad q ^ 2 * Real.sinh (Real.pi * q / 2)) := by rfl

theorem radAltR0Tilde_apply_of_ne_zero {A₀ q : ℝ} (hq : q ≠ 0) : radAltR0Tilde A₀ q =
    3 * A₀ ^ 2 / 64 * Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) * (q ^ 2 * (q ^ 2 - 2)) /
      (omegaRad q ^ 2 * Real.sinh (Real.pi * q / 2)) := by
  rw [radAltR0Tilde_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hq]

theorem radAltR0Tilde_zero (A₀ : ℝ) : radAltR0Tilde A₀ 0 = 0 := by
  rw [radAltR0Tilde_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem radAltR0Tilde_neg (A₀ q : ℝ) : radAltR0Tilde A₀ (-q) = -radAltR0Tilde A₀ q := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [neg_zero, radAltR0Tilde_zero, neg_zero]
  · rw [radAltR0Tilde_apply_of_ne_zero (neg_ne_zero.mpr hq), radAltR0Tilde_apply_of_ne_zero hq]
    simp only [neg_sq, omegaRad_neg, mul_neg, neg_div, Real.sinh_neg, div_neg]

/-- Exact resonant value `R̃₀(2√2) = 3 A₀^2 / (8 √3 sinh(√2 π))`. -/
theorem radAltR0Tilde_res (A₀ : ℝ) :
    radAltR0Tilde A₀ (2 * Real.sqrt 2) =
      3 * A₀ ^ 2 / (8 * Real.sqrt 3 * Real.sinh (Real.sqrt 2 * Real.pi)) := by
  have hq0 : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [radAltR0Tilde_apply_of_ne_zero hq0, omegaRad_sq]
  have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt : Real.sqrt ((8 + 4) / (8 + 1)) = 2 / Real.sqrt 3 := by
    rw [show ((8 + 4 : ℝ) / (8 + 1)) = 2 ^ 2 / 3 by norm_num, Real.sqrt_div (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [hsq2, hsqrt, show Real.pi * (2 * Real.sqrt 2) / 2 = Real.sqrt 2 * Real.pi by ring]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsh : Real.sinh (Real.sqrt 2 * Real.pi) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos).ne'
  field_simp [hs3, hsh]; ring

/-- Plane-wave-stripped continuum eigenmode envelope `η̃_q(x)` defined in `(A.32)`. -/
noncomputable def radAltEtaTilde (q x : ℝ) : ℂ :=
  ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) - 3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)) /
    (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)

theorem radAltEtaTilde_def : radAltEtaTilde = fun q x ↦
    ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) - 3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) := by rfl

@[simp] theorem radAltEtaTilde_apply (q x : ℝ) : radAltEtaTilde q x =
    ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) - 3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) := by rfl

theorem radAltEtaTilde_neg_eq_conj (q x : ℝ) :
    radAltEtaTilde (-q) x = starRingEnd ℂ (radAltEtaTilde q x) := by
  rw [radAltEtaTilde_apply, radAltEtaTilde_apply, map_div₀, Complex.conj_ofReal]
  congr 1
  · simp only [map_sub, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  · congr 1; simp

theorem etaRad_eq_radAltEtaTilde_mul_cexp (q x : ℝ) :
    etaRad q x = radAltEtaTilde q x * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
  rw [etaRad_apply, radAltEtaTilde_apply]

private lemma radAltEtaTilde_res_eq (x : ℝ) :
    radAltEtaTilde (2 * Real.sqrt 2) x =
      (((Real.tanh x ^ 2 - 3) / (2 * Real.sqrt 3) : ℝ) : ℂ) -
        Complex.I * ((Real.sqrt (2 / 3) * Real.tanh x : ℝ) : ℂ) := by
  rw [radAltEtaTilde_apply]
  have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt : Real.sqrt (((2 * Real.sqrt 2) ^ 2 + 1) * ((2 * Real.sqrt 2) ^ 2 + 4)) =
      6 * Real.sqrt 3 := by
    rw [hsq2, show ((8 + 1 : ℝ) * (8 + 4)) = 6 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hsqrt, hsq2, Real.sqrt_div (by norm_num) 3]; push_cast; field_simp [hs3]; ring

theorem radAltEtaTilde_res_re (x : ℝ) :
    (radAltEtaTilde (2 * Real.sqrt 2) x).re = (Real.tanh x ^ 2 - 3) / (2 * Real.sqrt 3) := by
  rw [radAltEtaTilde_res_eq, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem radAltEtaTilde_res_im (x : ℝ) :
    (radAltEtaTilde (2 * Real.sqrt 2) x).im = -(Real.sqrt (2 / 3) * Real.tanh x) := by
  rw [radAltEtaTilde_res_eq, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem tendsto_radAltEtaTilde_res_re_atTop :
    Tendsto (fun x : ℝ ↦ (radAltEtaTilde (2 * Real.sqrt 2) x).re)
      atTop (𝓝 (-(1 / Real.sqrt 3))) := by
  simp_rw [radAltEtaTilde_res_re]
  convert ((Real.tendsto_tanh_atTop.pow 2).sub_const 3).div_const (2 * Real.sqrt 3) using 2
  ring

theorem tendsto_radAltEtaTilde_res_im_atTop :
    Tendsto (fun x : ℝ ↦ (radAltEtaTilde (2 * Real.sqrt 2) x).im)
      atTop (𝓝 (-Real.sqrt (2 / 3))) := by
  simp_rw [radAltEtaTilde_res_im]
  simpa using (Real.tendsto_tanh_atTop.const_mul (Real.sqrt (2 / 3))).neg

/-- Integrand `R̃₀(q) η̃_q(x) (cos(ω_q t) - cos(2 ω_s t)) / (4 ω_s^2 - ω_q^2) exp(i q x)` of
the alternative representation `(A.30)`. -/
noncomputable def radAltIntegrand (A₀ x t q : ℝ) : ℂ :=
  (radAltR0Tilde A₀ q : ℂ) * radAltEtaTilde q x *
    (((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
      (4 * omegaShape ^ 2 - omegaRad q ^ 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))

theorem radAltIntegrand_def : radAltIntegrand = fun A₀ x t q ↦
    (radAltR0Tilde A₀ q : ℂ) * radAltEtaTilde q x *
      (((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by rfl

@[simp] theorem radAltIntegrand_apply (A₀ x t q : ℝ) : radAltIntegrand A₀ x t q =
    (radAltR0Tilde A₀ q : ℂ) * radAltEtaTilde q x *
      (((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by rfl

private lemma q_sq_ne_eight_ae : ∀ᵐ q : ℝ, q ^ 2 ≠ 8 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (2 * Real.sqrt 2)),
    compl_mem_ae_iff.mpr (measure_singleton (-(2 * Real.sqrt 2)))] with q hq1 hq2 h
  exact (mul_eq_zero.mp (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] :
    (q - 2 * Real.sqrt 2) * (q + 2 * Real.sqrt 2) = 0)).elim
    (fun hs ↦ hq1 (sub_eq_zero.mp hs)) (fun ha ↦ hq2 (eq_neg_of_add_eq_zero_left ha))

theorem radAltR0Tilde_div_res_eq_radR0 (A₀ q : ℝ) (hq0 : q ≠ 0) (hq8 : q ^ 2 ≠ 8) :
    radAltR0Tilde A₀ q / (4 * omegaShape ^ 2 - omegaRad q ^ 2) = radR0 A₀ q := by
  rw [radAltR0Tilde_apply_of_ne_zero hq0, radR0_apply,
    show Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) = omegaRad q / Real.sqrt (q ^ 2 + 1) by
      rw [Real.sqrt_div (by positivity), omegaRad_apply]]
  have hs1 : Real.sqrt (q ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hw : omegaRad q ≠ 0 := (omegaRad_pos q).ne'
  have hsh : Real.sinh (Real.pi * q / 2) ≠ 0 :=
    Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hq0) two_ne_zero)
  have hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 ≠ 0 := by
    rw [omegaShape_sq, omegaRad_sq]; intro h; exact hq8 (by linarith)
  field_simp [hs1, hw, hsh, hres]

theorem radAltR0Tilde_eq_radR0_mul_res {A₀ q : ℝ} (hq : q ^ 2 ≠ 8) :
    radAltR0Tilde A₀ q = radR0 A₀ q * (4 * omegaShape ^ 2 - omegaRad q ^ 2) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [radAltR0Tilde_zero, radR0_apply]; simp
  · have hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 ≠ 0 := by
      rw [omegaShape_sq, omegaRad_sq]; intro h; exact hq (by linarith)
    rw [← radAltR0Tilde_div_res_eq_radR0 A₀ q hq0 hq, div_mul_cancel₀ _ hres]

theorem radAltR0Tilde_mul_radAltEtaTilde_mul_cexp_eq {A₀ q x : ℝ} (hq : q ^ 2 ≠ 8) :
    (radAltR0Tilde A₀ q : ℂ) * radAltEtaTilde q x *
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) =
      (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) * etaRad q x := by
  rw [radAltR0Tilde_eq_radR0_mul_res hq, etaRad_eq_radAltEtaTilde_mul_cexp]; push_cast; ring

/-- Exact splitting `(A.16)` of the `radR2` integrand away from `q^2 = 8`,
demonstrating that its third term carries `+4 i ω_s^2`, not `-4 i ω_s^2` as printed in
`(A.30)`. -/
theorem radR2_integrand_eq_split {A₀ q x t : ℝ} (hq : q ^ 2 ≠ 8) :
    (-Complex.I) * (radR0 A₀ q : ℂ) *
        ((omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
          (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t) : ℝ) : ℂ) *
        etaRad q x =
      (-Complex.I) * (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
        ((2 * Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) : ℝ) : ℂ) * etaRad q x +
      4 * Complex.I * (omegaShape ^ 2 : ℂ) * radAltIntegrand A₀ x t q := by
  have hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 ≠ 0 := by
    rw [omegaShape_sq, omegaRad_sq]; intro h; exact hq (by linarith)
  have hdiv : ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
      (((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2) : ℝ) : ℂ) =
      ((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) : ℝ) : ℂ) := by
    exact_mod_cast mul_div_cancel₀ _ hres
  rw [radAltIntegrand_apply, show (radAltR0Tilde A₀ q : ℂ) * radAltEtaTilde q x *
      (((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) =
      ((radAltR0Tilde A₀ q : ℂ) * radAltEtaTilde q x *
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) *
      (((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2) : ℝ) : ℂ) by ring,
    radAltR0Tilde_mul_radAltEtaTilde_mul_cexp_eq hq,
    show (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) * etaRad q x *
        (((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
          (4 * omegaShape ^ 2 - omegaRad q ^ 2) : ℝ) : ℂ) =
      (radR0 A₀ q : ℂ) * etaRad q x *
        (((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
          (((Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
            (4 * omegaShape ^ 2 - omegaRad q ^ 2) : ℝ) : ℂ)) by ring,
    hdiv]
  push_cast; ring

private lemma abs_pow_div_sinh_le_alt (n : ℕ) (hn : 1 ≤ n) :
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

private lemma integrable_exp_neg_half_abs_alt :
    Integrable (fun q : ℝ ↦ Real.exp (-(1 / 2 * |q|))) := by
  simpa using TauCeti.integrable_exp_neg_mul_abs (half_pos zero_lt_one)

private lemma bound_radAltR0Tilde_mul (A₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ,
      |radAltR0Tilde A₀ q| ≤ |(q ^ 2 + 4) * radAltR0Tilde A₀ q| ∧
      |(q ^ 2 + 4) * radAltR0Tilde A₀ q| ≤ C * Real.exp (-(1 / 2 * |q|)) := by
  obtain ⟨C₂, _, hb₂⟩ := abs_pow_div_sinh_le_alt 2 (by decide)
  obtain ⟨C₄, _, hb₄⟩ := abs_pow_div_sinh_le_alt 4 (by decide)
  set c₀ : ℝ := 3 * A₀ ^ 2 / 64
  refine ⟨2 * c₀ * (C₄ + 2 * C₂) + 1, by positivity, fun q ↦ ⟨?_, ?_⟩⟩
  · calc |radAltR0Tilde A₀ q| = 1 * |radAltR0Tilde A₀ q| := (one_mul _).symm
      _ ≤ (q ^ 2 + 4) * |radAltR0Tilde A₀ q| :=
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg q]) (abs_nonneg _)
      _ = |(q ^ 2 + 4) * radAltR0Tilde A₀ q| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < q ^ 2 + 4)]
  · rcases eq_or_ne q 0 with rfl | hq0
    · rw [radAltR0Tilde_zero, mul_zero, abs_zero]; positivity
    · rw [radAltR0Tilde_apply_of_ne_zero hq0, omegaRad_sq]
      have hq4 : q ^ 2 + 4 ≠ 0 := by positivity
      rw [show (q ^ 2 + 4) * (c₀ * Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) *
            (q ^ 2 * (q ^ 2 - 2)) / ((q ^ 2 + 4) * Real.sinh (Real.pi * q / 2))) =
          c₀ * Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) *
            (q ^ 4 / Real.sinh (Real.pi * q / 2) - 2 * (q ^ 2 / Real.sinh (Real.pi * q / 2))) by
        field_simp [hq4]]
      have hsqrt_le : Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) ≤ 2 := by
        rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
        rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg q]
      have hsub : |q ^ 4 / Real.sinh (Real.pi * q / 2) -
        2 * (q ^ 2 / Real.sinh (Real.pi * q / 2))| ≤
          (C₄ + 2 * C₂) * Real.exp (-(1 / 2 * |q|)) := by
        have htri := abs_sub (q ^ 4 / Real.sinh (Real.pi * q / 2))
          (2 * (q ^ 2 / Real.sinh (Real.pi * q / 2)))
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
        linarith [hb₄ q, hb₂ q]
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c₀),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ c₀)) hsub
        (abs_nonneg _) (by positivity)
      linarith [Real.exp_pos (-(1 / 2 * |q|))]

private lemma norm_radAltEtaTilde_le_four (q x : ℝ) : ‖radAltEtaTilde q x‖ ≤ 4 := by
  rw [radAltEtaTilde_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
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

private lemma measurable_radAltR0Tilde (A₀ : ℝ) : Measurable (radAltR0Tilde A₀) := by
  simp_rw [radAltR0Tilde_def, omegaRad_def]
  exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const (by fun_prop)

private lemma measurable_radAltEtaTilde (x : ℝ) : Measurable (fun q ↦ radAltEtaTilde q x) := by
  simp_rw [radAltEtaTilde_def]; fun_prop

private lemma cexp_mul_norm_one (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma abs_cos_sub_div_res_le (q t : ℝ) :
    |(Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2)| ≤ |t| / 4 := by
  by_cases hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 = 0
  · rw [hres, div_zero, abs_zero]; positivity
  have hs : 2 ≤ 2 * omegaShape := by
    rw [omegaShape_def]; nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsum : 4 ≤ omegaRad q + 2 * omegaShape := by linarith [two_le_omegaRad q]
  have hsum_pos : 0 < omegaRad q + 2 * omegaShape := by linarith
  have hdiff : omegaRad q - 2 * omegaShape ≠ 0 :=
    fun hd ↦ hres (by linear_combination -(omegaRad q + 2 * omegaShape) * hd)
  have hden : |-(omegaRad q - 2 * omegaShape) * (omegaRad q + 2 * omegaShape)| =
      |omegaRad q - 2 * omegaShape| * (omegaRad q + 2 * omegaShape) := by
    rw [abs_mul, abs_neg, abs_of_pos hsum_pos]
  rw [show 4 * omegaShape ^ 2 - omegaRad q ^ 2 =
      -(omegaRad q - 2 * omegaShape) * (omegaRad q + 2 * omegaShape) by ring,
    abs_div, hden]
  have hcd := Real.abs_cos_sub_cos_le (omegaRad q * t) (2 * omegaShape * t)
  rw [← sub_mul, abs_mul] at hcd
  rw [div_le_iff₀ (mul_pos (abs_pos.mpr hdiff) hsum_pos)]
  calc |Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)|
      ≤ |omegaRad q - 2 * omegaShape| * |t| := hcd
    _ = (|t| / 4) * (|omegaRad q - 2 * omegaShape| * 4) := by ring
    _ ≤ (|t| / 4) * (|omegaRad q - 2 * omegaShape| * (omegaRad q + 2 * omegaShape)) := by gcongr

private lemma abs_deriv_cos_sub_div_res_le (q t : ℝ) :
    |(-omegaRad q * Real.sin (omegaRad q * t) + 2 * omegaShape * Real.sin (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2)| ≤ |t| + 1 := by
  by_cases hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 = 0
  · rw [hres, div_zero, abs_zero]; positivity
  have h2s : 2 ≤ 2 * omegaShape := by
    rw [omegaShape_def]; nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsum : 0 < omegaRad q + 2 * omegaShape := by linarith [two_le_omegaRad q]
  have hdiff : omegaRad q - 2 * omegaShape ≠ 0 :=
    fun hd ↦ hres (by linear_combination -(omegaRad q + 2 * omegaShape) * hd)
  have hd2 : 2 * omegaShape - omegaRad q ≠ 0 := fun h ↦ hdiff (by linarith)
  have hsp : (-omegaRad q * Real.sin (omegaRad q * t) +
        2 * omegaShape * Real.sin (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2) =
      (2 * omegaShape / (omegaRad q + 2 * omegaShape)) *
        ((Real.sin (2 * omegaShape * t) - Real.sin (omegaRad q * t)) /
          (2 * omegaShape - omegaRad q)) +
        Real.sin (omegaRad q * t) / (omegaRad q + 2 * omegaShape) := by
    rw [show 4 * omegaShape ^ 2 - omegaRad q ^ 2 =
        (2 * omegaShape - omegaRad q) * (omegaRad q + 2 * omegaShape) by ring]
    field_simp [hsum.ne', hd2]; ring
  rw [hsp]
  have h1 : |2 * omegaShape / (omegaRad q + 2 * omegaShape)| ≤ 1 := by
    rw [abs_of_pos (div_pos (by linarith) hsum), div_le_one hsum]; linarith [omegaRad_pos q]
  have h2 : |(Real.sin (2 * omegaShape * t) - Real.sin (omegaRad q * t)) /
      (2 * omegaShape - omegaRad q)| ≤ |t| := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hd2)]
    exact (Real.abs_sin_sub_sin_le _ _).trans_eq (by rw [← sub_mul, abs_mul, mul_comm])
  have h3 : |Real.sin (omegaRad q * t) / (omegaRad q + 2 * omegaShape)| ≤ 1 := by
    rw [abs_div, abs_of_pos hsum]
    exact div_le_one_of_le₀ ((Real.abs_sin_le_one _).trans (by linarith [omegaRad_pos q])) hsum.le
  have hadd := abs_add_le
    ((2 * omegaShape / (omegaRad q + 2 * omegaShape)) *
      ((Real.sin (2 * omegaShape * t) - Real.sin (omegaRad q * t)) /
        (2 * omegaShape - omegaRad q)))
    (Real.sin (omegaRad q * t) / (omegaRad q + 2 * omegaShape))
  rw [abs_mul] at hadd
  have h12 := (mul_le_of_le_one_left (abs_nonneg _) h1).trans h2
  linarith

private lemma integrable_radAltR0Tilde_mul_etaRad (A₀ x : ℝ) :
    Integrable (fun q : ℝ ↦ (radAltR0Tilde A₀ q : ℂ) * radAltEtaTilde q x *
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) := by
  obtain ⟨C, _, hC⟩ := bound_radAltR0Tilde_mul A₀
  have hm : Measurable (fun q : ℝ ↦ (radAltR0Tilde A₀ q : ℂ) * radAltEtaTilde q x *
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) :=
    ((Complex.continuous_ofReal.measurable.comp (measurable_radAltR0Tilde A₀)).mul
      (measurable_radAltEtaTilde x)).mul (by fun_prop)
  refine (integrable_exp_neg_half_abs_alt.const_mul (4 * C)).mono' hm.aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, cexp_mul_norm_one, mul_one]
  exact (mul_le_mul ((hC q).1.trans (hC q).2) (norm_radAltEtaTilde_le_four q x)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem integrable_radAltIntegrand (A₀ x t : ℝ) :
    Integrable (radAltIntegrand A₀ x t) := by
  obtain ⟨C, _, hC⟩ := bound_radAltR0Tilde_mul A₀
  have hm : Measurable (fun q ↦ radAltIntegrand A₀ x t q) := by
    simp_rw [radAltIntegrand_def, omegaRad_def]
    exact (((Complex.continuous_ofReal.measurable.comp (measurable_radAltR0Tilde A₀)).mul
      (measurable_radAltEtaTilde x)).mul (by fun_prop)).mul (by fun_prop)
  refine (integrable_exp_neg_half_abs_alt.const_mul (C * |t|)).mono' hm.aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  rw [radAltIntegrand_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, cexp_mul_norm_one, mul_one]
  have h1 := mul_le_mul ((hC q).1.trans (hC q).2) (norm_radAltEtaTilde_le_four q x)
    (norm_nonneg _) (by positivity)
  exact (mul_le_mul h1 (abs_cos_sub_div_res_le q t) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

/-- Integral-level splitting `(A.16)` of `radR2 A₀ x t`, verifying that the third term carries
coefficient `+4 i ω_s^2`, not `-4 i ω_s^2` as printed in `(A.30)`. -/
theorem radR2_eq_split (A₀ x t : ℝ) :
    radR2 A₀ x t =
      ((-Complex.I) * ∫ q : ℝ, (radR0 A₀ q : ℂ) *
        ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
        ((2 * Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) : ℝ) : ℂ) *
        etaRad q x) +
      4 * Complex.I * (omegaShape ^ 2 : ℂ) * ∫ q : ℝ, radAltIntegrand A₀ x t q := by
  have hi1 : Integrable (fun q : ℝ ↦
      (-Complex.I) * (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
        ((2 * Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) : ℝ) : ℂ) *
        etaRad q x) := by
    have hm : Measurable (fun q : ℝ ↦
        (-Complex.I) * (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
          ((2 * Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) : ℝ) : ℂ) *
          etaRad q x) := by
      simp_rw [radR0_def, etaRad_def, omegaRad_def]; fun_prop
    refine ((integrable_radAltR0Tilde_mul_etaRad A₀ x).norm.const_mul 3).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [q_sq_ne_eight_ae] with q hq8
    have hmul : (radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) * etaRad q x =
        (radAltR0Tilde A₀ q : ℂ) * radAltEtaTilde q x *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) :=
      (radAltR0Tilde_mul_radAltEtaTilde_mul_cexp_eq hq8).symm
    rw [show (-Complex.I) * (radR0 A₀ q : ℂ) *
          ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
          ((2 * Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) : ℝ) : ℂ) *
          etaRad q x =
        (-Complex.I) * ((2 * Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) : ℝ) : ℂ) *
          ((radR0 A₀ q : ℂ) * ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) * etaRad q x) by
        ring, hmul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hc : |2 * Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)| ≤ 3 := by
      have := abs_sub (2 * Real.cos (omegaRad q * t)) (Real.cos (2 * omegaShape * t))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
      linarith [Real.abs_cos_le_one (omegaRad q * t), Real.abs_cos_le_one (2 * omegaShape * t)]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have hi2 : Integrable (fun q : ℝ ↦
      4 * Complex.I * (omegaShape ^ 2 : ℂ) * radAltIntegrand A₀ x t q) :=
    (integrable_radAltIntegrand A₀ x t).const_mul _
  have hr2 : radR2 A₀ x t = ∫ q : ℝ,
      (-Complex.I) * (radR0 A₀ q : ℂ) *
        ((omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
          (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t) : ℝ) : ℂ) *
        etaRad q x := by
    rw [radR2_apply, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun q ↦ by ring)
  have hae : (fun q : ℝ ↦ (-Complex.I) * (radR0 A₀ q : ℂ) *
      ((omegaRad q ^ 2 * Real.cos (2 * omegaShape * t) +
        (4 * omegaShape ^ 2 - 2 * omegaRad q ^ 2) * Real.cos (omegaRad q * t) : ℝ) : ℂ) *
      etaRad q x) =ᵐ[volume]
      (fun q : ℝ ↦ (-Complex.I) * (radR0 A₀ q : ℂ) *
        ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
        ((2 * Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) : ℝ) : ℂ) * etaRad q x +
        4 * Complex.I * (omegaShape ^ 2 : ℂ) * radAltIntegrand A₀ x t q) :=
    q_sq_ne_eight_ae.mono fun q hq ↦ radR2_integrand_eq_split hq
  have hsum : (∫ q : ℝ, (-Complex.I) * (radR0 A₀ q : ℂ) *
      ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
      ((2 * Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) : ℝ) : ℂ) * etaRad q x) =
      (-Complex.I) * ∫ q : ℝ, (radR0 A₀ q : ℂ) *
        ((4 * omegaShape ^ 2 - omegaRad q ^ 2 : ℝ) : ℂ) *
        ((2 * Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t) : ℝ) : ℂ) *
        etaRad q x := by
    rw [← integral_const_mul (-Complex.I)]
    exact integral_congr_ae (.of_forall fun q ↦ by ring)
  rw [hr2, integral_congr_ae hae, integral_add hi1 hi2, integral_const_mul, hsum]

/-- Explicit pointwise counterexample at `A₀ = 1, q = 1, x = 0, t = π / (2 ω_s)` showing that the
third term of `radR2` in `(A.3)`/`(A.16)` equals `+4 i ω_s^2 * radAltIntegrand`, not `-4 i ω_s^2 *
radAltIntegrand` as written in `(A.30)`. -/
theorem radR2_thirdTerm_integrand_ne_literal :
    4 * Complex.I * (omegaShape ^ 2 : ℂ) * radAltIntegrand 1 0 (Real.pi / (2 * omegaShape)) 1 ≠
      -4 * Complex.I * (omegaShape ^ 2 : ℂ) *
        radAltIntegrand 1 0 (Real.pi / (2 * omegaShape)) 1 := by
  intro heq
  have hzero : radAltIntegrand 1 0 (Real.pi / (2 * omegaShape)) 1 = 0 := by
    apply mul_left_cancel₀ (show (8 * Complex.I * (omegaShape ^ 2 : ℂ)) ≠ 0 by
      simp [Complex.I_ne_zero, omegaShape_pos.ne'])
    linear_combination heq
  rw [radAltIntegrand_apply] at hzero
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    mul_eq_zero, Complex.ofReal_eq_zero] at hzero
  rcases hzero with ((hr0 | heta) | hcos)
  · rw [radAltR0Tilde_apply_of_ne_zero one_ne_zero, div_eq_zero_iff] at hr0
    rcases hr0 with hnum | hden
    · norm_num [show Real.sqrt (((1 : ℝ) ^ 2 + 4) / ((1 : ℝ) ^ 2 + 1)) ≠ 0 from
        (Real.sqrt_pos.mpr (by norm_num)).ne'] at hnum
    · have hsh : Real.sinh (Real.pi * 1 / 2) ≠ 0 := Real.sinh_ne_zero.mpr (by positivity)
      rw [omegaRad_sq] at hden; norm_num [hsh] at hden
  · rw [radAltEtaTilde_apply, div_eq_zero_iff] at heta
    rcases heta with hnum | hden
    · have hre := congrArg Complex.re hnum
      simp only [Real.tanh_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub,
        Complex.ofReal_zero, Complex.zero_re, Complex.ofReal_re, sub_zero] at hre
      norm_num at hre
    · norm_num [show (Real.sqrt (((1 : ℝ) ^ 2 + 1) * ((1 : ℝ) ^ 2 + 4)) : ℂ) ≠ 0 from by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'] at hden
  · rw [div_eq_zero_iff] at hcos
    rcases hcos with hnum | hden
    · rw [show 2 * omegaShape * (Real.pi / (2 * omegaShape)) = Real.pi by
        field_simp [omegaShape_pos.ne'], Real.cos_pi, sub_neg_eq_add] at hnum
      have hθ_pos : 0 < omegaRad 1 * (Real.pi / (2 * omegaShape)) :=
        mul_pos (omegaRad_pos 1) (div_pos Real.pi_pos (mul_pos two_pos omegaShape_pos))
      have hθ_lt : omegaRad 1 * (Real.pi / (2 * omegaShape)) < Real.pi := by
        have hlt : omegaRad 1 < 2 * omegaShape := by
          rw [omegaRad_apply, omegaShape_def, show 2 * Real.sqrt 3 = Real.sqrt 12 by
            rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        rw [mul_div_assoc', div_lt_iff₀ (mul_pos two_pos omegaShape_pos)]
        nlinarith [Real.pi_pos]
      have hgt : -1 < Real.cos (omegaRad 1 * (Real.pi / (2 * omegaShape))) := by
        rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt
      linarith
    · rw [omegaShape_sq, omegaRad_sq] at hden; norm_num at hden

/-- Integral-level counterexample at `A₀ = 1, x = 6` proving that `∫ q, radAltIntegrand 1 6 t q`
is nonvanishing (its second `t`-derivative at `t = 0` equals `-i R₁(6) ≠ 0`), so the corrected
`(A.30)` integral `+4 i ω_s^2 ∫ ...` strictly differs from literal `-4 i ω_s^2 ∫ ...`. -/
theorem radR2_thirdTerm_integral_ne_literal :
    ∃ t : ℝ, 4 * Complex.I * (omegaShape ^ 2 : ℂ) * ∫ q : ℝ, radAltIntegrand 1 6 t q ≠
      -4 * Complex.I * (omegaShape ^ 2 : ℂ) * ∫ q : ℝ, radAltIntegrand 1 6 t q := by
  let g : ℝ → ℂ := fun q ↦
    (radAltR0Tilde 1 q : ℂ) * radAltEtaTilde q 6 * Complex.exp (Complex.I * (q : ℂ) * (6 : ℂ))
  let K : ℝ → ℝ → ℝ := fun q t ↦
    (Real.cos (omegaRad q * t) - Real.cos (2 * omegaShape * t)) /
      (4 * omegaShape ^ 2 - omegaRad q ^ 2)
  let K' : ℝ → ℝ → ℝ := fun q t ↦
    (-omegaRad q * Real.sin (omegaRad q * t) + 2 * omegaShape * Real.sin (2 * omegaShape * t)) /
      (4 * omegaShape ^ 2 - omegaRad q ^ 2)
  let K'' : ℝ → ℝ → ℝ := fun q t ↦
    (-omegaRad q ^ 2 * Real.cos (omegaRad q * t) +
      4 * omegaShape ^ 2 * Real.cos (2 * omegaShape * t)) /
      (4 * omegaShape ^ 2 - omegaRad q ^ 2)
  have hg_int : Integrable g := integrable_radAltR0Tilde_mul_etaRad 1 6
  obtain ⟨C, _, hC⟩ := bound_radAltR0Tilde_mul 1
  have hm_g : Measurable g :=
    ((Complex.continuous_ofReal.measurable.comp (measurable_radAltR0Tilde 1)).mul
      (measurable_radAltEtaTilde 6)).mul (by fun_prop)
  have hm_K' : ∀ s, Measurable (fun q ↦ g q * (K' q s : ℂ)) := fun s ↦ by
    refine hm_g.mul (Complex.continuous_ofReal.measurable.comp ?_)
    simp_rw [K', omegaRad_def]; fun_prop
  have hm_K'' : Measurable (fun q ↦ g q * (K'' q 0 : ℂ)) := by
    refine hm_g.mul (Complex.continuous_ofReal.measurable.comp ?_)
    simp_rw [K'', omegaRad_def]; fun_prop
  have hK1 : ∀ q t : ℝ, HasDerivAt (K q) (K' q t) t := fun q t ↦ by
    by_cases hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 = 0
    · simp only [K, K', hres, div_zero]; exact hasDerivAt_const t (0 : ℝ)
    · have h1 := (Real.hasDerivAt_cos (omegaRad q * t)).comp t
        ((hasDerivAt_id t).const_mul (omegaRad q))
      have h2 := (Real.hasDerivAt_cos (2 * omegaShape * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * omegaShape))
      exact ((h1.sub h2).div_const _).congr_deriv (by ring)
  have hK2 : ∀ q t : ℝ, HasDerivAt (K' q) (K'' q t) t := fun q t ↦ by
    by_cases hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 = 0
    · simp only [K', K'', hres, div_zero]; exact hasDerivAt_const t (0 : ℝ)
    · have h1 := ((Real.hasDerivAt_sin (omegaRad q * t)).comp t
        ((hasDerivAt_id t).const_mul (omegaRad q))).const_mul (-omegaRad q)
      have h2 := ((Real.hasDerivAt_sin (2 * omegaShape * t)).comp t
        ((hasDerivAt_id t).const_mul (2 * omegaShape))).const_mul (2 * omegaShape)
      exact ((h1.add h2).div_const _).congr_deriv (by ring)
  have hFg : ∀ t q : ℝ, radAltIntegrand 1 6 t q = g q * (K q t : ℂ) := fun t q ↦ by
    dsimp only [g, K]; rw [radAltIntegrand_apply]; push_cast; ring
  let F : ℝ → ℂ := fun t ↦ ∫ q : ℝ, radAltIntegrand 1 6 t q
  let F' : ℝ → ℂ := fun t ↦ ∫ q : ℝ, g q * (K' q t : ℂ)
  let F'' : ℝ → ℂ := fun t ↦ ∫ q : ℝ, g q * (K'' q t : ℂ)
  have hF_deriv : ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht ↦ by
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s q ↦ g q * (K q s : ℂ)) (F' := fun s q ↦ g q * (K' q s : ℂ))
      (bound := fun q ↦ 2 * ‖g q‖) (Metric.isOpen_ball.mem_nhds ht)
      (.of_forall fun s ↦ (integrable_radAltIntegrand 1 6 s).aestronglyMeasurable.congr
        (.of_forall fun q ↦ hFg s q))
      ((integrable_radAltIntegrand 1 6 t).congr (.of_forall fun q ↦ hFg t q))
      (hm_K' t).aestronglyMeasurable
      (.of_forall fun q s hs ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm 2]
        exact mul_le_mul_of_nonneg_left
          ((abs_deriv_cos_sub_div_res_le q s).trans (by linarith)) (norm_nonneg _))
      (hg_int.norm.const_mul 2) (.of_forall fun q s _ ↦ ((hK1 q s).ofReal_comp).const_mul (g q))
    rw [show F = fun s ↦ ∫ q : ℝ, g q * (K q s : ℂ) from funext fun s ↦
      integral_congr_ae (.of_forall fun q ↦ hFg s q)]
    exact hderiv.2
  have hF'_deriv : HasDerivAt F' (F'' 0) 0 := by
    have hint0 : Integrable (fun q : ℝ ↦ g q * (K' q 0 : ℂ)) :=
      (hg_int.norm.const_mul 2).mono' (hm_K' 0).aestronglyMeasurable (.of_forall fun q ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm 2]
        exact mul_le_mul_of_nonneg_left
          ((abs_deriv_cos_sub_div_res_le q 0).trans (by norm_num)) (norm_nonneg _))
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s q ↦ g q * (K' q s : ℂ)) (F' := fun s q ↦ g q * (K'' q s : ℂ))
      (bound := fun q ↦ 2 * C * Real.exp (-(1 / 2 * |q|)))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      (.of_forall fun s ↦ (hm_K' s).aestronglyMeasurable) hint0 hm_K''.aestronglyMeasurable
      (.of_forall fun q s hs ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
        have hK''_bd : |K'' q s| ≤ 2 * ((q ^ 2 + 4) / 4) := by
          by_cases hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 = 0
          · simp only [K'', hres, div_zero, abs_zero]; positivity
          · have heq : K'' q s = Real.cos (2 * omegaShape * s) + omegaRad q ^ 2 *
                ((Real.cos (2 * omegaShape * s) - Real.cos (omegaRad q * s)) /
                  (4 * omegaShape ^ 2 - omegaRad q ^ 2)) := by
              dsimp only [K'']; field_simp [hres]; ring
            rw [heq]
            have hc2 : |(Real.cos (2 * omegaShape * s) - Real.cos (omegaRad q * s)) /
                (4 * omegaShape ^ 2 - omegaRad q ^ 2)| ≤ |s| / 4 := by
              rw [← neg_sub (Real.cos (omegaRad q * s)), neg_div, abs_neg]
              exact abs_cos_sub_div_res_le q s
            have htri := abs_add_le (Real.cos (2 * omegaShape * s))
              (omegaRad q ^ 2 * ((Real.cos (2 * omegaShape * s) - Real.cos (omegaRad q * s)) /
                (4 * omegaShape ^ 2 - omegaRad q ^ 2)))
            rw [abs_mul, abs_of_nonneg (sq_nonneg (omegaRad q)), omegaRad_sq] at htri
            have hm := mul_le_mul_of_nonneg_left (hc2.trans (by linarith : |s| / 4 ≤ 1 / 4))
              (by positivity : 0 ≤ q ^ 2 + 4)
            have hq4 : (1 : ℝ) ≤ (q ^ 2 + 4) / 4 := by linarith [sq_nonneg q]
            rw [omegaRad_sq] at hm ⊢
            linarith [Real.abs_cos_le_one (2 * omegaShape * s)]
        have hg_le : ‖g q‖ ≤ 4 * |radAltR0Tilde 1 q| := by
          dsimp only [g]
          have hn : ‖Complex.exp (Complex.I * (q : ℂ) * (6 : ℂ))‖ = 1 := by
            simpa using cexp_mul_norm_one q 6
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hn, mul_one,
            mul_comm (|radAltR0Tilde 1 q|)]
          exact mul_le_mul_of_nonneg_right (norm_radAltEtaTilde_le_four q 6) (abs_nonneg _)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖g q‖ * |K'' q s|
            ≤ (4 * |radAltR0Tilde 1 q|) * (2 * ((q ^ 2 + 4) / 4)) :=
                mul_le_mul hg_le hK''_bd (abs_nonneg _) (by positivity)
          _ = 2 * |(q ^ 2 + 4) * radAltR0Tilde 1 q| := by
                rw [abs_mul, abs_of_pos (by positivity : 0 < q ^ 2 + 4)]; ring
          _ ≤ 2 * (C * Real.exp (-(1 / 2 * |q|))) := by gcongr; exact (hC q).2
          _ = 2 * C * Real.exp (-(1 / 2 * |q|)) := by ring)
      (integrable_exp_neg_half_abs_alt.const_mul (2 * C))
      (.of_forall fun q s _ ↦ ((hK2 q s).ofReal_comp).const_mul (g q))
    exact hderiv.2
  have hF''0 : F'' 0 = -Complex.I * (radR1Closed 1 6 : ℂ) := by
    have hae : ∀ᵐ q : ℝ, g q * (K'' q 0 : ℂ) = g q := by
      filter_upwards [q_sq_ne_eight_ae] with q hq8
      have hres : 4 * omegaShape ^ 2 - omegaRad q ^ 2 ≠ 0 := by
        rw [omegaShape_sq, omegaRad_sq]; intro h; exact hq8 (by linarith)
      have hK0 : K'' q 0 = 1 := by
        dsimp only [K'']; simp only [mul_zero, Real.cos_zero, mul_one]; field_simp [hres]; ring
      rw [hK0, Complex.ofReal_one, mul_one]
    have hr1 : Complex.I * ∫ q : ℝ, g q = radR1 1 6 := by
      rw [radR1_apply]; congr 1
      exact integral_congr_ae (q_sq_ne_eight_ae.mono fun _ ↦
        radAltR0Tilde_mul_radAltEtaTilde_mul_cexp_eq)
    dsimp only [F'']; rw [integral_congr_ae hae]
    have hmul := congrArg (-Complex.I * ·) hr1
    rwa [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, radR1_eq_radR1Closed] at hmul
  have hR1_pos : 0 < radR1Closed 1 6 := by
    rw [radR1Closed_apply]
    have hexp6 : (64 : ℝ) ≤ Real.exp 6 := by
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ Real.exp 1 ^ 6 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_neg : Real.exp (-6) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hsh : (31 : ℝ) ≤ Real.sinh 6 := by rw [Real.sinh_eq]; linarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have ht : -1 ≤ Real.tanh 6 := (abs_le.mp (Real.abs_tanh_le_one 6)).1
    exact mul_pos (div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos (Real.cosh_pos 6) 2)))
      (by nlinarith)
  have hF_ne : ∃ t : ℝ, F t ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hF'_zero : ∀ t ∈ Metric.ball (0 : ℝ) 1, F' t = 0 := fun t ht ↦
      (hF_deriv t ht).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
        (.of_forall fun s ↦ hzero s))
    have hF''_zero : F'' 0 = 0 := hF'_deriv.unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)) hF'_zero))
    rw [hF''0] at hF''_zero
    have hR0 : (radR1Closed 1 6 : ℂ) = 0 := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero); rw [mul_zero]; exact hF''_zero
    exact hR1_pos.ne' (Complex.ofReal_eq_zero.mp hR0)
  obtain ⟨t, ht⟩ := hF_ne
  refine ⟨t, fun heq ↦ ht ?_⟩
  apply mul_left_cancel₀ (show (8 * Complex.I * (omegaShape ^ 2 : ℂ)) ≠ 0 by
    simp [Complex.I_ne_zero, omegaShape_pos.ne'])
  rw [mul_zero]; linear_combination heq

/-- Linearized dispersion relation `ω̃_q = 2√3 + √(2/3)(q - 2√2)` from `(A.33)`–`(A.35)`. -/
noncomputable def radAltOmegaLin (q : ℝ) : ℝ :=
  2 * Real.sqrt 3 + Real.sqrt (2 / 3) * (q - 2 * Real.sqrt 2)

theorem radAltOmegaLin_def : radAltOmegaLin = fun q ↦
    2 * Real.sqrt 3 + Real.sqrt (2 / 3) * (q - 2 * Real.sqrt 2) := by rfl

@[simp] theorem radAltOmegaLin_apply (q : ℝ) : radAltOmegaLin q =
    2 * Real.sqrt 3 + Real.sqrt (2 / 3) * (q - 2 * Real.sqrt 2) := by rfl

theorem radAltOmegaLin_res : radAltOmegaLin (2 * Real.sqrt 2) = 2 * omegaShape := by
  simp [omegaShape_def]

theorem omegaRad_sq_sub_radAltOmegaLin_sq (q : ℝ) :
    omegaRad q ^ 2 - radAltOmegaLin q ^ 2 = (q - 2 * Real.sqrt 2) ^ 2 / 3 := by
  rw [omegaRad_sq, radAltOmegaLin_apply]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hprod : Real.sqrt 3 * Real.sqrt (2 / 3) = Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [show q ^ 2 + 4 = (2 * Real.sqrt 2 + (q - 2 * Real.sqrt 2)) ^ 2 + 4 by ring]
  linear_combination 4 * hs2 - 4 * hs3 - (q - 2 * Real.sqrt 2) ^ 2 * hs23 -
    4 * (q - 2 * Real.sqrt 2) * hprod

/-- Exact difference identity `ω_q - ω̃_q = (q - 2√2)^2 / (3 (ω_q + ω̃_q))` from `(A.33)`. -/
theorem omegaRad_sub_radAltOmegaLin_eq {q : ℝ} (hpos : omegaRad q + radAltOmegaLin q ≠ 0) :
    omegaRad q - radAltOmegaLin q =
      (q - 2 * Real.sqrt 2) ^ 2 / (3 * (omegaRad q + radAltOmegaLin q)) := by
  have hsq : (omegaRad q - radAltOmegaLin q) * (omegaRad q + radAltOmegaLin q) =
      (q - 2 * Real.sqrt 2) ^ 2 / 3 := by
    nlinarith [omegaRad_sq_sub_radAltOmegaLin_sq q]
  field_simp [hpos]; linarith

/-- Nonnegativity and sharp quadratic error bound `0 ≤ ω_q - ω̃_q ≤ 1/6 (q - 2√2)^2` on `q ≥ 0`. -/
theorem omegaRad_sub_radAltOmegaLin_nonneg_le {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ omegaRad q - radAltOmegaLin q ∧
      omegaRad q - radAltOmegaLin q ≤ (1 / 6) * (q - 2 * Real.sqrt 2) ^ 2 := by
  have hlin_pos : 0 < radAltOmegaLin q := by
    rw [radAltOmegaLin_apply]
    have hm : Real.sqrt 2 * Real.sqrt (2 / 3) < Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (2 / 3)]
  have hsum : 2 ≤ omegaRad q + radAltOmegaLin q := by linarith [two_le_omegaRad q]
  rw [omegaRad_sub_radAltOmegaLin_eq (by linarith)]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (q - 2 * Real.sqrt 2)]

private lemma sqrt_two_thirds_mul_three_sqrt_two :
    Real.sqrt (2 / 3) * (3 * Real.sqrt 2) = 2 * Real.sqrt 3 := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h23 : Real.sqrt (2 / 3) * Real.sqrt 2 = 2 / Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 / 3 : ℝ) * 2 = 2 ^ 2 / 3 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [show Real.sqrt (2 / 3) * (3 * Real.sqrt 2) = 3 * (Real.sqrt (2 / 3) * Real.sqrt 2) by ring,
    h23]
  field_simp [hs3]; rw [Real.sq_sqrt (by norm_num)]

/-- Global quadratic Taylor bound `|ω_q - ω̃_q| ≤ (q - 2√2)^2` for all `q : ℝ`. -/
theorem abs_omegaRad_sub_radAltOmegaLin_le (q : ℝ) :
    |omegaRad q - radAltOmegaLin q| ≤ (q - 2 * Real.sqrt 2) ^ 2 := by
  rcases le_or_gt (-Real.sqrt 2) q with hge | hlt
  · have hlin_nn : 0 ≤ radAltOmegaLin q := by
      rw [radAltOmegaLin_apply]
      nlinarith [Real.sqrt_nonneg (2 / 3), sqrt_two_thirds_mul_three_sqrt_two]
    have hsum : 2 ≤ omegaRad q + radAltOmegaLin q := by linarith [two_le_omegaRad q]
    rw [omegaRad_sub_radAltOmegaLin_eq (by linarith), abs_of_nonneg (by positivity),
      div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (q - 2 * Real.sqrt 2)]
  · set r : ℝ := 2 * Real.sqrt 2 - q
    have hr : 3 * Real.sqrt 2 < r := by dsimp only [r]; linarith
    have hr4 : 4 < r := by
      have h2 : (4 / 3 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      linarith
    have hw_le : omegaRad q ≤ r - 2 * Real.sqrt 2 + 2 := by
      have hw : omegaRad q ≤ |q| + 2 := by
        rw [omegaRad_apply, Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith [sq_abs q, abs_nonneg q]⟩
      have hq_neg : q < 0 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      rwa [abs_of_neg hq_neg, show -q = r - 2 * Real.sqrt 2 by dsimp only [r]; ring] at hw
    have h2_gt : (1 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have h23_lt : Real.sqrt (2 / 3) < 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.sqrt_nonneg (2 / 3)]
    have h3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hlin_neg : radAltOmegaLin q < 0 := by
      rw [radAltOmegaLin_apply, show q - 2 * Real.sqrt 2 = -r by dsimp only [r]; ring]
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 / 3),
        sqrt_two_thirds_mul_three_sqrt_two]
    have hlin_eq : |radAltOmegaLin q| = Real.sqrt (2 / 3) * r - 2 * Real.sqrt 3 := by
      rw [abs_of_neg hlin_neg, radAltOmegaLin_apply,
        show q - 2 * Real.sqrt 2 = -r by dsimp only [r]; ring]
      ring
    have htri : |omegaRad q - radAltOmegaLin q| ≤ omegaRad q + |radAltOmegaLin q| :=
      (abs_sub _ _).trans_eq (by rw [abs_of_pos (omegaRad_pos q)])
    have hbd : omegaRad q + |radAltOmegaLin q| ≤ 2 * r - 3 := by rw [hlin_eq]; nlinarith
    exact (htri.trans (hbd.trans (by nlinarith : 2 * r - 3 ≤ r ^ 2))).trans_eq
      (by dsimp only [r]; ring)

/-- Exact `(A.34)–(A.36)` algebraic combination of the `I₁` and `I₂` integrands for both the
true `+4 i ω_s^2` coefficient (`-8` overall) and the literal `-4 i ω_s^2` coefficient (`+8`). -/
theorem radAlt_pair_comb_eq (s R K q x : ℝ) (z : ℂ) :
    s * (4 * Complex.I * (omegaShape ^ 2 : ℂ) *
        (-(R : ℂ) * starRingEnd ℂ z * (K : ℂ) *
          Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) +
      4 * Complex.I * (omegaShape ^ 2 : ℂ) *
        ((R : ℂ) * z * (K : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))) =
      ((-8 * s * omegaShape ^ 2 * R *
        (z.re * (K * Real.sin (q * x)) + z.im * (K * Real.cos (q * x))) : ℝ) : ℂ) := by
  rw [show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -Complex.I * (q : ℂ) * (x : ℂ) = ((-(q * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
      Complex.im_ofNat, pow_two] <;>
    ring

end Papers.arxiv_2305_00497
