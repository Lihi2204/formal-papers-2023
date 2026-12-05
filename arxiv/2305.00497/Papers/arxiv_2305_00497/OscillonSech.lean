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

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2305_00497.Basic
public import Papers.arxiv_2305_00497.Spectrum

import PaperLib.Analysis.SpecialFunctions.SechPowerFourier
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Sech Oscillon Ansatz and Radiation Coupling Kernels

This module formalizes Section 6 Eqs. `(6.1)–(6.3)` and `(6.5)–(6.10)` of S. Navarro-Obregón,
L. M. Nieto, and J. M. Queiruga, *Inclusion of radiation in the CCM approach of the $\phi^4$ model*
(`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)):

- Single-mode sech oscillon ansatz `(6.1)`, field-theory Lagrangian reduction `(6.2)`,
  Euler–Lagrange equation, and verification of the `+` sign in `ω_o`.
- Radiating sech oscillon ansatz `(6.3)`, dispersion `w_{q, R}`, and exact coupling kernels
  `f₁, f₂, f₃, f₄, f₅, f₆` `(6.5)–(6.10)` via sech Fourier integrals, including vanishing of the
  `a^2 c_q` linear coupling and removable-singularity limits of `f₅` at `q + q' = 0`.

Eqs. `(6.4)` and `(6.11)–(6.16)` (effective radiating Lagrangian and Derrick width mode) are
formalized in `Papers.arxiv_2305_00497.OscillonDerrick`. All results are proved under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open Real (sech)
open scoped Topology

/-! ## Hyperbolic Secant Fourier and `η_q` Helpers -/

private lemma sinh_ne_zero_of_ne_zero {u : ℝ} (hu : u ≠ 0) : Real.sinh u ≠ 0 := by
  rcases lt_or_gt_of_ne hu with h | h
  · exact (Real.sinh_neg_iff.mpr h).ne
  · exact (Real.sinh_pos_iff.mpr h).ne'

private lemma radNorm_ne_zero (q : ℝ) : Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma radNorm_div (q : ℝ) :
    Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4) =
      (q ^ 2 + 1) / Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) := by
  rw [Real.sqrt_mul (by positivity)]
  have h1 : Real.sqrt (q ^ 2 + 1) ≠ 0 := by positivity
  field_simp [h1]; rw [Real.sq_sqrt (by positivity)]

theorem integrable_sech_pow {n : ℕ} (hn : 1 ≤ n) : Integrable (fun x : ℝ ↦ sech x ^ n) := by
  simpa [Real.sech_def] using Real.integrable_pow_mul_inv_cosh_pow 0 hn

private lemma integral_sq_sech_aux : ∫ x : ℝ, sech x ^ 2 = 2 := by
  simp_rw [Real.sech_def]; exact Real.integral_inv_cosh_sq

private lemma integral_sech_pow_four_aux : ∫ x : ℝ, sech x ^ 4 = 4 / 3 := by
  simp_rw [Real.sech_def]; exact Real.integral_inv_cosh_pow_four_eq

private lemma integrable_sech_pow_cexp {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    Integrable (fun x : ℝ ↦
      ((sech x ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  simpa [Real.sech_def] using Real.integrable_inv_cosh_pow_mul_cexp hn k

private lemma integrable_tanh_sech_pow_cexp {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    Integrable (fun x : ℝ ↦ (Real.tanh x : ℂ) * ((sech x ^ n : ℝ) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  simpa [Real.sech_def] using Real.integrable_tanh_mul_inv_cosh_pow_mul_cexp hn k

theorem integral_add3_real {f g h : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ x : ℝ, f x + g x + h x) = (∫ x : ℝ, f x) + (∫ x : ℝ, g x) + (∫ x : ℝ, h x) :=
  (integral_add (hf.add hg) hh).trans (congrArg (· + _) (integral_add hf hg))

private lemma integral_add5_complex {f₁ f₂ f₃ f₄ f₅ : ℝ → ℂ} (h₁ : Integrable f₁)
    (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) (h₅ : Integrable f₅) :
    (∫ x : ℝ, f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) =
      (∫ x, f₁ x) + (∫ x, f₂ x) + (∫ x, f₃ x) + (∫ x, f₄ x) + (∫ x, f₅ x) := by
  have h12 : Integrable (fun x ↦ f₁ x + f₂ x) := h₁.add h₂
  have h13 : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x) := h12.add h₃
  have h14 : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x) := h13.add h₄
  rw [integral_add h14 h₅, integral_add h13 h₄, integral_add h12 h₃, integral_add h₁ h₂]

private lemma c_mul_eq (a₁ b₁ a₂ b₂ : ℝ) :
    ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) =
      ((a₁ * a₂ - b₁ * b₂ : ℝ) : ℂ) + Complex.I * ((a₁ * b₂ + b₁ * a₂ : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

private lemma c_inv_mul_combo (n r a b : ℝ) (e : ℂ) :
    (n : ℂ) * ((r : ℂ)⁻¹ * ((a : ℂ) + Complex.I * (b : ℂ)) * e) =
      (r : ℂ)⁻¹ * ((((n * a : ℝ) : ℂ) + Complex.I * ((n * b : ℝ) : ℂ)) * e) := by
  push_cast; ring

private lemma I_mul_I_real_pair (x y : ℝ) :
    (Complex.I * (x : ℂ)) * (Complex.I * (y : ℂ)) = ((-x * y : ℝ) : ℂ) := by
  calc (Complex.I * (x : ℂ)) * (Complex.I * (y : ℂ))
      = Complex.I * Complex.I * ((x : ℂ) * (y : ℂ)) := by ring
    _ = (-1) * ((x : ℂ) * (y : ℂ)) := by rw [Complex.I_mul_I]
    _ = _ := by push_cast; ring

private lemma integral_sech_pow_re {m : ℕ} (hm : 1 ≤ m) :
    (∫ x : ℝ, ((Real.cosh x)⁻¹ ^ m : ℂ)).re = ∫ x : ℝ, sech x ^ m := by
  have hint : Integrable (fun x : ℝ ↦ ((Real.cosh x)⁻¹ ^ m : ℂ)) := by
    simpa using Real.integrable_inv_cosh_pow_mul_cexp hm 0
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hr : ((Real.cosh x)⁻¹ ^ m : ℂ) = (((Real.cosh x)⁻¹ ^ m : ℝ) : ℂ) := by push_cast; rfl
  dsimp only; rw [Complex.reCLM_apply, Real.sech_def, hr, Complex.ofReal_re]

theorem integral_sech_cube_oscillon : ∫ x : ℝ, sech x ^ 3 = Real.pi / 2 := by
  have h := congrArg Complex.re (Real.integral_inv_cosh_cube_mul_cexp 0)
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.ofReal_re] at h
  rw [integral_sech_pow_re (by decide : 1 ≤ 3)] at h
  simpa using h

theorem integral_sech_pow_six : ∫ x : ℝ, sech x ^ 6 = 16 / 15 := by
  have hrec := congrArg Complex.re
    (Real.integral_inv_cosh_pow_add_two_mul_cexp (n := 4) (by decide) 0)
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hrec
  rw [integral_sech_pow_re (by decide : 1 ≤ 6), integral_sech_pow_re (by decide : 1 ≤ 4),
    integral_sech_pow_four_aux] at hrec
  norm_num at hrec ⊢; exact hrec

private lemma integral_sech135_combo_cexp (k a₁ a₃ a₅ b₁ b₃ : ℝ) :
    (∫ x : ℝ, (((a₁ * sech x + a₃ * sech x ^ 3 + a₅ * sech x ^ 5 : ℝ) : ℂ) +
        Complex.I * ((b₁ * Real.tanh x * sech x + b₃ * Real.tanh x * sech x ^ 3 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      (((a₁ + a₃ * ((k ^ 2 + 1) / 2) + a₅ * ((k ^ 2 + 1) * (k ^ 2 + 9) / 24) -
          b₁ * k - b₃ * (k * (k ^ 2 + 1) / 6)) *
          (Real.pi / Real.cosh (Real.pi * k / 2)) : ℝ) : ℂ) := by
  let c₀ : ℝ := Real.pi / Real.cosh (Real.pi * k / 2)
  let h : ℕ → ℝ → ℂ := fun n x ↦
    ((sech x ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  let t : ℕ → ℝ → ℂ := fun n x ↦
    (Real.tanh x : ℂ) * ((sech x ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  have I1 : ∫ x, h 1 x = (c₀ : ℂ) := by
    simpa [h, c₀, Real.sech_def, pow_one] using Real.integral_inv_cosh_mul_cexp k
  have I3 : ∫ x, h 3 x = (((k ^ 2 + 1) / 2 : ℝ) : ℂ) * (c₀ : ℂ) := by
    rw [show ∫ x, h 3 x = ((Real.pi * (k ^ 2 + 1) / (2 * Real.cosh (Real.pi * k / 2)) : ℝ) : ℂ)
      by simpa [h, Real.sech_def] using Real.integral_inv_cosh_cube_mul_cexp k]
    exact_mod_cast (by dsimp only [c₀]; ring :
      Real.pi * (k ^ 2 + 1) / (2 * Real.cosh (Real.pi * k / 2)) = ((k ^ 2 + 1) / 2) * c₀)
  have I5 : ∫ x, h 5 x = (((k ^ 2 + 1) * (k ^ 2 + 9) / 24 : ℝ) : ℂ) * (c₀ : ℂ) := by
    rw [show ∫ x, h 5 x = ((Real.pi * (k ^ 2 + 1) * (k ^ 2 + 9) /
        (24 * Real.cosh (Real.pi * k / 2)) : ℝ) : ℂ) by
      simpa [h, Real.sech_def] using Real.integral_inv_cosh_pow_five_mul_cexp k]
    exact_mod_cast (by dsimp only [c₀]; ring :
      Real.pi * (k ^ 2 + 1) * (k ^ 2 + 9) / (24 * Real.cosh (Real.pi * k / 2)) =
        ((k ^ 2 + 1) * (k ^ 2 + 9) / 24) * c₀)
  have It1 : ∫ x, t 1 x = (Complex.I * (k : ℂ)) * (c₀ : ℂ) := by
    rw [show ∫ x, t 1 x = (Complex.I * (k : ℂ) / (1 : ℕ)) * ∫ x, h 1 x by
      simpa [t, h, Real.sech_def, pow_one] using
        Real.integral_tanh_mul_inv_cosh_pow_mul_cexp (n := 1) le_rfl k, I1]; simp
  have It3 : ∫ x, t 3 x = (Complex.I * ((k * ((k ^ 2 + 1) / 2) / 3 : ℝ) : ℂ)) * (c₀ : ℂ) := by
    rw [show ∫ x, t 3 x = (Complex.I * (k : ℂ) / 3) * ∫ x, h 3 x by
      simpa [t, h, Real.sech_def] using
        Real.integral_tanh_mul_inv_cosh_pow_mul_cexp (n := 3) (by decide) k, I3]
    push_cast; ring
  rw [show (fun x ↦ (((a₁ * sech x + a₃ * sech x ^ 3 + a₅ * sech x ^ 5 : ℝ) : ℂ) +
        Complex.I * ((b₁ * Real.tanh x * sech x + b₃ * Real.tanh x * sech x ^ 3 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      fun x ↦ (a₁ : ℂ) * h 1 x + (a₃ : ℂ) * h 3 x + (a₅ : ℂ) * h 5 x +
        (Complex.I * (b₁ : ℂ)) * t 1 x + (Complex.I * (b₃ : ℂ)) * t 3 x by
    ext x; simp only [h, t, pow_one, Complex.ofReal_add, Complex.ofReal_mul]; ring,
    integral_add5_complex ((integrable_sech_pow_cexp le_rfl k).const_mul _)
      ((integrable_sech_pow_cexp (by decide) k).const_mul _)
      ((integrable_sech_pow_cexp (by decide) k).const_mul _)
      ((integrable_tanh_sech_pow_cexp le_rfl k).const_mul _)
      ((integrable_tanh_sech_pow_cexp (by decide) k).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, I1, I3, I5, It1, It3,
    ← mul_assoc (Complex.I * (b₁ : ℂ)), I_mul_I_real_pair b₁ k,
    ← mul_assoc (Complex.I * (b₃ : ℂ)), I_mul_I_real_pair b₃]
  dsimp only [c₀]; push_cast; ring

private lemma integral_sech246_combo_cexp {k : ℝ} (hk : k ≠ 0) (a₂ a₄ a₆ b₂ b₄ : ℝ) :
    (∫ x : ℝ, (((a₂ * sech x ^ 2 + a₄ * sech x ^ 4 + a₆ * sech x ^ 6 : ℝ) : ℂ) +
        Complex.I * ((b₂ * Real.tanh x * sech x ^ 2 +
          b₄ * Real.tanh x * sech x ^ 4 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      (((a₂ + a₄ * ((k ^ 2 + 4) / 6) + a₆ * ((k ^ 2 + 4) * (k ^ 2 + 16) / 120) -
          b₂ * (k / 2) - b₄ * (k * (k ^ 2 + 4) / 24)) *
          (Real.pi * k / Real.sinh (Real.pi * k / 2)) : ℝ) : ℂ) := by
  let s₀ : ℝ := Real.pi * k / Real.sinh (Real.pi * k / 2)
  let h : ℕ → ℝ → ℂ := fun n x ↦
    ((sech x ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  let t : ℕ → ℝ → ℂ := fun n x ↦
    (Real.tanh x : ℂ) * ((sech x ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  have I2 : ∫ x, h 2 x = (s₀ : ℂ) := by
    simpa [h, s₀, Real.sech_def] using Real.integral_inv_cosh_sq_mul_cexp hk
  have I4 : ∫ x, h 4 x = (((k ^ 2 + 4) / 6 : ℝ) : ℂ) * (s₀ : ℂ) := by
    rw [show ∫ x, h 4 x =
        ((Real.pi * k * (k ^ 2 + 4) / (6 * Real.sinh (Real.pi * k / 2)) : ℝ) : ℂ) by
      simpa [h, Real.sech_def] using Real.integral_inv_cosh_pow_four_mul_cexp hk]
    exact_mod_cast (by dsimp only [s₀]; ring :
      Real.pi * k * (k ^ 2 + 4) / (6 * Real.sinh (Real.pi * k / 2)) = ((k ^ 2 + 4) / 6) * s₀)
  have I6 : ∫ x, h 6 x = (((k ^ 2 + 4) * (k ^ 2 + 16) / 120 : ℝ) : ℂ) * (s₀ : ℂ) := by
    rw [show ∫ x, h 6 x = ((Real.pi * k * (k ^ 2 + 4) * (k ^ 2 + 16) /
        (120 * Real.sinh (Real.pi * k / 2)) : ℝ) : ℂ) by
      simpa [h, Real.sech_def] using Real.integral_inv_cosh_pow_six_mul_cexp hk]
    exact_mod_cast (by dsimp only [s₀]; ring :
      Real.pi * k * (k ^ 2 + 4) * (k ^ 2 + 16) / (120 * Real.sinh (Real.pi * k / 2)) =
        ((k ^ 2 + 4) * (k ^ 2 + 16) / 120) * s₀)
  have It2 : ∫ x, t 2 x = (Complex.I * ((k / 2 : ℝ) : ℂ)) * (s₀ : ℂ) := by
    rw [show ∫ x, t 2 x = (Complex.I * (k : ℂ) / 2) * ∫ x, h 2 x by
      simpa [t, h, Real.sech_def] using
        Real.integral_tanh_mul_inv_cosh_pow_mul_cexp (n := 2) (by decide) k, I2]
    push_cast; ring
  have It4 : ∫ x, t 4 x = (Complex.I * ((k * ((k ^ 2 + 4) / 6) / 4 : ℝ) : ℂ)) * (s₀ : ℂ) := by
    rw [show ∫ x, t 4 x = (Complex.I * (k : ℂ) / 4) * ∫ x, h 4 x by
      simpa [t, h, Real.sech_def] using
        Real.integral_tanh_mul_inv_cosh_pow_mul_cexp (n := 4) (by decide) k, I4]
    push_cast; ring
  rw [show (fun x ↦ (((a₂ * sech x ^ 2 + a₄ * sech x ^ 4 + a₆ * sech x ^ 6 : ℝ) : ℂ) +
        Complex.I * ((b₂ * Real.tanh x * sech x ^ 2 +
          b₄ * Real.tanh x * sech x ^ 4 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      fun x ↦ (a₂ : ℂ) * h 2 x + (a₄ : ℂ) * h 4 x + (a₆ : ℂ) * h 6 x +
        (Complex.I * (b₂ : ℂ)) * t 2 x + (Complex.I * (b₄ : ℂ)) * t 4 x by
    ext x; simp only [h, t, Complex.ofReal_add, Complex.ofReal_mul]; ring,
    integral_add5_complex ((integrable_sech_pow_cexp (by decide) k).const_mul _)
      ((integrable_sech_pow_cexp (by decide) k).const_mul _)
      ((integrable_sech_pow_cexp (by decide) k).const_mul _)
      ((integrable_tanh_sech_pow_cexp (by decide) k).const_mul _)
      ((integrable_tanh_sech_pow_cexp (by decide) k).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, I2, I4, I6, It2, It4,
    ← mul_assoc (Complex.I * (b₂ : ℂ)), I_mul_I_real_pair b₂,
    ← mul_assoc (Complex.I * (b₄ : ℂ)), I_mul_I_real_pair b₄]
  dsimp only [s₀]; push_cast; ring

private lemma etaRad_decomp (q x : ℝ) :
    etaRad q x = (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)⁻¹ *
      (((2 - q ^ 2 - 3 * sech x ^ 2 : ℝ) : ℂ) +
        Complex.I * ((-3 * q * Real.tanh x : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
  rw [etaRad_apply, show 3 * Real.tanh x ^ 2 - q ^ 2 - 1 = 2 - q ^ 2 - 3 * sech x ^ 2 by
    linarith [Real.tanh_sq_add_sech_sq x], div_eq_inv_mul]
  push_cast; ring

private lemma hasDerivAt_etaRad (q x : ℝ) :
    HasDerivAt (etaRad q) ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)⁻¹ *
      (((3 * q ^ 2 * Real.tanh x + 6 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ) +
        Complex.I * ((q * (2 - q ^ 2 - 6 * sech x ^ 2) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) x := by
  rw [show etaRad q = fun y ↦ (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)⁻¹ *
      ((((2 - q ^ 2 - 3 * sech y ^ 2 : ℝ) : ℂ) +
        Complex.I * ((-3 * q * Real.tanh y : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))) from funext fun y ↦ by
    rw [etaRad_decomp q y, mul_assoc]]
  have ht : HasDerivAt (fun y : ℝ ↦ (Real.tanh y : ℂ)) ((sech x ^ 2 : ℝ) : ℂ) x :=
    (Real.hasDerivAt_tanh_sech_sq x).ofReal_comp
  have hs2 : HasDerivAt (fun y : ℝ ↦ ((2 - q ^ 2 - 3 * sech y ^ 2 : ℝ) : ℂ))
      (((6 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ)) x :=
    (((hasDerivAt_const x (2 - q ^ 2)).sub
      (((Real.hasDerivAt_sech x).pow 2).const_mul 3)).congr_deriv (by ring)).ofReal_comp
  have hIm : HasDerivAt (fun y : ℝ ↦ ((-3 * q * Real.tanh y : ℝ) : ℂ))
      ((-3 * q * sech x ^ 2 : ℝ) : ℂ) x := by
    simpa [Complex.ofReal_mul] using ht.const_mul (-3 * q : ℂ)
  have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)))
      (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) x := by
    simpa [mul_comm] using (((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (q : ℂ))).cexp
  refine (((hs2.add (hIm.const_mul Complex.I)).mul he).const_mul _).congr_deriv ?_
  have ht2 : Real.tanh x ^ 2 = 1 - sech x ^ 2 := by linarith [Real.tanh_sq_add_sech_sq x]
  have hmul : (((2 - q ^ 2 - 3 * sech x ^ 2 : ℝ) : ℂ) +
        Complex.I * ((-3 * q * Real.tanh x : ℝ) : ℂ)) * (Complex.I * (q : ℂ)) =
      ((3 * q ^ 2 * Real.tanh x : ℝ) : ℂ) +
        Complex.I * ((q * (2 - q ^ 2 - 3 * sech x ^ 2) : ℝ) : ℂ) := by
    rw [show Complex.I * (q : ℂ) = ((0 : ℝ) : ℂ) + Complex.I * (q : ℂ) by simp, c_mul_eq]
    congr 1
    · congr 1; ring
    · congr 2; ring
  dsimp only [Pi.add_apply]
  rw [show (((6 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ) +
      Complex.I * ((-3 * q * sech x ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) +
      (((2 - q ^ 2 - 3 * sech x ^ 2 : ℝ) : ℂ) + Complex.I * ((-3 * q * Real.tanh x : ℝ) : ℂ)) *
        (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
      ((((6 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ) + Complex.I * ((-3 * q * sech x ^ 2 : ℝ) : ℂ)) +
      (((2 - q ^ 2 - 3 * sech x ^ 2 : ℝ) : ℂ) + Complex.I * ((-3 * q * Real.tanh x : ℝ) : ℂ)) *
        (Complex.I * (q : ℂ))) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) by ring, hmul]
  push_cast; ring

theorem deriv_etaRad_eq (q x : ℝ) :
    deriv (etaRad q) x = (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)⁻¹ *
      (((3 * q ^ 2 * Real.tanh x + 6 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ) +
        Complex.I * ((q * (2 - q ^ 2 - 6 * sech x ^ 2) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := (hasDerivAt_etaRad q x).deriv

theorem contDiff_one_etaRad (q : ℝ) : ContDiff ℝ 1 (etaRad q) := by
  rw [etaRad_def]
  exact (((Complex.ofRealCLM.contDiff.comp (((contDiff_const.mul (Real.contDiff_tanh.pow 2)).sub
    contDiff_const).sub contDiff_const)).sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    Real.contDiff_tanh))).div_const _).mul (Complex.contDiff_exp.comp (contDiff_const.mul
    Complex.ofRealCLM.contDiff))

private lemma etaRad_mul_etaRad_eq (q q' u : ℝ) :
    etaRad q u * etaRad q' u =
      ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) *
        Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) : ℂ)⁻¹ *
        (((((2 - q ^ 2) * (2 - q' ^ 2) - 9 * q * q') +
            (9 * q * q' - 3 * (2 - q ^ 2) - 3 * (2 - q' ^ 2)) * sech u ^ 2 +
            9 * sech u ^ 4 : ℝ) : ℂ) +
          Complex.I * (((-3 * (q * (2 - q' ^ 2) + q' * (2 - q ^ 2)) * Real.tanh u +
            9 * (q + q') * Real.tanh u * sech u ^ 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((q + q' : ℝ) : ℂ) * (u : ℂ)) := by
  rw [etaRad_decomp q u, etaRad_decomp q' u]
  have hexp : Complex.exp (Complex.I * (q : ℂ) * (u : ℂ)) *
      Complex.exp (Complex.I * (q' : ℂ) * (u : ℂ)) =
      Complex.exp (Complex.I * ((q + q' : ℝ) : ℂ) * (u : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have ht2 : Real.tanh u ^ 2 = 1 - sech u ^ 2 := by linarith [Real.tanh_sq_add_sech_sq u]
  calc _ = ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) *
        Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) : ℂ)⁻¹ *
      ((((2 - q ^ 2 - 3 * sech u ^ 2 : ℝ) : ℂ) +
        Complex.I * ((-3 * q * Real.tanh u : ℝ) : ℂ)) *
       (((2 - q' ^ 2 - 3 * sech u ^ 2 : ℝ) : ℂ) +
        Complex.I * ((-3 * q' * Real.tanh u : ℝ) : ℂ))) *
      (Complex.exp (Complex.I * (q : ℂ) * (u : ℂ)) *
        Complex.exp (Complex.I * (q' : ℂ) * (u : ℂ))) := by
        simp only [Complex.ofReal_mul, mul_inv]; ring
    _ = _ := by
        rw [hexp, c_mul_eq]; congr 2; congr 1
        · congr 1; rw [show (-3 * q * Real.tanh u) * (-3 * q' * Real.tanh u) =
            9 * q * q' * Real.tanh u ^ 2 by ring, ht2]; ring
        · congr 2; ring

/-! ## Section 1: Single-Mode Sech Oscillon Ansatz `(6.1)–(6.2)` -/

/-- Single-mode sech oscillon ansatz `(6.1)`:
`Φ_o(x; a) = -1 + a sech(x / R)`. -/
noncomputable def sechOscillonAnsatz (a R x : ℝ) : ℝ := -1 + a * sech (x / R)

theorem sechOscillonAnsatz_def :
    sechOscillonAnsatz = fun a R x ↦ -1 + a * sech (x / R) := by rfl

@[simp] theorem sechOscillonAnsatz_apply (a R x : ℝ) :
    sechOscillonAnsatz a R x = -1 + a * sech (x / R) := by rfl

/-- Oscillon small-amplitude oscillation frequency `ω_o = √((1/3)(12 + 1/R^2))`. -/
noncomputable def sechOscillonFreq (R : ℝ) : ℝ := Real.sqrt (1 / 3 * (12 + 1 / R ^ 2))

theorem sechOscillonFreq_def :
    sechOscillonFreq = fun R ↦ Real.sqrt (1 / 3 * (12 + 1 / R ^ 2)) := by rfl

@[simp] theorem sechOscillonFreq_apply (R : ℝ) :
    sechOscillonFreq R = Real.sqrt (1 / 3 * (12 + 1 / R ^ 2)) := by rfl

theorem sechOscillonFreq_sq {R : ℝ} (hR : R ≠ 0) :
    sechOscillonFreq R ^ 2 = 1 / 3 * (12 + 1 / R ^ 2) := by
  have hpos : 0 < 1 / 3 * (12 + 1 / R ^ 2) := by
    have : 0 < 1 / R ^ 2 := div_pos zero_lt_one (sq_pos_of_ne_zero hR)
    linarith
  rw [sechOscillonFreq_apply, Real.sq_sqrt hpos.le]

/-- For every `R ≠ 0`, the small-amplitude oscillon frequency satisfies `ω_o > 2`. -/
theorem two_lt_sechOscillonFreq {R : ℝ} (hR : R ≠ 0) : 2 < sechOscillonFreq R := by
  rw [sechOscillonFreq_apply, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [div_pos zero_lt_one (sq_pos_of_ne_zero hR)])

theorem two_le_sechOscillonFreq {R : ℝ} (hR : R ≠ 0) : 2 ≤ sechOscillonFreq R :=
  (two_lt_sechOscillonFreq hR).le

theorem sechOscillonFreq_pos {R : ℝ} (hR : R ≠ 0) : 0 < sechOscillonFreq R :=
  (by norm_num : (0 : ℝ) < 2).trans (two_lt_sechOscillonFreq hR)

/-- Literal prose frequency `√((1/3)(12 - 1/R^2))` printed in Section 6. -/
noncomputable def sechOscillonFreqLiteral (R : ℝ) : ℝ := Real.sqrt (1 / 3 * (12 - 1 / R ^ 2))

theorem sechOscillonFreqLiteral_def :
    sechOscillonFreqLiteral = fun R ↦ Real.sqrt (1 / 3 * (12 - 1 / R ^ 2)) := by rfl

@[simp] theorem sechOscillonFreqLiteral_apply (R : ℝ) :
    sechOscillonFreqLiteral R = Real.sqrt (1 / 3 * (12 - 1 / R ^ 2)) := by rfl

/-- Counterexample showing the literal prose formula differs from the true frequency whenever
`R ≠ 0`. -/
theorem sechOscillonFreqLiteral_ne_sechOscillonFreq {R : ℝ} (hR : R ≠ 0) :
    sechOscillonFreqLiteral R ≠ sechOscillonFreq R := by
  intro heq; have hsq := congrArg (· ^ 2) heq
  rw [sechOscillonFreq_sq hR, sechOscillonFreqLiteral_apply] at hsq
  have hpos : 0 < 1 / R ^ 2 := div_pos zero_lt_one (sq_pos_of_ne_zero hR)
  rcases le_or_gt (1 / 3 * (12 - 1 / R ^ 2)) 0 with hle | hgt
  · rw [Real.sqrt_eq_zero_of_nonpos hle, sq, zero_mul] at hsq; linarith
  · rw [Real.sq_sqrt hgt.le] at hsq; linarith

/-- At `R = 1`, the literal prose formula falls strictly below the continuum threshold `2`. -/
theorem sechOscillonFreqLiteral_one_lt_two : sechOscillonFreqLiteral 1 < 2 := by
  rw [sechOscillonFreqLiteral_apply, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Single-mode sech oscillon effective Lagrangian `(6.2)`. -/
noncomputable def sechOscillonLagrangian (R a aDot : ℝ) : ℝ :=
  R * (aDot ^ 2 - 1 / 3 * (12 + 1 / R ^ 2) * a ^ 2 + Real.pi * a ^ 3 - 2 / 3 * a ^ 4)

theorem sechOscillonLagrangian_def : sechOscillonLagrangian = fun R a aDot ↦
    R * (aDot ^ 2 - 1 / 3 * (12 + 1 / R ^ 2) * a ^ 2 + Real.pi * a ^ 3 - 2 / 3 * a ^ 4) := by
  rfl

@[simp] theorem sechOscillonLagrangian_apply (R a aDot : ℝ) : sechOscillonLagrangian R a aDot =
    R * (aDot ^ 2 - 1 / 3 * (12 + 1 / R ^ 2) * a ^ 2 + Real.pi * a ^ 3 - 2 / 3 * a ^ 4) := by
  rfl

theorem sechOscillonLagrangian_eq_freq {R : ℝ} (hR : R ≠ 0) (a aDot : ℝ) :
    sechOscillonLagrangian R a aDot =
      R * (aDot ^ 2 - sechOscillonFreq R ^ 2 * a ^ 2 + Real.pi * a ^ 3 - 2 / 3 * a ^ 4) := by
  rw [sechOscillonLagrangian_apply, sechOscillonFreq_sq hR]

theorem hasDerivAt_sechOscillonAnsatz_space (a : ℝ) {R : ℝ} (_hR : R ≠ 0) (x : ℝ) :
    HasDerivAt (sechOscillonAnsatz a R) (-(a / R) * Real.tanh (x / R) * sech (x / R)) x := by
  rw [sechOscillonAnsatz_def]
  have hs := (Real.hasDerivAt_sech (x / R)).comp x (by simpa using (hasDerivAt_id x).div_const R)
  exact ((hasDerivAt_const x (-1 : ℝ)).add (hs.const_mul a)).congr_deriv (by ring)

theorem hasDerivAt_sechOscillonAnsatz_time {a : ℝ → ℝ} {R : ℝ} (_hR : R ≠ 0) (x : ℝ) {t : ℝ}
    (ha : DifferentiableAt ℝ a t) :
    HasDerivAt (fun s : ℝ ↦ sechOscillonAnsatz (a s) R x) (deriv a t * sech (x / R)) t := by
  rw [sechOscillonAnsatz_def]
  exact ((hasDerivAt_const t (-1 : ℝ)).add (ha.hasDerivAt.mul_const (sech (x / R)))).congr_deriv
    (by ring)

/-- Exact field-theory reduction `(6.2)`. -/
theorem integral_phi4LagrangianDensity_sechOscillonAnsatz {R : ℝ} (hR : 0 < R)
    {a : ℝ → ℝ} {t : ℝ} (ha : DifferentiableAt ℝ a t) :
    (∫ x : ℝ, phi4LagrangianDensity (fun y s ↦ sechOscillonAnsatz (a s) R y) x t) =
      sechOscillonLagrangian R (a t) (deriv a t) := by
  let c₂ : ℝ := 1 / 2 * deriv a t ^ 2 - 1 / 2 * (a t / R) ^ 2 - 2 * a t ^ 2
  let c₃ : ℝ := 2 * a t ^ 3
  let c₄ : ℝ := 1 / 2 * (a t / R) ^ 2 - 1 / 2 * a t ^ 4
  have hpt : (fun x : ℝ ↦ phi4LagrangianDensity (fun y s ↦ sechOscillonAnsatz (a s) R y) x t) =
      fun x : ℝ ↦ c₂ * sech (x / R) ^ 2 + c₃ * sech (x / R) ^ 3 + c₄ * sech (x / R) ^ 4 := by
    ext x
    rw [phi4LagrangianDensity_apply, (hasDerivAt_sechOscillonAnsatz_time hR.ne' x ha).deriv,
      (hasDerivAt_sechOscillonAnsatz_space (a t) hR.ne' x).deriv, sechOscillonAnsatz_apply]
    have ht2 : Real.tanh (x / R) ^ 2 = 1 - sech (x / R) ^ 2 := by
      linarith [Real.tanh_sq_add_sech_sq (x / R)]
    dsimp only [c₂, c₃, c₄]
    calc 1 / 2 * (deriv a t * sech (x / R)) ^ 2 -
          1 / 2 * (-(a t / R) * Real.tanh (x / R) * sech (x / R)) ^ 2 -
          1 / 2 * ((-1 + a t * sech (x / R)) ^ 2 - 1) ^ 2
        = 1 / 2 * deriv a t ^ 2 * sech (x / R) ^ 2 -
            1 / 2 * (a t / R) ^ 2 * Real.tanh (x / R) ^ 2 * sech (x / R) ^ 2 -
            1 / 2 * ((-1 + a t * sech (x / R)) ^ 2 - 1) ^ 2 := by ring
      _ = _ := by rw [ht2]; ring
  have hcomp : ∀ n : ℕ, 1 ≤ n →
      (∫ x : ℝ, sech (x / R) ^ n) = R * ∫ u : ℝ, sech u ^ n := fun n _ ↦ by
    simpa [smul_eq_mul, abs_of_pos hR] using
      MeasureTheory.Measure.integral_comp_div (fun u : ℝ ↦ sech u ^ n) R
  have hi : ∀ n : ℕ, 1 ≤ n → Integrable (fun x : ℝ ↦ sech (x / R) ^ n) := fun n hn ↦ by
    simpa [div_eq_mul_inv] using (integrable_sech_pow hn).comp_div hR.ne'
  rw [hpt, integral_add3_real ((hi 2 (by decide)).const_mul c₂) ((hi 3 (by decide)).const_mul c₃)
      ((hi 4 (by decide)).const_mul c₄),
    integral_const_mul, integral_const_mul, integral_const_mul, hcomp 2 (by decide),
    hcomp 3 (by decide), hcomp 4 (by decide), integral_sq_sech_aux, integral_sech_cube_oscillon,
    integral_sech_pow_four_aux, sechOscillonLagrangian_apply]
  dsimp only [c₂, c₃, c₄]; field_simp [hR.ne']; ring

/-- Euler–Lagrange residual `a'' + (1/3)(12 + 1/R^2) a - (3π/2) a^2 + (4/3) a^3` of `(6.2)`. -/
noncomputable def sechOscillonEq (R a aDdot : ℝ) : ℝ :=
  aDdot + 1 / 3 * (12 + 1 / R ^ 2) * a - 3 / 2 * Real.pi * a ^ 2 + 4 / 3 * a ^ 3

theorem sechOscillonEq_def : sechOscillonEq = fun R a aDdot ↦
    aDdot + 1 / 3 * (12 + 1 / R ^ 2) * a - 3 / 2 * Real.pi * a ^ 2 + 4 / 3 * a ^ 3 := by rfl

@[simp] theorem sechOscillonEq_apply (R a aDdot : ℝ) : sechOscillonEq R a aDdot =
    aDdot + 1 / 3 * (12 + 1 / R ^ 2) * a - 3 / 2 * Real.pi * a ^ 2 + 4 / 3 * a ^ 3 := by rfl

theorem eulerLagrange1D_sechOscillonLagrangian {R : ℝ} (_hR : R ≠ 0) {a : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 2 a t) :
    TauCeti.eulerLagrange1D (fun (v, q, _) ↦ sechOscillonLagrangian R q v) a t =
      2 * R * sechOscillonEq R (a t) (deriv (deriv a) t) := by
  have hm_fun : TauCeti.lagrangianMomentum (fun (v, q, _) ↦ sechOscillonLagrangian R q v) a =
      fun s ↦ 2 * R * deriv a s := by
    ext s; rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    exact (((((hasDerivAt_pow 2 (deriv a s)).sub_const _).add_const _).sub_const _).const_mul
      R).congr_deriv (by ring) |>.deriv
  have hm_d : HasDerivAt
      (TauCeti.lagrangianMomentum (fun (v, q, _) ↦ sechOscillonLagrangian R q v) a)
      (2 * R * deriv (deriv a) t) t := by
    rw [hm_fun]
    exact ((ha.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt.const_mul
      (2 * R)
  have hpos : HasDerivAt (fun q : ℝ ↦ sechOscillonLagrangian R q (deriv a t))
      (R * (-2 / 3 * (12 + 1 / R ^ 2) * a t + 3 * Real.pi * a t ^ 2 - 8 / 3 * a t ^ 3))
      (a t) := by
    simp_rw [sechOscillonLagrangian_apply]
    refine ((((((hasDerivAt_const (a t) _).sub
      ((hasDerivAt_pow 2 (a t)).const_mul (1 / 3 * (12 + 1 / R ^ 2)))).add
      ((hasDerivAt_pow 3 (a t)).const_mul Real.pi)).sub
      ((hasDerivAt_pow 4 (a t)).const_mul (2 / 3))).const_mul R)).congr_deriv (by ring)
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def, hm_d.deriv, hpos.deriv,
    sechOscillonEq_apply]; ring

theorem eulerLagrange1D_sechOscillonLagrangian_eq_zero_iff {R : ℝ} (hR : R ≠ 0)
    {a : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 2 a t) :
    TauCeti.eulerLagrange1D (fun (v, q, _) ↦ sechOscillonLagrangian R q v) a t = 0 ↔
      sechOscillonEq R (a t) (deriv (deriv a) t) = 0 := by
  rw [eulerLagrange1D_sechOscillonLagrangian hR ha, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (mul_ne_zero two_ne_zero hR), fun h ↦ Or.inr h⟩

/-! ## Section 2: Radiating Sech Oscillon Ansatz and Coupling Kernels `(6.3), (6.5)–(6.10)` -/

/-- Radiating sech oscillon ansatz `(6.3)`. -/
noncomputable def sechOscillonRadAnsatz (R : ℝ) (a : ℝ → ℝ) (c_rad : ℝ → ℝ → ℂ)
    (x t : ℝ) : ℂ :=
  ((-1 + a t * sech (x / R) : ℝ) : ℂ) + ∫ q : ℝ, c_rad t q * etaRad q (x / R)

theorem sechOscillonRadAnsatz_def : sechOscillonRadAnsatz = fun R a c_rad x t ↦
    ((-1 + a t * sech (x / R) : ℝ) : ℂ) + ∫ q : ℝ, c_rad t q * etaRad q (x / R) := by rfl

@[simp] theorem sechOscillonRadAnsatz_apply (R : ℝ) (a : ℝ → ℝ) (c_rad : ℝ → ℝ → ℂ)
    (x t : ℝ) : sechOscillonRadAnsatz R a c_rad x t =
    ((-1 + a t * sech (x / R) : ℝ) : ℂ) + ∫ q : ℝ, c_rad t q * etaRad q (x / R) := by rfl

theorem sechOscillonRadAnsatz_eq_radiationField (R : ℝ) (a : ℝ → ℝ) (c_rad : ℝ → ℝ → ℂ)
    (x t : ℝ) : sechOscillonRadAnsatz R a c_rad x t =
    (sechOscillonAnsatz (a t) R x : ℂ) + radiationField (c_rad t) (x / R) := by
  rw [sechOscillonRadAnsatz_apply, sechOscillonAnsatz_apply, radiationField_apply]

/-- Reality of `(6.3)` under Hermitian symmetry `c_rad t (-q) = conj(c_rad t q)`. -/
theorem im_sechOscillonRadAnsatz_eq_zero {R : ℝ} {a : ℝ → ℝ} {c_rad : ℝ → ℝ → ℂ} {x t : ℝ}
    (hconj : ∀ q : ℝ, c_rad t (-q) = starRingEnd ℂ (c_rad t q)) :
    (sechOscillonRadAnsatz R a c_rad x t).im = 0 := by
  rw [sechOscillonRadAnsatz_eq_radiationField, Complex.add_im, Complex.ofReal_im, zero_add,
    radiationField_im_eq_zero hconj (x / R)]

/-- Scaled continuum dispersion relation `w_{q, R} = √((q / R)^2 + 4)` in `(6.4)`. -/
noncomputable def omegaRadScaled (R q : ℝ) : ℝ := Real.sqrt ((q / R) ^ 2 + 4)

theorem omegaRadScaled_def : omegaRadScaled = fun R q ↦ Real.sqrt ((q / R) ^ 2 + 4) := by rfl

@[simp] theorem omegaRadScaled_apply (R q : ℝ) :
    omegaRadScaled R q = Real.sqrt ((q / R) ^ 2 + 4) := by rfl

theorem omegaRadScaled_sq (R q : ℝ) : omegaRadScaled R q ^ 2 = (q / R) ^ 2 + 4 :=
  Real.sq_sqrt (by positivity)

theorem two_le_omegaRadScaled (R q : ℝ) : 2 ≤ omegaRadScaled R q := by
  rw [omegaRadScaled_apply, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (q / R)])

theorem omegaRadScaled_pos (R q : ℝ) : 0 < omegaRadScaled R q :=
  lt_of_lt_of_le (by norm_num) (two_le_omegaRadScaled R q)

theorem omegaRadScaled_neg (R q : ℝ) : omegaRadScaled R (-q) = omegaRadScaled R q := by
  simp [neg_div]

theorem omegaRadScaled_one (q : ℝ) : omegaRadScaled 1 q = omegaRad q := by simp

/-- Coupling kernel `f₁(q, q', R)` from `(6.5)`, continuously extended across the removable
singularity `q + q' = 0` by its exact integral value. -/
noncomputable def oscillonCouplingF1 (q q' R : ℝ) : ℝ :=
  if q + q' = 0 then
    -(6 / (5 * R ^ 2)) * (4 + 15 * q ^ 2 + 5 * q ^ 4) / ((q ^ 2 + 1) * (q ^ 2 + 4))
  else
    -(3 * Real.pi / (5 * R ^ 2)) *
      (4 * q + 4 * q' + 5 * q ^ 3 + 5 * q' ^ 3 + q ^ 5 + q' ^ 5) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4))) /
      Real.sinh (Real.pi / 2 * (q + q'))

theorem oscillonCouplingF1_def : oscillonCouplingF1 = fun q q' R ↦
    if q + q' = 0 then
      -(6 / (5 * R ^ 2)) * (4 + 15 * q ^ 2 + 5 * q ^ 4) / ((q ^ 2 + 1) * (q ^ 2 + 4))
    else
      -(3 * Real.pi / (5 * R ^ 2)) *
        (4 * q + 4 * q' + 5 * q ^ 3 + 5 * q' ^ 3 + q ^ 5 + q' ^ 5) /
        (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4))) /
        Real.sinh (Real.pi / 2 * (q + q')) := by rfl

@[simp] theorem oscillonCouplingF1_apply (q q' R : ℝ) : oscillonCouplingF1 q q' R =
    if q + q' = 0 then
      -(6 / (5 * R ^ 2)) * (4 + 15 * q ^ 2 + 5 * q ^ 4) / ((q ^ 2 + 1) * (q ^ 2 + 4))
    else
      -(3 * Real.pi / (5 * R ^ 2)) *
        (4 * q + 4 * q' + 5 * q ^ 3 + 5 * q' ^ 3 + q ^ 5 + q' ^ 5) /
        (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4))) /
        Real.sinh (Real.pi / 2 * (q + q')) := by rfl

/-- Coupling kernel `f₂(q)` from `(6.6)`. -/
noncomputable def oscillonCouplingF2 (q : ℝ) : ℝ :=
  Real.pi / 2 * Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4) * sech (Real.pi * q / 2)

theorem oscillonCouplingF2_def : oscillonCouplingF2 = fun q ↦
    Real.pi / 2 * Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4) * sech (Real.pi * q / 2) := by
  rfl

@[simp] theorem oscillonCouplingF2_apply (q : ℝ) : oscillonCouplingF2 q =
    Real.pi / 2 * Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4) * sech (Real.pi * q / 2) := by
  rfl

/-- Coupling kernel `f₃(q, R)` from `(6.7)`. -/
noncomputable def oscillonCouplingF3 (q R : ℝ) : ℝ :=
  Real.pi * Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4) *
    ((q ^ 2 + 3) / (4 * R ^ 2) - 2) * sech (Real.pi * q / 2)

theorem oscillonCouplingF3_def : oscillonCouplingF3 = fun q R ↦
    Real.pi * Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4) *
      ((q ^ 2 + 3) / (4 * R ^ 2) - 2) * sech (Real.pi * q / 2) := by rfl

@[simp] theorem oscillonCouplingF3_apply (q R : ℝ) : oscillonCouplingF3 q R =
    Real.pi * Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4) *
      ((q ^ 2 + 3) / (4 * R ^ 2) - 2) * sech (Real.pi * q / 2) := by rfl

/-- Coupling kernel `f₄(q, q')` from `(6.8)`. -/
noncomputable def oscillonCouplingF4 (q q' : ℝ) : ℝ :=
  3 * Real.pi / 4 * (11 + 14 * q ^ 2 + 14 * q' ^ 2 + 2 * q ^ 2 * q' ^ 2 + 3 * q ^ 4 +
    3 * q' ^ 4) /
    (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4))) *
    sech (Real.pi / 2 * (q + q'))

theorem oscillonCouplingF4_def : oscillonCouplingF4 = fun q q' ↦
    3 * Real.pi / 4 * (11 + 14 * q ^ 2 + 14 * q' ^ 2 + 2 * q ^ 2 * q' ^ 2 + 3 * q ^ 4 +
      3 * q' ^ 4) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4))) *
      sech (Real.pi / 2 * (q + q')) := by rfl

@[simp] theorem oscillonCouplingF4_apply (q q' : ℝ) : oscillonCouplingF4 q q' =
    3 * Real.pi / 4 * (11 + 14 * q ^ 2 + 14 * q' ^ 2 + 2 * q ^ 2 * q' ^ 2 + 3 * q ^ 4 +
      3 * q' ^ 4) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4))) *
      sech (Real.pi / 2 * (q + q')) := by rfl

/-- Coupling kernel `f₅(q, q')` from `(6.9)`, continuously extended across the removable
singularity `q + q' = 0` by its exact integral value. -/
noncomputable def oscillonCouplingF5 (q q' : ℝ) : ℝ :=
  if q + q' = 0 then
    -(6 / 5) * (4 + 15 * q ^ 2 + 5 * q ^ 4) / ((q ^ 2 + 1) * (q ^ 2 + 4))
  else
    -(3 * Real.pi / 5) * (4 * q + 4 * q' + 5 * q ^ 3 + 5 * q' ^ 3 + q ^ 5 + q' ^ 5) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4))) /
      Real.sinh (Real.pi / 2 * (q + q'))

theorem oscillonCouplingF5_def : oscillonCouplingF5 = fun q q' ↦
    if q + q' = 0 then
      -(6 / 5) * (4 + 15 * q ^ 2 + 5 * q ^ 4) / ((q ^ 2 + 1) * (q ^ 2 + 4))
    else
      -(3 * Real.pi / 5) * (4 * q + 4 * q' + 5 * q ^ 3 + 5 * q' ^ 3 + q ^ 5 + q' ^ 5) /
        (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4))) /
        Real.sinh (Real.pi / 2 * (q + q')) := by rfl

@[simp] theorem oscillonCouplingF5_apply (q q' : ℝ) : oscillonCouplingF5 q q' =
    if q + q' = 0 then
      -(6 / 5) * (4 + 15 * q ^ 2 + 5 * q ^ 4) / ((q ^ 2 + 1) * (q ^ 2 + 4))
    else
      -(3 * Real.pi / 5) * (4 * q + 4 * q' + 5 * q ^ 3 + 5 * q' ^ 3 + q ^ 5 + q' ^ 5) /
        (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4))) /
        Real.sinh (Real.pi / 2 * (q + q')) := by rfl

/-- Coupling kernel `f₆(q)` from `(6.10)`. -/
noncomputable def oscillonCouplingF6 (q : ℝ) : ℝ :=
  Real.pi / 4 * (q ^ 2 + 1) ^ (3 / 2 : ℝ) / Real.sqrt (q ^ 2 + 4) * sech (Real.pi * q / 2)

theorem oscillonCouplingF6_def : oscillonCouplingF6 = fun q ↦
    Real.pi / 4 * (q ^ 2 + 1) ^ (3 / 2 : ℝ) / Real.sqrt (q ^ 2 + 4) *
      sech (Real.pi * q / 2) := by rfl

@[simp] theorem oscillonCouplingF6_apply (q : ℝ) : oscillonCouplingF6 q =
    Real.pi / 4 * (q ^ 2 + 1) ^ (3 / 2 : ℝ) / Real.sqrt (q ^ 2 + 4) *
      sech (Real.pi * q / 2) := by rfl

theorem oscillonCouplingF1_eq_div_sq (q q' R : ℝ) :
    oscillonCouplingF1 q q' R = oscillonCouplingF5 q q' / R ^ 2 := by
  rw [oscillonCouplingF1_apply, oscillonCouplingF5_apply]
  split_ifs <;> ring

theorem oscillonCouplingF5_neg_self (q : ℝ) :
    oscillonCouplingF5 q (-q) =
      -(6 / 5) * (4 + 15 * q ^ 2 + 5 * q ^ 4) / ((q ^ 2 + 1) * (q ^ 2 + 4)) := by
  simp [oscillonCouplingF5_apply]

theorem oscillonCouplingF1_neg_self (q R : ℝ) :
    oscillonCouplingF1 q (-q) R =
      -(6 / (5 * R ^ 2)) * (4 + 15 * q ^ 2 + 5 * q ^ 4) / ((q ^ 2 + 1) * (q ^ 2 + 4)) := by
  simp [oscillonCouplingF1_apply]

theorem oscillonCouplingF2_neg (q : ℝ) : oscillonCouplingF2 (-q) = oscillonCouplingF2 q := by
  simp [mul_neg, neg_div]

theorem oscillonCouplingF3_neg (q R : ℝ) :
    oscillonCouplingF3 (-q) R = oscillonCouplingF3 q R := by
  simp [mul_neg, neg_div]

theorem oscillonCouplingF6_neg (q : ℝ) : oscillonCouplingF6 (-q) = oscillonCouplingF6 q := by
  simp [mul_neg, neg_div]

theorem oscillonCouplingF4_swap (q q' : ℝ) :
    oscillonCouplingF4 q' q = oscillonCouplingF4 q q' := by
  rw [oscillonCouplingF4_apply, oscillonCouplingF4_apply, add_comm q' q,
    mul_comm (Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)))]; congr 3; ring

theorem oscillonCouplingF4_neg_neg (q q' : ℝ) :
    oscillonCouplingF4 (-q) (-q') = oscillonCouplingF4 q q' := by
  simp only [oscillonCouplingF4_apply, neg_sq,
    show (-q) ^ 4 = q ^ 4 by ring, show (-q') ^ 4 = q' ^ 4 by ring,
    show Real.pi / 2 * (-q + -q') = -(Real.pi / 2 * (q + q')) by ring, Real.sech_neg]

theorem oscillonCouplingF5_swap (q q' : ℝ) :
    oscillonCouplingF5 q' q = oscillonCouplingF5 q q' := by
  rw [oscillonCouplingF5_apply, oscillonCouplingF5_apply, add_comm q' q]
  split_ifs with h
  · have hq' : q' = -q := by linarith
    subst hq'; ring
  · rw [mul_comm (Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)))]; congr 3; ring

theorem oscillonCouplingF5_neg_neg (q q' : ℝ) :
    oscillonCouplingF5 (-q) (-q') = oscillonCouplingF5 q q' := by
  rw [oscillonCouplingF5_apply, oscillonCouplingF5_apply]
  have hiff : -q + -q' = 0 ↔ q + q' = 0 := by constructor <;> intro h <;> linarith
  simp only [hiff]
  split_ifs
  · ring
  · have hsh : Real.sinh (Real.pi / 2 * (-q + -q')) = -Real.sinh (Real.pi / 2 * (q + q')) := by
      rw [show Real.pi / 2 * (-q + -q') = -(Real.pi / 2 * (q + q')) by ring, Real.sinh_neg]
    simp only [neg_sq, hsh, show (-q) ^ 3 = -(q ^ 3) by ring, show (-q') ^ 3 = -(q' ^ 3) by ring,
      show (-q) ^ 5 = -(q ^ 5) by ring, show (-q') ^ 5 = -(q' ^ 5) by ring]; ring

theorem oscillonCouplingF1_swap (q q' R : ℝ) :
    oscillonCouplingF1 q' q R = oscillonCouplingF1 q q' R := by
  simp only [oscillonCouplingF1_eq_div_sq, oscillonCouplingF5_swap]

theorem oscillonCouplingF1_neg_neg (q q' R : ℝ) :
    oscillonCouplingF1 (-q) (-q') R = oscillonCouplingF1 q q' R := by
  simp only [oscillonCouplingF1_eq_div_sq, oscillonCouplingF5_neg_neg]

/-! ### Exact Integral Derivations of `(6.5)–(6.10)` -/

/-- Vanishing of the `a^2 c_q` linear coupling integral by orthogonality to `η₀`. -/
theorem integral_sech_sq_mul_etaRad (q : ℝ) :
    (∫ u : ℝ, ((sech u ^ 2 : ℝ) : ℂ) * etaRad q u) = 0 := by
  have hpt : (fun u : ℝ ↦ ((sech u ^ 2 : ℝ) : ℂ) * etaRad q u) =
      fun u : ℝ ↦ ((2 / Real.sqrt 3 : ℝ) : ℂ) * ((etaZero u : ℂ) * etaRad q u) := by
    ext u; rw [etaZero_apply]; push_cast
    have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [hs3]
  rw [hpt, integral_const_mul, integral_etaZero_mul_etaRad, mul_zero]

/-- Exact derivation of `(6.6)`: `∫ sech(u) η_q(u) du = f₂(q)`. -/
theorem integral_sech_mul_etaRad (q : ℝ) :
    (∫ u : ℝ, (sech u : ℂ) * etaRad q u) = (oscillonCouplingF2 q : ℂ) := by
  have hpt : (fun u : ℝ ↦ (sech u : ℂ) * etaRad q u) = fun u : ℝ ↦
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)⁻¹ *
        (((((2 - q ^ 2) * sech u + (-3) * sech u ^ 3 + 0 * sech u ^ 5 : ℝ) : ℂ) +
          Complex.I * (((-3 * q) * Real.tanh u * sech u +
            0 * Real.tanh u * sech u ^ 3 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (q : ℂ) * (u : ℂ))) := by
    ext u; rw [etaRad_decomp, c_inv_mul_combo]
    congr 2; congr 1
    · congr 1; ring
    · congr 2; ring
  rw [hpt, integral_const_mul, integral_sech135_combo_cexp, oscillonCouplingF2_apply,
    show Real.pi / 2 * Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4) =
      Real.pi / 2 * (Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4)) by ring,
    radNorm_div, Real.sech_def, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact_mod_cast (by field_simp [radNorm_ne_zero q]; ring :
    (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)))⁻¹ * ((2 - q ^ 2 + -3 * ((q ^ 2 + 1) / 2) +
        0 * ((q ^ 2 + 1) * (q ^ 2 + 9) / 24) - -3 * q * q - 0 * (q * (q ^ 2 + 1) / 6)) *
      (Real.pi / Real.cosh (Real.pi * q / 2))) =
    Real.pi / 2 * ((q ^ 2 + 1) / Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4))) *
      (Real.cosh (Real.pi * q / 2))⁻¹)

/-- Exact derivation of `(6.10)`: `-2 ∫ sech(u)^3 η_q(u) du = f₆(q)`. -/
theorem integral_sech_cube_mul_etaRad (q : ℝ) :
    -2 * (∫ u : ℝ, ((sech u ^ 3 : ℝ) : ℂ) * etaRad q u) = (oscillonCouplingF6 q : ℂ) := by
  have hpt : (fun u : ℝ ↦ ((sech u ^ 3 : ℝ) : ℂ) * etaRad q u) = fun u : ℝ ↦
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)⁻¹ *
        (((((0 : ℝ) * sech u + (2 - q ^ 2) * sech u ^ 3 + (-3) * sech u ^ 5 : ℝ) : ℂ) +
          Complex.I * ((0 * Real.tanh u * sech u +
            (-3 * q) * Real.tanh u * sech u ^ 3 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (q : ℂ) * (u : ℂ))) := by
    ext u; rw [etaRad_decomp, c_inv_mul_combo]
    congr 2; congr 1
    · congr 1; ring
    · congr 2; ring
  have hrpow : Real.pi / 4 * (q ^ 2 + 1) ^ (3 / 2 : ℝ) / Real.sqrt (q ^ 2 + 4) =
      Real.pi / 4 * (q ^ 2 + 1) * ((q ^ 2 + 1) / Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4))) := by
    have hq : 0 < q ^ 2 + 1 := by positivity
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_one,
      ← Real.sqrt_eq_rpow, show Real.pi / 4 * ((q ^ 2 + 1) * Real.sqrt (q ^ 2 + 1)) /
        Real.sqrt (q ^ 2 + 4) = Real.pi / 4 * (q ^ 2 + 1) *
        (Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4)) by ring, radNorm_div]
  rw [hpt, integral_const_mul, integral_sech135_combo_cexp, oscillonCouplingF6_apply, hrpow,
    Real.sech_def, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact_mod_cast (by field_simp [radNorm_ne_zero q]; ring :
    (-2 : ℝ) * ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)))⁻¹ *
      ((0 + (2 - q ^ 2) * ((q ^ 2 + 1) / 2) + -3 * ((q ^ 2 + 1) * (q ^ 2 + 9) / 24) -
          0 * q - -3 * q * (q * (q ^ 2 + 1) / 6)) *
        (Real.pi / Real.cosh (Real.pi * q / 2)))) =
    Real.pi / 4 * (q ^ 2 + 1) * ((q ^ 2 + 1) / Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4))) *
      (Real.cosh (Real.pi * q / 2))⁻¹)

/-- Exact derivation of `(6.7)`:
`-(1 / R^2) ∫ sech'(u) η_q'(u) du - 4 ∫ sech(u) η_q(u) du = f₃(q, R)`. -/
theorem integral_deriv_sech_mul_deriv_etaRad_sub {R : ℝ} (hR : R ≠ 0) (q : ℝ) :
    -(1 / (R : ℂ) ^ 2) * (∫ u : ℝ, ((deriv sech u : ℝ) : ℂ) * deriv (etaRad q) u) -
      4 * (∫ u : ℝ, (sech u : ℂ) * etaRad q u) = (oscillonCouplingF3 q R : ℂ) := by
  have hpt : (fun u : ℝ ↦ ((deriv sech u : ℝ) : ℂ) * deriv (etaRad q) u) = fun u : ℝ ↦
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)⁻¹ *
        (((((-3 * q ^ 2) * sech u + (3 * q ^ 2 - 6) * sech u ^ 3 + 6 * sech u ^ 5 : ℝ) : ℂ) +
          Complex.I * (((-(q * (2 - q ^ 2))) * Real.tanh u * sech u +
            (6 * q) * Real.tanh u * sech u ^ 3 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (q : ℂ) * (u : ℂ))) := by
    ext u
    have ht2 : Real.tanh u ^ 2 = 1 - sech u ^ 2 := by linarith [Real.tanh_sq_add_sech_sq u]
    rw [Real.deriv_sech, deriv_etaRad_eq, c_inv_mul_combo]
    congr 2; congr 1
    · congr 1; rw [show (-sech u * Real.tanh u) *
        (3 * q ^ 2 * Real.tanh u + 6 * Real.tanh u * sech u ^ 2) =
        -(3 * q ^ 2 * sech u + 6 * sech u ^ 3) * Real.tanh u ^ 2 by ring, ht2]; ring
    · congr 2; ring
  rw [hpt, integral_const_mul, integral_sech135_combo_cexp, integral_sech_mul_etaRad,
    oscillonCouplingF2_apply, oscillonCouplingF3_apply,
    show Real.pi * Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4) =
      Real.pi * (Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4)) by ring,
    show Real.pi / 2 * Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4) =
      Real.pi / 2 * (Real.sqrt (q ^ 2 + 1) / Real.sqrt (q ^ 2 + 4)) by ring,
    radNorm_div, Real.sech_def, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact_mod_cast (by
    have hC : Real.cosh (Real.pi * q / 2) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hR, radNorm_ne_zero q, hC]; ring :
    -(1 / R ^ 2) * ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)))⁻¹ *
        ((-3 * q ^ 2 + (3 * q ^ 2 - 6) * ((q ^ 2 + 1) / 2) +
            6 * ((q ^ 2 + 1) * (q ^ 2 + 9) / 24) -
            -(q * (2 - q ^ 2)) * q - 6 * q * (q * (q ^ 2 + 1) / 6)) *
          (Real.pi / Real.cosh (Real.pi * q / 2)))) -
      4 * (Real.pi / 2 * ((q ^ 2 + 1) / Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4))) *
        (Real.cosh (Real.pi * q / 2))⁻¹) =
    Real.pi * ((q ^ 2 + 1) / Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4))) *
      ((q ^ 2 + 3) / (4 * R ^ 2) - 2) * (Real.cosh (Real.pi * q / 2))⁻¹)

/-- Exact derivation of `(6.8)`: `6 ∫ sech(u) η_q(u) η_{q'}(u) du = f₄(q, q')`. -/
theorem integral_sech_mul_etaRad_mul_etaRad (q q' : ℝ) :
    6 * (∫ u : ℝ, (sech u : ℂ) * etaRad q u * etaRad q' u) = (oscillonCouplingF4 q q' : ℂ) := by
  let a₁ : ℝ := (2 - q ^ 2) * (2 - q' ^ 2) - 9 * q * q'
  let a₃ : ℝ := 9 * q * q' - 3 * (2 - q ^ 2) - 3 * (2 - q' ^ 2)
  let b₁ : ℝ := -3 * (q * (2 - q' ^ 2) + q' * (2 - q ^ 2))
  have hpt : (fun u : ℝ ↦ (sech u : ℂ) * etaRad q u * etaRad q' u) = fun u : ℝ ↦
      ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) *
        Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) : ℂ)⁻¹ *
        ((((a₁ * sech u + a₃ * sech u ^ 3 + 9 * sech u ^ 5 : ℝ) : ℂ) +
          Complex.I * ((b₁ * Real.tanh u * sech u +
            (9 * (q + q')) * Real.tanh u * sech u ^ 3 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((q + q' : ℝ) : ℂ) * (u : ℂ))) := by
    ext u; rw [mul_assoc, etaRad_mul_etaRad_eq, c_inv_mul_combo]
    congr 2; congr 1
    · congr 1; dsimp only [a₁, a₃]; ring
    · congr 2; dsimp only [b₁]; ring
  rw [hpt, integral_const_mul, integral_sech135_combo_cexp, oscillonCouplingF4_apply,
    Real.sech_def, show Real.pi / 2 * (q + q') = Real.pi * (q + q') / 2 by ring,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact_mod_cast (by
    have hN : Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) *
        Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) ≠ 0 :=
      mul_ne_zero (radNorm_ne_zero q) (radNorm_ne_zero q')
    have hC : Real.cosh (Real.pi * (q + q') / 2) ≠ 0 := (Real.cosh_pos _).ne'
    dsimp only [a₁, a₃, b₁]; field_simp [hN, hC]; ring :
    (6 : ℝ) * ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) *
        Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)))⁻¹ *
      ((a₁ + a₃ * (((q + q') ^ 2 + 1) / 2) +
          9 * (((q + q') ^ 2 + 1) * ((q + q') ^ 2 + 9) / 24) -
          b₁ * (q + q') - 9 * (q + q') * ((q + q') * ((q + q') ^ 2 + 1) / 6)) *
        (Real.pi / Real.cosh (Real.pi * (q + q') / 2)))) =
    3 * Real.pi / 4 *
      (11 + 14 * q ^ 2 + 14 * q' ^ 2 + 2 * q ^ 2 * q' ^ 2 + 3 * q ^ 4 + 3 * q' ^ 4) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4))) *
      (Real.cosh (Real.pi * (q + q') / 2))⁻¹)

/-- Exact diagonal value at `q' = -q` of `-3 ∫ sech(u)^2 η_q(u) η_{-q}(u) du`. -/
theorem integral_sech_sq_mul_etaRad_mul_neg (q : ℝ) :
    -3 * (∫ u : ℝ, ((sech u ^ 2 : ℝ) : ℂ) * etaRad q u * etaRad (-q) u) =
      (-(6 / 5) * (4 + 15 * q ^ 2 + 5 * q ^ 4) / ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℝ) := by
  let c₂ : ℝ := (q ^ 2 + 1) * (q ^ 2 + 4)
  let c₄ : ℝ := 3 * q ^ 2 + 12
  have hpt : (fun u : ℝ ↦ ((sech u ^ 2 : ℝ) : ℂ) * etaRad q u * etaRad (-q) u) = fun u : ℝ ↦
      ((c₂ : ℝ) : ℂ)⁻¹ *
        Complex.ofRealCLM (c₂ * sech u ^ 2 - c₄ * sech u ^ 4 + 9 * sech u ^ 6) := by
    ext u
    have hrad : Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) *
        Real.sqrt (((-q) ^ 2 + 1) * ((-q) ^ 2 + 4)) = c₂ := by
      simpa [c₂, neg_sq] using Real.mul_self_sqrt (by positivity : 0 ≤ (q ^ 2 + 1) * (q ^ 2 + 4))
    rw [mul_assoc, etaRad_mul_etaRad_eq, show q + -q = 0 by ring, hrad,
      show (-3 * (q * (2 - (-q) ^ 2) + -q * (2 - q ^ 2)) * Real.tanh u +
        9 * 0 * Real.tanh u * sech u ^ 2 : ℝ) = 0 by ring, Complex.ofRealCLM_apply]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, add_zero]
    rw [mul_left_comm, ← Complex.ofReal_mul]; congr 2; dsimp only [c₂, c₄]; ring
  have h2 := (integrable_sech_pow (by decide : 1 ≤ 2)).const_mul c₂
  have h4 := (integrable_sech_pow (by decide : 1 ≤ 4)).const_mul c₄
  have h6 := (integrable_sech_pow (by decide : 1 ≤ 6)).const_mul (9 : ℝ)
  have h24 : Integrable (fun u : ℝ ↦ c₂ * sech u ^ 2 - c₄ * sech u ^ 4) := h2.sub h4
  have hint : Integrable (fun u : ℝ ↦ c₂ * sech u ^ 2 - c₄ * sech u ^ 4 + 9 * sech u ^ 6) :=
    h24.add h6
  rw [hpt, integral_const_mul, Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply,
    integral_add h24 h6, integral_sub h2 h4, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sq_sech_aux, integral_sech_pow_four_aux, integral_sech_pow_six,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact_mod_cast (by
    have hc₂ : c₂ ≠ 0 := by dsimp only [c₂]; positivity
    dsimp only [c₂, c₄]; field_simp [hc₂]; ring :
    (-3 : ℝ) * (c₂⁻¹ * (c₂ * 2 - c₄ * (4 / 3) + 9 * (16 / 15))) =
      -(6 / 5) * (4 + 15 * q ^ 2 + 5 * q ^ 4) / ((q ^ 2 + 1) * (q ^ 2 + 4)))

/-- Exact derivation of `(6.9)` for all `q, q' ∈ ℝ` (including `q + q' = 0`):
`-3 ∫ sech(u)^2 η_q(u) η_{q'}(u) du = f₅(q, q')`. -/
theorem integral_sech_sq_mul_etaRad_mul_etaRad (q q' : ℝ) :
    -3 * (∫ u : ℝ, ((sech u ^ 2 : ℝ) : ℂ) * etaRad q u * etaRad q' u) =
      (oscillonCouplingF5 q q' : ℂ) := by
  by_cases hqq : q + q' = 0
  · have hq' : q' = -q := by linarith
    subst hq'
    rw [oscillonCouplingF5_neg_self]
    exact integral_sech_sq_mul_etaRad_mul_neg q
  · let a₂ : ℝ := (2 - q ^ 2) * (2 - q' ^ 2) - 9 * q * q'
    let a₄ : ℝ := 9 * q * q' - 3 * (2 - q ^ 2) - 3 * (2 - q' ^ 2)
    let b₂ : ℝ := -3 * (q * (2 - q' ^ 2) + q' * (2 - q ^ 2))
    have hpt : (fun u : ℝ ↦ ((sech u ^ 2 : ℝ) : ℂ) * etaRad q u * etaRad q' u) = fun u : ℝ ↦
        ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) *
          Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) : ℂ)⁻¹ *
          ((((a₂ * sech u ^ 2 + a₄ * sech u ^ 4 + 9 * sech u ^ 6 : ℝ) : ℂ) +
            Complex.I * ((b₂ * Real.tanh u * sech u ^ 2 +
              (9 * (q + q')) * Real.tanh u * sech u ^ 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((q + q' : ℝ) : ℂ) * (u : ℂ))) := by
      ext u; rw [mul_assoc, etaRad_mul_etaRad_eq, c_inv_mul_combo]
      congr 2; congr 1
      · congr 1; dsimp only [a₂, a₄]; ring
      · congr 2; dsimp only [b₂]; ring
    rw [hpt, integral_const_mul, integral_sech246_combo_cexp hqq, oscillonCouplingF5_apply]
    simp only [hqq, ↓reduceIte]
    rw [show Real.pi / 2 * (q + q') = Real.pi * (q + q') / 2 by ring,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact_mod_cast (by
      have hN : Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) *
          Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) ≠ 0 :=
        mul_ne_zero (radNorm_ne_zero q) (radNorm_ne_zero q')
      have hS : Real.sinh (Real.pi * (q + q') / 2) ≠ 0 := sinh_ne_zero_of_ne_zero (by
        rw [mul_div_assoc]; exact mul_ne_zero Real.pi_ne_zero (div_ne_zero hqq two_ne_zero))
      dsimp only [a₂, a₄, b₂]; field_simp [hN, hS]; ring :
      (-3 : ℝ) * ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) *
          Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)))⁻¹ *
        ((a₂ + a₄ * (((q + q') ^ 2 + 4) / 6) +
            9 * (((q + q') ^ 2 + 4) * ((q + q') ^ 2 + 16) / 120) -
            b₂ * ((q + q') / 2) - 9 * (q + q') * ((q + q') * ((q + q') ^ 2 + 4) / 24)) *
          (Real.pi * (q + q') / Real.sinh (Real.pi * (q + q') / 2)))) =
      -(3 * Real.pi / 5) * (4 * q + 4 * q' + 5 * q ^ 3 + 5 * q' ^ 3 + q ^ 5 + q' ^ 5) /
        (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4))) /
        Real.sinh (Real.pi * (q + q') / 2))

/-- Exact derivation of `(6.5)` for all `q, q' ∈ ℝ` and `R ≠ 0` (including `q + q' = 0`):
`-(3 / R^2) ∫ sech(u)^2 η_q(u) η_{q'}(u) du = f₁(q, q', R)`. -/
theorem integral_sech_sq_mul_etaRad_mul_etaRad_scaled (q q' : ℝ) {R : ℝ} (_hR : R ≠ 0) :
    -(3 / (R : ℂ) ^ 2) * (∫ u : ℝ, ((sech u ^ 2 : ℝ) : ℂ) * etaRad q u * etaRad q' u) =
      (oscillonCouplingF1 q q' R : ℂ) := by
  rw [oscillonCouplingF1_eq_div_sq, Complex.ofReal_div, Complex.ofReal_pow,
    ← integral_sech_sq_mul_etaRad_mul_etaRad q q']; ring

/-- Removable-singularity limit of `oscillonCouplingF5 q q'` as `q' → -q` (`q' ≠ -q`). -/
theorem tendsto_oscillonCouplingF5_add_zero (q : ℝ) :
    Tendsto (fun q' : ℝ ↦ oscillonCouplingF5 q q') (𝓝[≠] (-q))
      (𝓝 (-(6 / 5) * (4 + 15 * q ^ 2 + 5 * q ^ 4) / ((q ^ 2 + 1) * (q ^ 2 + 4)))) := by
  let P : ℝ → ℝ := fun q' ↦ 4 + 5 * (q ^ 2 - q * q' + q' ^ 2) +
    (q ^ 4 - q ^ 3 * q' + q ^ 2 * q' ^ 2 - q * q' ^ 3 + q' ^ 4)
  have hsinh_slope : Tendsto (fun u : ℝ ↦ u / Real.sinh (Real.pi / 2 * u)) (𝓝[≠] 0)
      (𝓝 (2 / Real.pi)) := by
    have hm : HasDerivAt (fun u : ℝ ↦ Real.pi / 2 * u) (Real.pi / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.pi / 2)
    have hd : HasDerivAt (fun u : ℝ ↦ Real.sinh (Real.pi / 2 * u)) (Real.pi / 2) 0 :=
      ((Real.hasDerivAt_sinh (Real.pi / 2 * 0)).comp (0 : ℝ) hm).congr_deriv (by simp)
    have hs : Tendsto (fun u : ℝ ↦ Real.sinh (Real.pi / 2 * u) / u) (𝓝[≠] 0)
        (𝓝 (Real.pi / 2)) := by
      refine hd.tendsto_slope.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun u _ ↦ ?_))
      rw [slope_def_field, sub_zero, mul_zero, Real.sinh_zero, sub_zero]
    have hinv := (hs.inv₀ (by positivity : Real.pi / 2 ≠ 0)).congr fun u ↦ by rw [inv_div]
    rwa [show (Real.pi / 2)⁻¹ = 2 / Real.pi by ring] at hinv
  have hsum_tend : Tendsto (fun q' : ℝ ↦ q + q') (𝓝[≠] (-q)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.add continuous_id).tendsto (-q)).mono_left nhdsWithin_le_nhds |>.trans
        (by simp))
      (eventually_nhdsWithin_iff.mpr (.of_forall fun q' hq' h0 ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq' h0
        exact hq' (by linarith)))
  have hmain := (((tendsto_const_nhds (x := -(3 * Real.pi / 5))).mul
    ((by fun_prop : Continuous P).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).div
    ((by fun_prop : Continuous (fun q' ↦ Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) *
      Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
    (mul_ne_zero (radNorm_ne_zero q) (radNorm_ne_zero (-q)))).mul (hsinh_slope.comp hsum_tend)
  have hsqrt_neg : Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) *
      Real.sqrt (((-q) ^ 2 + 1) * ((-q) ^ 2 + 4)) = (q ^ 2 + 1) * (q ^ 2 + 4) := by
    simpa [neg_sq] using Real.mul_self_sqrt (by positivity : 0 ≤ (q ^ 2 + 1) * (q ^ 2 + 4))
  have hval : -(3 * Real.pi / 5) * P (-q) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt (((-q) ^ 2 + 1) * ((-q) ^ 2 + 4))) *
      (2 / Real.pi) = -(6 / 5) * (4 + 15 * q ^ 2 + 5 * q ^ 4) / ((q ^ 2 + 1) * (q ^ 2 + 4)) := by
    rw [show P (-q) = 4 + 15 * q ^ 2 + 5 * q ^ 4 by dsimp only [P]; ring, hsqrt_neg]
    have hden : (q ^ 2 + 1) * (q ^ 2 + 4) ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hden]; ring
  rw [hval] at hmain
  refine hmain.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun q' hq' ↦ ?_))
  have hne : q + q' ≠ 0 := fun h0 ↦
    hq' (by simp only [Set.mem_singleton_iff]; linarith)
  dsimp only [Pi.div_apply, Function.comp_apply]
  rw [oscillonCouplingF5_apply]
  simp only [hne, ↓reduceIte]
  rw [show 4 * q + 4 * q' + 5 * q ^ 3 + 5 * q' ^ 3 + q ^ 5 + q' ^ 5 =
    (q + q') * P q' by dsimp only [P]; ring]; ring

/-- Continuity of `q' ↦ oscillonCouplingF5 q q'` across the removable singularity `q' = -q`. -/
theorem continuousAt_oscillonCouplingF5_neg (q : ℝ) :
    ContinuousAt (oscillonCouplingF5 q) (-q) := by
  rw [continuousAt_iff_punctured_nhds, oscillonCouplingF5_neg_self]
  exact tendsto_oscillonCouplingF5_add_zero q

end Papers.arxiv_2305_00497
