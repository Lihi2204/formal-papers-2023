module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Grabovsky, Lev Truskinovsky, "A class
   of nonlinear elasticity problems with no local but many global minimizers",
   arXiv:2301.01870 (v1), https://arxiv.org/abs/2301.01870. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01870.SquareComplexPotentials

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Generating Function Equation and Non-Existence of Square-Symmetric Minimizers

This module formalizes the second part of Appendix B (`\label{sec:MOMA}`, equations
`\eqref{genf1}`–`\eqref{upert}`) of Yury Grabovsky and Lev Truskinovsky, *A class of nonlinear
elasticity problems with no local but many global minimizers* (`arXiv:2301.01870v1`), under
standard Lean axioms:

1. **Rescaled generating function equation (`\eqref{genf1}`) and linear corner ansatz**:
   - `squareGeneratingLHS` and `squareGeneratingRHS`.
   - `squareGeneratingLHS_linearAnsatz` and `squareGeneratingLHS_linearAnsatz_cornerSlope`.
   - Boundary cases $\omega = 0$ (`squareGeneratingEq_id_zero`) and $\omega = 1$
     (`squareGeneratingEq_one_one`), and residual non-vanishing for $\omega \in (-1, 1) \setminus
     \{0\}$ (`not_squareGeneratingEq_linearAnsatz_of_ne_zero`).
2. **Perturbation expansion `\eqref{upert}` — erratum counterexample and repair**:
   - `upertRemainder` and `upertLHS`.
   - `squareGeneratingEq_iff_upert_repaired`: exact equivalence with `-upertRemainder ω
     (cornerSlope ω) z` on the right-hand side.
   - `exists_counterexample_printed_upert`: explicit counterexample showing that the printed
     sign `+upertRemainder` in `\eqref{upert}` fails on an exact solution of `\eqref{genf1}`.
3. **Asymptotic non-existence theorems (Appendix B, lines 1715–1725)**:
   - `not_exists_c3_squareGeneratingEq_outside_Ioc`: non-existence outside $\omega \in (-1, 1]$.
   - `not_exists_localizedCornerPerturbation_squareGeneratingEq`: non-existence of localized
     corner-matched perturbations for $\omega \in (0, 1)$.
-/

@[expose] public section

namespace Papers.arxiv_2301_01870

open Filter MeasureTheory Metric Set Topology
open scoped Real Topology

section GeneratingFunction

/-- Left-hand side of the rescaled generating function equation `\eqref{genf1}`:
$\int_0^1 [\cos(zs)\sinh(zu(s)) + \sin(zu(s))\cosh(zs)]\,ds$. -/
noncomputable def squareGeneratingLHS (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (Real.cos (z * s) * Real.sinh (z * u s) + Real.sin (z * u s) * Real.cosh (z * s))

/-- Right-hand side of the rescaled generating function equation `\eqref{genf1}`:
$\frac{\omega + 1}{z}\sinh z \sin z$. -/
noncomputable def squareGeneratingRHS (ω z : ℝ) : ℝ :=
  ((ω + 1) / z) * Real.sinh z * Real.sin z

/-- Remainder $R(z) = \frac{\sqrt{1 - \omega^2}}{2z}(\cos((1 - m)z) - \cosh((1 - m)z))$
appearing in the expansion `\eqref{upert}` around $u_0(s) = 1 + m(s - 1)$. -/
noncomputable def upertRemainder (ω m z : ℝ) : ℝ :=
  Real.sqrt (1 - ω ^ 2) * (Real.cos ((1 - m) * z) - Real.cosh ((1 - m) * z)) / (2 * z)

/-- Left-hand side of the perturbation expansion `\eqref{upert}` for $u = u_0 + w$. -/
noncomputable def upertLHS (u₀ w : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (Real.cos (z * s) * Real.cosh (z * u₀ s) * Real.sinh (z * w s) +
      Real.cosh (z * s) * Real.cos (z * u₀ s) * Real.sin (z * w s) +
      2 * Real.cos (z * s) * Real.sinh (z * u₀ s) * Real.sinh (z * w s / 2) ^ 2 -
      2 * Real.cosh (z * s) * Real.sin (z * u₀ s) * Real.sin (z * w s / 2) ^ 2)

private lemma fderiv_apply_one_eq_deriv_gen {g : ℝ → ℝ} {s : ℝ} (hg : DifferentiableAt ℝ g s) :
    fderiv ℝ g s 1 = deriv g s := by
  rw [hg.hasDerivAt.hasFDerivAt.fderiv]; simp

private lemma real_integrand_eq_complex_re (a b : ℝ) :
    Real.cos b * Real.sinh a + Real.sin a * Real.cosh b =
      (Complex.sinh ((a : ℂ) + Complex.I * (b : ℂ)) +
        Complex.sin ((a : ℂ) + Complex.I * (b : ℂ))).re := by
  simp only [Complex.sinh_add, Complex.sin_add, mul_comm Complex.I,
    Complex.sinh_mul_I, Complex.cosh_mul_I, Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma complex_cosh_sub_cos_one_add_I (z : ℝ) :
    Complex.cosh ((z : ℂ) * (1 + Complex.I)) - Complex.cos ((z : ℂ) * (1 + Complex.I)) =
      2 * Complex.I * Real.sinh z * Real.sin z := by
  rw [show (z : ℂ) * (1 + Complex.I) = (z : ℂ) + Complex.I * (z : ℂ) by ring,
    Complex.cosh_add, Complex.cos_add, mul_comm Complex.I _,
    Complex.sinh_mul_I, Complex.cosh_mul_I, Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  ring

private noncomputable def complexKernel (u : ℝ → ℝ) (z s : ℝ) : ℂ :=
  Complex.sinh ((z : ℂ) * ((u s : ℂ) + Complex.I * (s : ℂ))) +
    Complex.sin ((z : ℂ) * ((u s : ℂ) + Complex.I * (s : ℂ)))

private noncomputable def ccoshSubCos (z : ℝ) (ζ : ℂ) : ℂ :=
  Complex.cosh ((z : ℂ) * ζ) - Complex.cos ((z : ℂ) * ζ)

private noncomputable def csinhSubSin (z : ℝ) (ζ : ℂ) : ℂ :=
  Complex.sinh ((z : ℂ) * ζ) - Complex.sin ((z : ℂ) * ζ)

private noncomputable def ibpTerm (u : ℝ → ℝ) (z s : ℝ) : ℂ :=
  ccoshSubCos z ((u s : ℂ) + Complex.I * (s : ℂ)) /
    ((z : ℂ) * (((deriv u s : ℝ) : ℂ) + Complex.I))

private lemma re_integral_complexKernel (u : ℝ → ℝ) (z a b : ℝ) (hu : Continuous u) :
    (∫ s in a..b, complexKernel u z s).re =
      ∫ s in a..b, (Real.cos (z * s) * Real.sinh (z * u s) +
        Real.sin (z * u s) * Real.cosh (z * s)) := by
  have hg_cont : Continuous (complexKernel u z) := by unfold complexKernel; fun_prop
  have hre := Complex.reCLM.intervalIntegral_comp_comm (hg_cont.intervalIntegrable a b (μ :=
    volume))
  simp only [Complex.reCLM_apply] at hre; rw [← hre]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [real_integrand_eq_complex_re]; dsimp only [complexKernel]
  congr 2 <;> (push_cast; ring)

private lemma integral_complexKernel_linearAnsatz (m : ℝ) {z : ℝ} (hz : z ≠ 0) (a b : ℝ) :
    ∫ s in a..b, complexKernel (fun s ↦ 1 + m * (s - 1)) z s =
      (ccoshSubCos z (((1 + m * (b - 1) : ℝ) : ℂ) + Complex.I * (b : ℂ)) -
        ccoshSubCos z (((1 + m * (a - 1) : ℝ) : ℂ) + Complex.I * (a : ℂ))) /
        ((z : ℂ) * ((m : ℂ) + Complex.I)) := by
  let A : ℂ := (z : ℂ) * ((1 - m : ℝ) : ℂ)
  let B : ℂ := (z : ℂ) * ((m : ℂ) + Complex.I)
  have hB_ne : B ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hz)
    (fun h0 ↦ by have := congrArg Complex.im h0; simp at this)
  let FC : ℝ → ℂ := fun s ↦ (Complex.cosh (A + B * (s : ℂ)) - Complex.cos (A + B * (s : ℂ))) / B
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt FC (complexKernel (fun s ↦ 1 + m * (s - 1)) z s) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ A + B * (t : ℂ)) B s := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul B).const_add A
    have h1 := ((Complex.hasDerivAt_cosh _).comp s hlin).sub ((Complex.hasDerivAt_cos _).comp s
      hlin)
    refine (h1.div_const B).congr_deriv ?_
    dsimp only [complexKernel, A, B]; push_cast
    have harg : (z : ℂ) * ((1 : ℂ) - (m : ℂ)) + (z : ℂ) * ((m : ℂ) + Complex.I) * (s : ℂ) =
        (z : ℂ) * ((1 + (m : ℂ) * ((s : ℂ) - 1)) + Complex.I * (s : ℂ)) := by ring
    rw [harg, neg_mul, sub_neg_eq_add, ← add_mul, mul_div_cancel_right₀ _ hB_ne]
  have hg_int : IntervalIntegrable (complexKernel (fun s ↦ 1 + m * (s - 1)) z) volume a b :=
    ((Complex.continuous_sinh.comp (by fun_prop)).add
      (Complex.continuous_sin.comp (by fun_prop))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_int]
  dsimp only [FC, ccoshSubCos, A, B]
  have harg_pt : ∀ t : ℝ, (z : ℂ) * ((1 - m : ℝ) : ℂ) +
      (z : ℂ) * ((m : ℂ) + Complex.I) * (t : ℂ) =
      (z : ℂ) * (((1 + m * (t - 1) : ℝ) : ℂ) + Complex.I * (t : ℂ)) := fun t ↦ by
    push_cast; ring
  rw [harg_pt b, harg_pt a, ← sub_div]

/-- Exact closed-form evaluation of `squareGeneratingLHS` on any linear ansatz
$u_0(s) = 1 + m(s - 1)$ for $z \ne 0$. -/
theorem squareGeneratingLHS_linearAnsatz (m : ℝ) {z : ℝ} (hz : z ≠ 0) :
    squareGeneratingLHS (fun s ↦ 1 + m * (s - 1)) z =
      (2 / (z * (m ^ 2 + 1))) * Real.sinh z * Real.sin z +
        (m / (m ^ 2 + 1)) * (Real.cos ((1 - m) * z) - Real.cosh ((1 - m) * z)) / z := by
  rw [squareGeneratingLHS, ← re_integral_complexKernel _ z 0 1 (by fun_prop),
    integral_complexKernel_linearAnsatz m hz 0 1]
  have h1 : ccoshSubCos z (((1 + m * (1 - 1) : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) =
      2 * Complex.I * Real.sinh z * Real.sin z := by
    dsimp only [ccoshSubCos]
    rw [show (((1 + m * (1 - 1) : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) = 1 + Complex.I by simp,
      complex_cosh_sub_cos_one_add_I]
  have h0 : ccoshSubCos z (((1 + m * (0 - 1) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) =
      ((Real.cosh ((1 - m) * z) - Real.cos ((1 - m) * z) : ℝ) : ℂ) := by
    dsimp only [ccoshSubCos]
    rw [show (((1 + m * (0 - 1) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) = ((1 - m : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
      Complex.ofReal_sub, mul_comm z]
  rw [h1, h0, sub_div, Complex.sub_re]
  have hm2 : m ^ 2 + 1 ≠ 0 := by positivity
  have hmI_ne : ((m : ℂ) + Complex.I) ≠ 0 := fun h0' ↦ by
    have := congrArg Complex.im h0'; simp at this
  have hmI_sub_ne : ((m : ℂ) - Complex.I) ≠ 0 := fun h0' ↦ by
    have := congrArg Complex.im h0'; simp at this
  have hmI' : ((m : ℂ) + Complex.I) * ((m : ℂ) - Complex.I) = (m : ℂ) ^ 2 + 1 := by
    linear_combination -Complex.I_sq
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hre1 : ((2 * Complex.I * Real.sinh z * Real.sin z) / ((z : ℂ) * ((m : ℂ) + Complex.I))).re =
      (2 / (z * (m ^ 2 + 1))) * Real.sinh z * Real.sin z := by
    have hq : (2 * Complex.I * Real.sinh z * Real.sin z) / ((z : ℂ) * ((m : ℂ) + Complex.I)) =
        (((2 / (z * (m ^ 2 + 1)) * Real.sinh z * Real.sin z : ℝ) : ℂ)) *
          (1 + Complex.I * (m : ℂ)) := by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      rw [← hmI']; field_simp [hzC, hmI_ne, hmI_sub_ne]
      linear_combination -((Real.sinh z : ℂ) * (Real.sin z : ℂ)) * Complex.I_sq
    rw [hq]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]; ring
  have hre0 : ((((Real.cosh ((1 - m) * z) - Real.cos ((1 - m) * z) : ℝ) : ℂ)) /
      ((z : ℂ) * ((m : ℂ) + Complex.I))).re =
      (m / (m ^ 2 + 1)) * (Real.cosh ((1 - m) * z) - Real.cos ((1 - m) * z)) / z := by
    have hq : (((Real.cosh ((1 - m) * z) - Real.cos ((1 - m) * z) : ℝ) : ℂ)) /
        ((z : ℂ) * ((m : ℂ) + Complex.I)) =
        ((((Real.cosh ((1 - m) * z) - Real.cos ((1 - m) * z)) /
          (z * (m ^ 2 + 1)) : ℝ) : ℂ)) * ((m : ℂ) - Complex.I) := by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_pow, Complex.ofReal_one]
      rw [← hmI']; field_simp [hzC, hmI_ne, hmI_sub_ne]
    rw [hq]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im]; field_simp [hz, hm2]; ring
  rw [hre1, hre0]; ring

/-- Evaluation of `squareGeneratingLHS` on $u_0(s) = 1 + m(\omega)(s - 1)$ for $\omega \in (-1, 1]$:
`squareGeneratingLHS u₀ z = squareGeneratingRHS ω z + upertRemainder ω (cornerSlope ω) z`. -/
theorem squareGeneratingLHS_linearAnsatz_cornerSlope {ω : ℝ} (hω1 : -1 < ω) (hω2 : ω ≤ 1)
    {z : ℝ} (hz : z ≠ 0) :
    squareGeneratingLHS (fun s ↦ 1 + cornerSlope ω * (s - 1)) z =
      squareGeneratingRHS ω z + upertRemainder ω (cornerSlope ω) z := by
  rw [squareGeneratingLHS_linearAnsatz (cornerSlope ω) hz]
  have h1 := inv_cornerSlope_sq_add_one hω1 hω2
  have h2 := cornerSlope_div_sq_add_one hω1 hω2
  dsimp only [squareGeneratingRHS, upertRemainder]
  rw [show 2 / (z * (cornerSlope ω ^ 2 + 1)) = (ω + 1) / z by
      calc 2 / (z * (cornerSlope ω ^ 2 + 1)) = (2 / z) * (1 / (cornerSlope ω ^ 2 + 1)) := by
            field_simp
        _ = (ω + 1) / z := by rw [h1]; ring,
    show cornerSlope ω / (cornerSlope ω ^ 2 + 1) *
      (Real.cos ((1 - cornerSlope ω) * z) - Real.cosh ((1 - cornerSlope ω) * z)) / z =
      Real.sqrt (1 - ω ^ 2) *
        (Real.cos ((1 - cornerSlope ω) * z) - Real.cosh ((1 - cornerSlope ω) * z)) / (2 * z) by
      rw [h2]; ring]

/-- Boundary case $\omega = 0$ ($m = 1$): $u(s) = s$ solves `\eqref{genf1}` for all $z \ne 0$. -/
theorem squareGeneratingEq_id_zero {z : ℝ} (hz : z ≠ 0) :
    squareGeneratingLHS (fun s ↦ s) z = squareGeneratingRHS 0 z := by
  have h := squareGeneratingLHS_linearAnsatz_cornerSlope (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) ≤ 1) hz
  rw [show cornerSlope 0 = 1 by simp [cornerSlope_def]] at h; simpa [upertRemainder] using h

/-- Boundary case $\omega = 1$ ($m = 0$): $u(s) = 1$ solves `\eqref{genf1}` for all $z \ne 0$. -/
theorem squareGeneratingEq_one_one {z : ℝ} (hz : z ≠ 0) :
    squareGeneratingLHS (fun _ ↦ 1) z = squareGeneratingRHS 1 z := by
  have h := squareGeneratingLHS_linearAnsatz_cornerSlope (by norm_num : (-1 : ℝ) < 1)
    (le_refl 1) hz
  rw [show cornerSlope 1 = 0 by simp [cornerSlope_def]] at h; simpa [upertRemainder] using h

/-- For $\omega \in (-1, 1) \setminus \{0\}$, the linear corner ansatz $u_0(s) = 1 + m(\omega)(s-1)$
never solves `\eqref{genf1}` at any $z \ne 0$. -/
theorem not_squareGeneratingEq_linearAnsatz_of_ne_zero {ω : ℝ} (hω1 : -1 < ω) (hω2 : ω < 1)
    (hω0 : ω ≠ 0) {z : ℝ} (hz : z ≠ 0) :
    squareGeneratingLHS (fun s ↦ 1 + cornerSlope ω * (s - 1)) z ≠ squareGeneratingRHS ω z := by
  rw [squareGeneratingLHS_linearAnsatz_cornerSlope hω1 hω2.le hz, ne_eq, add_eq_left]
  dsimp only [upertRemainder]
  have h1m : cornerSlope ω ≠ 1 := fun h1 ↦ by
    rw [cornerSlope_def, Real.sqrt_eq_iff_mul_self_eq (div_nonneg (by linarith) (by linarith))
      zero_le_one, div_eq_iff (by linarith : (1 + ω : ℝ) ≠ 0)] at h1
    apply hω0; linarith
  have hcos_lt_cosh : Real.cos ((1 - cornerSlope ω) * z) < Real.cosh ((1 - cornerSlope ω) * z) :=
    (Real.cos_le_one _).trans_lt (Real.one_lt_cosh.mpr (mul_ne_zero (sub_ne_zero.mpr h1m.symm) hz))
  have hsqrt_pos : 0 < Real.sqrt (1 - ω ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  exact div_ne_zero (mul_ne_zero hsqrt_pos.ne' (sub_ne_zero.mpr hcos_lt_cosh.ne))
    (mul_ne_zero two_ne_zero hz)

private lemma sinh_add_eq_upert (a b : ℝ) :
    Real.sinh (a + b) - Real.sinh a =
      2 * Real.sinh a * Real.sinh (b / 2) ^ 2 + Real.cosh a * Real.sinh b := by
  have hb : b = b / 2 + b / 2 := by ring
  have hsb : Real.sinh b = 2 * Real.sinh (b / 2) * Real.cosh (b / 2) := by
    have := Real.sinh_add (b / 2) (b / 2); rw [← hb] at this; linarith
  conv_lhs => rw [hb, ← add_assoc, Real.sinh_add, Real.sinh_add, Real.cosh_add]
  rw [hsb]; linear_combination (Real.sinh a) * Real.cosh_sq_sub_sinh_sq (b / 2)

private lemma sin_add_eq_upert (a b : ℝ) :
    Real.sin (a + b) - Real.sin a =
      -2 * Real.sin a * Real.sin (b / 2) ^ 2 + Real.cos a * Real.sin b := by
  have hb : b = b / 2 + b / 2 := by ring
  have hsb : Real.sin b = 2 * Real.sin (b / 2) * Real.cos (b / 2) := by
    have := Real.sin_add (b / 2) (b / 2); rw [← hb] at this; linarith
  conv_lhs => rw [hb, ← add_assoc, Real.sin_add, Real.sin_add, Real.cos_add]
  rw [hsb]; linear_combination (Real.sin a) * Real.cos_sq_add_sin_sq (b / 2)

/-- Exact perturbation expansion around $u_0(s) = 1 + m(\omega)(s-1)$: for any continuous $u$,
`squareGeneratingLHS u z = squareGeneratingRHS ω z` is equivalent to
`upertLHS u₀ (u - u₀) z = - upertRemainder ω (cornerSlope ω) z` (correcting the sign of the
right-hand side in `\eqref{upert}`). -/
theorem squareGeneratingEq_iff_upert_repaired {ω : ℝ} (hω1 : -1 < ω) (hω2 : ω ≤ 1)
    {u : ℝ → ℝ} (hu : Continuous u) {z : ℝ} (hz : z ≠ 0) :
    squareGeneratingLHS u z = squareGeneratingRHS ω z ↔
      upertLHS (fun s ↦ 1 + cornerSlope ω * (s - 1))
        (fun s ↦ u s - (1 + cornerSlope ω * (s - 1))) z =
        -upertRemainder ω (cornerSlope ω) z := by
  let u₀ : ℝ → ℝ := fun s ↦ 1 + cornerSlope ω * (s - 1)
  have hu₀ : Continuous u₀ := by dsimp only [u₀]; fun_prop
  have hdiff : squareGeneratingLHS u z - squareGeneratingLHS u₀ z =
      upertLHS u₀ (fun s ↦ u s - u₀ s) z := by
    dsimp only [squareGeneratingLHS, upertLHS]
    rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hs1 := sinh_add_eq_upert (z * u₀ s) (z * (u s - u₀ s))
    have hs2 := sin_add_eq_upert (z * u₀ s) (z * (u s - u₀ s))
    rw [← show z * u s = z * u₀ s + z * (u s - u₀ s) by ring] at hs1 hs2
    linear_combination Real.cos (z * s) * hs1 + Real.cosh (z * s) * hs2
  dsimp only [u₀] at hdiff; rw [← sub_eq_zero]
  have hlin := squareGeneratingLHS_linearAnsatz_cornerSlope hω1 hω2 hz
  exact ⟨fun h ↦ by linear_combination h - hdiff - hlin,
    fun h ↦ by linear_combination h + hdiff + hlin⟩

/-- Concrete counterexample showing that the printed equation `\eqref{upert}`
(`upertLHS = + upertRemainder`) is false even on an exact solution $u$ of `\eqref{genf1}` at
$z = 1$ and $\omega = 3/5$ ($m = 1/2$), where instead `upertLHS = - upertRemainder`. -/
theorem exists_counterexample_printed_upert :
    ∃ (ω : ℝ) (u : ℝ → ℝ),
      ω ∈ Set.Ioo (-1 : ℝ) 1 ∧ Continuous u ∧
      squareGeneratingLHS u 1 = squareGeneratingRHS ω 1 ∧
      upertLHS (fun s ↦ 1 + cornerSlope ω * (s - 1))
        (fun s ↦ u s - (1 + cornerSlope ω * (s - 1))) 1 =
        -upertRemainder ω (cornerSlope ω) 1 ∧
      upertLHS (fun s ↦ 1 + cornerSlope ω * (s - 1))
        (fun s ↦ u s - (1 + cornerSlope ω * (s - 1))) 1 ≠
        upertRemainder ω (cornerSlope ω) 1 := by
  let ω : ℝ := 3 / 5
  have hω_mem : ω ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hslope : cornerSlope ω = 1 / 2 := by
    dsimp only [ω]; rw [cornerSlope_def]
    rw [show (1 - 3 / 5 : ℝ) / (1 + 3 / 5) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let g : ℝ → ℝ := fun a ↦ squareGeneratingLHS (fun _ ↦ a) 1
  have hg_eval : ∀ a : ℝ, g a = Real.sin 1 * Real.sinh a + Real.sin a * Real.sinh 1 := fun a ↦ by
    dsimp only [g, squareGeneratingLHS]
    have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.sinh a + Real.sin a * Real.sinh t)
          (Real.cos (1 * s) * Real.sinh (1 * a) + Real.sin (1 * a) * Real.cosh (1 * s)) s :=
      fun s _ ↦ by
        convert ((Real.hasDerivAt_sin s).mul_const (Real.sinh a)).add
          ((Real.hasDerivAt_sinh s).const_mul (Real.sin a)) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]; simp
  have hg_cont : Continuous g := by
    rw [show g = fun a ↦ Real.sin 1 * Real.sinh a + Real.sin a * Real.sinh 1 from funext hg_eval]
    fun_prop
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hg0 : g 0 ≤ squareGeneratingRHS ω 1 := by
    rw [hg_eval]; dsimp only [squareGeneratingRHS, ω]
    simp only [Real.sinh_zero, mul_zero, Real.sin_zero, zero_mul, add_zero]; positivity
  have hg1 : squareGeneratingRHS ω 1 ≤ g 1 := by
    rw [hg_eval]; dsimp only [squareGeneratingRHS, ω]
    nlinarith [mul_pos hsin1 (Real.sinh_pos_iff.mpr zero_lt_one)]
  obtain ⟨a, _, ha_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn
    ⟨hg0, hg1⟩
  have hrem_eq := (squareGeneratingEq_iff_upert_repaired hω_mem.1 hω_mem.2.le continuous_const
    one_ne_zero).mp ha_eq
  refine ⟨ω, fun _ ↦ a, hω_mem, continuous_const, ha_eq, hrem_eq, ?_⟩
  rw [hrem_eq]; intro hsign
  have hrem_ne : upertRemainder ω (cornerSlope ω) 1 ≠ 0 := by
    dsimp only [upertRemainder]; rw [hslope]
    have hcos_lt : Real.cos ((1 - 1 / 2 : ℝ) * 1) < Real.cosh ((1 - 1 / 2 : ℝ) * 1) :=
      (Real.cos_le_one _).trans_lt (Real.one_lt_cosh.mpr (by norm_num))
    exact div_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by dsimp only [ω]; norm_num)).ne'
      (sub_ne_zero.mpr hcos_lt.ne)) (by norm_num)
  exact hrem_ne (by linarith)

private lemma norm_cosh_cos_sinh_sin_le {ζ : ℂ} {z γ : ℝ} (hz : 0 ≤ z)
    (hre : |ζ.re| ≤ γ) (him : |ζ.im| ≤ γ) :
    ‖ccoshSubCos z ζ‖ ≤ 2 * Real.exp (γ * z) ∧ ‖csinhSubSin z ζ‖ ≤ 2 * Real.exp (γ * z) := by
  let w : ℂ := (z : ℂ) * ζ
  have he1 : ‖Complex.exp w‖ ≤ Real.exp (γ * z) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simp [w]; nlinarith [le_abs_self ζ.re, abs_le.mp hre])
  have he2 : ‖Complex.exp (-w)‖ ≤ Real.exp (γ * z) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simp [w]; nlinarith [neg_le_abs ζ.re, abs_le.mp hre])
  have he3 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp (γ * z) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simp [w]; nlinarith [neg_le_abs ζ.im, abs_le.mp him])
  have he4 : ‖Complex.exp (-(w * Complex.I))‖ ≤ Real.exp (γ * z) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simp [w]; nlinarith [le_abs_self ζ.im, abs_le.mp him])
  have hnegwI : -w * Complex.I = -(w * Complex.I) := by ring
  have hcosh : ‖Complex.cosh w‖ ≤ Real.exp (γ * z) := by
    rw [Complex.cosh, norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (Complex.exp w) (Complex.exp (-w))]
  have hcos : ‖Complex.cos w‖ ≤ Real.exp (γ * z) := by
    rw [Complex.cos, hnegwI, norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-(w * Complex.I)))]
  have hsinh : ‖Complex.sinh w‖ ≤ Real.exp (γ * z) := by
    rw [Complex.sinh, norm_div, Complex.norm_ofNat]
    linarith [norm_sub_le (Complex.exp w) (Complex.exp (-w))]
  have hsin : ‖Complex.sin w‖ ≤ Real.exp (γ * z) := by
    rw [Complex.sin, hnegwI, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    linarith [norm_sub_le (Complex.exp (-(w * Complex.I))) (Complex.exp (w * Complex.I))]
  exact ⟨by dsimp only [ccoshSubCos]; linarith [norm_sub_le (Complex.cosh w) (Complex.cos w)],
    by dsimp only [csinhSubSin]; linarith [norm_sub_le (Complex.sinh w) (Complex.sin w)]⟩

private lemma norm_div_z_slope_le {num : ℂ} {d_val z B : ℝ} (hz : 0 < z) (hnum : ‖num‖ ≤ B) :
    ‖num / ((z : ℂ) * ((d_val : ℂ) + Complex.I))‖ ≤ B / z := by
  have hB : 0 ≤ B := (norm_nonneg num).trans hnum
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
  have hden : 1 ≤ ‖(d_val : ℂ) + Complex.I‖ := by
    rw [show (1 : ℝ) = |((d_val : ℂ) + Complex.I).im| by simp]; exact Complex.abs_im_le_norm _
  calc ‖num‖ / (z * ‖(d_val : ℂ) + Complex.I‖) ≤ B / (z * 1) := by gcongr
    _ = B / z := by ring

private lemma complex_integral_ibp_bound {u : ℝ → ℝ} {a b γ : ℝ} (hab : a ≤ b)
    (hu_c3 : ContDiff ℝ 3 u) (hu_abs : ∀ s ∈ Set.Icc a b, |u s| ≤ γ)
    (hs_abs : ∀ s ∈ Set.Icc a b, |s| ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 < z →
      ‖(∫ s in a..b, complexKernel u z s) - (ibpTerm u z b - ibpTerm u z a)‖ ≤
        C * Real.exp (γ * z) / z ^ 2 := by
  let φ : ℝ → ℂ := fun s ↦ (u s : ℂ) + Complex.I * (s : ℂ)
  let φ' : ℝ → ℂ := fun s ↦ ((deriv u s : ℝ) : ℂ) + Complex.I
  have hu_diff1 : Differentiable ℝ u := hu_c3.differentiable (by norm_num)
  have hu'_c2 : ContDiff ℝ 2 (deriv u) := by
    rw [show deriv u = fun s ↦ fderiv ℝ u s 1 by ext s; exact (fderiv_apply_one_eq_deriv_gen
      (hu_diff1 s)).symm]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      ((contDiff_succ_iff_fderiv (n := 2)).mp hu_c3).2.2
  have hu'_diff : Differentiable ℝ (deriv u) := hu'_c2.differentiable two_ne_zero
  have hu''_c1 : ContDiff ℝ 1 (deriv (deriv u)) := by
    rw [show deriv (deriv u) = fun s ↦ fderiv ℝ (deriv u) s 1 by
      ext s; exact (fderiv_apply_one_eq_deriv_gen (hu'_diff s)).symm]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      ((contDiff_succ_iff_fderiv (n := 1)).mp hu'_c2).2.2
  have hu''_diff : Differentiable ℝ (deriv (deriv u)) := hu''_c1.differentiable one_ne_zero
  have hu'''_cont : Continuous (deriv (deriv (deriv u))) := by
    rw [show deriv (deriv (deriv u)) = fun s ↦ fderiv ℝ (deriv (deriv u)) s 1 by
      ext s; exact (fderiv_apply_one_eq_deriv_gen (hu''_diff s)).symm]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp
      ((contDiff_succ_iff_fderiv (n := 0)).mp hu''_c1).2.2.continuous
  have h_ofReal_d : ∀ f : ℝ → ℝ, Differentiable ℝ f →
      ∀ s : ℝ, HasDerivAt (fun t ↦ (f t : ℂ)) ((deriv f s : ℝ) : ℂ) s := fun f hf s ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hf s).hasDerivAt).congr_deriv (by simp)
  have hφ'_ne : ∀ s : ℝ, φ' s ≠ 0 := fun s h0 ↦ by
    have := congrArg Complex.im h0; simp [φ'] at this
  have hφ'_cont : Continuous φ' :=
    (Complex.continuous_ofReal.comp hu'_diff.continuous).add continuous_const
  let ψ : ℝ → ℂ := fun s ↦ ((deriv (deriv u) s : ℝ) : ℂ) / φ' s ^ 3
  let ψ' : ℝ → ℂ := fun s ↦
    (((deriv (deriv (deriv u)) s : ℝ) : ℂ) * φ' s -
      3 * ((deriv (deriv u) s : ℝ) : ℂ) ^ 2) / φ' s ^ 4
  have hψ_cont : Continuous ψ :=
    (Complex.continuous_ofReal.comp hu''_diff.continuous).div (hφ'_cont.pow 3)
      (fun s ↦ pow_ne_zero 3 (hφ'_ne s))
  have hψ'_cont : Continuous ψ' :=
    (((Complex.continuous_ofReal.comp hu'''_cont).mul hφ'_cont).sub
      (continuous_const.mul ((Complex.continuous_ofReal.comp hu''_diff.continuous).pow 2))).div
      (hφ'_cont.pow 4) (fun s ↦ pow_ne_zero 4 (hφ'_ne s))
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont.continuousOn
  obtain ⟨Mψ', hMψ'⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ'_cont.continuousOn
  let Bψ : ℝ := max Mψ 0; let Bψ' : ℝ := max Mψ' 0
  refine ⟨4 * Bψ + 2 * Bψ' * (b - a), by positivity, fun z hz ↦ ?_⟩
  have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  let rem : ℝ → ℂ := fun s ↦
    -ccoshSubCos z (φ s) * (((deriv (deriv u) s : ℝ) : ℂ) / ((z : ℂ) * φ' s ^ 2))
  let G₂ : ℝ → ℂ := fun s ↦ -csinhSubSin z (φ s) * ψ s / (z : ℂ) ^ 2
  let rem₂ : ℝ → ℂ := fun s ↦ -csinhSubSin z (φ s) * ψ' s / (z : ℂ) ^ 2
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    have hI : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
    exact (h_ofReal_d u hu_diff1 s).add hI
  have hφ'_deriv : ∀ s : ℝ, HasDerivAt φ' ((deriv (deriv u) s : ℝ) : ℂ) s := fun s ↦ by
    simpa [φ'] using (h_ofReal_d (deriv u) hu'_diff s).add_const Complex.I
  have hF_deriv : ∀ s ∈ Set.uIcc a b, HasDerivAt (ibpTerm u z) (complexKernel u z s + rem s) s := by
    intro s _
    have hnum_d : HasDerivAt (fun t ↦ ccoshSubCos z (φ t))
        ((z : ℂ) * φ' s * complexKernel u z s) s := by
      have h1 := ((Complex.hasDerivAt_cosh _).comp s ((hφ_deriv s).const_mul (z : ℂ))).sub
        ((Complex.hasDerivAt_cos _).comp s ((hφ_deriv s).const_mul (z : ℂ)))
      refine h1.congr_deriv ?_
      dsimp only [complexKernel, φ]; ring
    have hden_d : HasDerivAt (fun t ↦ (z : ℂ) * φ' t) ((z : ℂ) * ((deriv (deriv u) s : ℝ) : ℂ)) s :=
      (hφ'_deriv s).const_mul (z : ℂ)
    refine (hnum_d.div hden_d (mul_ne_zero hz_ne (hφ'_ne s))).congr_deriv ?_
    dsimp only [rem]; field_simp [hz_ne, hφ'_ne s]; ring
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have hden : HasDerivAt (fun t ↦ φ' t ^ 3)
        (3 * φ' s ^ 2 * ((deriv (deriv u) s : ℝ) : ℂ)) s := by
      have hcube : HasDerivAt (fun t ↦ φ' t * (φ' t * φ' t))
          (((deriv (deriv u) s : ℝ) : ℂ) * (φ' s * φ' s) +
            φ' s * (((deriv (deriv u) s : ℝ) : ℂ) * φ' s +
              φ' s * ((deriv (deriv u) s : ℝ) : ℂ))) s :=
        (hφ'_deriv s).mul ((hφ'_deriv s).mul (hφ'_deriv s))
      refine (hcube.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
      ring
    refine ((h_ofReal_d (deriv (deriv u)) hu''_diff s).div hden
      (pow_ne_zero 3 (hφ'_ne s))).congr_deriv ?_
    dsimp only [ψ']; field_simp [hφ'_ne s]
  have hG₂_deriv : ∀ s ∈ Set.uIcc a b, HasDerivAt G₂ (rem s + rem₂ s) s := fun s _ ↦ by
    have hnum_d : HasDerivAt (fun t ↦ -csinhSubSin z (φ t))
        (-ccoshSubCos z (φ s) * ((z : ℂ) * φ' s)) s := by
      have h1 := (((Complex.hasDerivAt_sinh _).comp s ((hφ_deriv s).const_mul (z : ℂ))).sub
        ((Complex.hasDerivAt_sin _).comp s ((hφ_deriv s).const_mul (z : ℂ)))).neg
      refine h1.congr_deriv ?_
      dsimp only [ccoshSubCos, φ]; ring
    refine ((hnum_d.mul (hψ_deriv s)).div_const ((z : ℂ) ^ 2)).congr_deriv ?_
    dsimp only [rem, rem₂, ψ, ψ']; field_simp [hz_ne, hφ'_ne s]
  have hgC_cont : Continuous (complexKernel u z) := by unfold complexKernel; fun_prop
  have hrem_cont : Continuous rem :=
    (by dsimp only [ccoshSubCos, φ]; fun_prop : Continuous _).neg.mul
      ((Complex.continuous_ofReal.comp hu''_diff.continuous).div
        (continuous_const.mul (hφ'_cont.pow 2))
        (fun s ↦ mul_ne_zero hz_ne (pow_ne_zero 2 (hφ'_ne s))))
  have hrem₂_cont : Continuous rem₂ :=
    ((by dsimp only [csinhSubSin, φ]; fun_prop : Continuous _).neg.mul hψ'_cont).div_const
      ((z : ℂ) ^ 2)
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    ((hgC_cont.add hrem_cont).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (hgC_cont.intervalIntegrable a b)
    (hrem_cont.intervalIntegrable a b)] at hftc1
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hG₂_deriv
    ((hrem_cont.add hrem₂_cont).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (hrem_cont.intervalIntegrable a b)
    (hrem₂_cont.intervalIntegrable a b)] at hftc2
  have hdiff_eq : (∫ s in a..b, complexKernel u z s) - (ibpTerm u z b - ibpTerm u z a) =
      -(G₂ b - G₂ a) + ∫ s in a..b, rem₂ s := by linear_combination hftc1 - hftc2
  have hs_sin_le : ∀ s ∈ Set.Icc a b, ‖csinhSubSin z (φ s)‖ ≤ 2 * Real.exp (γ * z) := fun s hs ↦
    (norm_cosh_cos_sinh_sin_le hz.le (by simpa [φ] using hu_abs s hs)
      (by simpa [φ] using hs_abs s hs)).2
  have hG₂_bound : ∀ s ∈ Set.Icc a b, ‖G₂ s‖ ≤ 2 * Bψ * Real.exp (γ * z) / z ^ 2 := fun s hs ↦ by
    dsimp only [G₂]
    rw [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
    exact div_le_div_of_nonneg_right (by
      calc ‖csinhSubSin z (φ s)‖ * ‖ψ s‖ ≤ (2 * Real.exp (γ * z)) * Bψ :=
            mul_le_mul (hs_sin_le s hs) ((hMψ s hs).trans (le_max_left _ _)) (norm_nonneg _) (by
              positivity)
        _ = 2 * Bψ * Real.exp (γ * z) := by ring) (sq_nonneg z)
  have hrem₂_bound : ∀ s ∈ Set.Icc a b,
    ‖rem₂ s‖ ≤ 2 * Bψ' * Real.exp (γ * z) / z ^ 2 := fun s hs ↦ by
    dsimp only [rem₂]
    rw [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
    exact div_le_div_of_nonneg_right (by
      calc ‖csinhSubSin z (φ s)‖ * ‖ψ' s‖ ≤ (2 * Real.exp (γ * z)) * Bψ' :=
            mul_le_mul (hs_sin_le s hs) ((hMψ' s hs).trans (le_max_left _ _)) (norm_nonneg _) (by
              positivity)
        _ = 2 * Bψ' * Real.exp (γ * z) := by ring) (sq_nonneg z)
  have hint_bound : ‖∫ s in a..b, rem₂ s‖ ≤ 2 * Bψ' * Real.exp (γ * z) / z ^ 2 * (b - a) := by
    rw [intervalIntegral.integral_of_le hab]
    have hmeas : Measure.real volume (Set.Ioc a b) = b - a := by
      simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    calc ‖∫ s in Set.Ioc a b, rem₂ s‖
        ≤ (2 * Bψ' * Real.exp (γ * z) / z ^ 2) * Measure.real volume (Set.Ioc a b) :=
          norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ioc])
            (fun s hs ↦ hrem₂_bound s (Set.Ioc_subset_Icc_self hs))
      _ = 2 * Bψ' * Real.exp (γ * z) / z ^ 2 * (b - a) := by rw [hmeas]
  rw [hdiff_eq]
  calc ‖-(G₂ b - G₂ a) + ∫ s in a..b, rem₂ s‖
      ≤ (‖G₂ b‖ + ‖G₂ a‖) + ‖∫ s in a..b, rem₂ s‖ := by
        linarith [norm_add_le (-(G₂ b - G₂ a)) (∫ s in a..b, rem₂ s), norm_neg (G₂ b - G₂ a),
          norm_sub_le (G₂ b) (G₂ a)]
    _ ≤ (2 * Bψ * Real.exp (γ * z) / z ^ 2 + 2 * Bψ * Real.exp (γ * z) / z ^ 2) +
          2 * Bψ' * Real.exp (γ * z) / z ^ 2 * (b - a) := by
        linarith [hG₂_bound b (Set.right_mem_Icc.mpr hab), hG₂_bound a (Set.left_mem_Icc.mpr hab),
          hint_bound]
    _ = (4 * Bψ + 2 * Bψ' * (b - a)) * Real.exp (γ * z) / z ^ 2 := by ring

/-- Non-existence outside $\omega \in (-1, 1]$ for smooth solutions with $u(1) = 1$, $|u(0)| < 1$,
and $s - 1 \le u(s) \le 1$ on $[0, 1]$: along $z_k = 2\pi k + \pi/2 \to +\infty$,
$(z_k / \sinh z_k)\,\mathrm{LHS}(z_k) \to \frac{2}{u'(1)^2 + 1} \in (0, 2]$, whereas
$(z_k / \sinh z_k)\,\mathrm{RHS}(z_k) = \omega + 1$. -/
theorem not_exists_c3_squareGeneratingEq_outside_Ioc {ω : ℝ} (hω : ω ≤ -1 ∨ 1 < ω) :
    ¬ ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ u 1 = 1 ∧ |u 0| < 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, s - 1 ≤ u s ∧ u s ≤ 1) ∧
      ∀ z : ℝ, z ≠ 0 → squareGeneratingLHS u z = squareGeneratingRHS ω z := by
  rintro ⟨u, hu_c3, hu1, hu0, hbounds, heq⟩
  let m : ℝ := deriv u 1
  obtain ⟨C, _, hC_ibp⟩ := complex_integral_ibp_bound (zero_le_one : (0 : ℝ) ≤ 1) hu_c3
    (fun s hs ↦ abs_le.mpr ⟨by linarith [(hbounds s hs).1, hs.1], (hbounds s hs).2⟩)
    (fun s hs ↦ by rw [abs_of_nonneg hs.1]; exact hs.2)
  have hlim_lhs : Tendsto (fun k : ℕ ↦
      let z : ℝ := 2 * Real.pi * k + Real.pi / 2
      (z / Real.sinh z) * squareGeneratingLHS u z) atTop (𝓝 (2 / (m ^ 2 + 1))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := 1 - |u 0|
    have hη : 0 < η := sub_pos.mpr hu0
    have hlin : Tendsto (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) + Real.pi / 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop _
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp
      (Real.tendsto_exp_atBot.comp (hlin.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))))
      (ε / 16) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (tendsto_const_nhds.div_atTop hlin))
      (ε / (8 * (C + 1))) (div_pos hε (by linarith))
    refine ⟨max N₁ (max N₂ 1), fun k hk ↦ ?_⟩
    set z : ℝ := 2 * Real.pi * k + Real.pi / 2
    have hk1 : 1 ≤ k := (le_max_right N₂ 1).trans ((le_max_right N₁ _).trans hk)
    have hz_gt_two : 2 < z := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      dsimp only [z]; nlinarith [Real.pi_gt_three]
    have hz_pos : 0 < z := by linarith
    have hsin_z : Real.sin z = 1 := by
      dsimp only [z]; rw [Real.sin_add_pi_div_two, mul_comm (2 * Real.pi), Real.cos_nat_mul_two_pi]
    have hsinh_ge : Real.exp z / 4 ≤ Real.sinh z := by
      rw [Real.sinh_eq]
      have : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith [Real.add_one_le_exp z]
    have hsinh_pos : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz_pos
    have hF1_re : (ibpTerm u z 1).re = (2 / (z * (m ^ 2 + 1))) * Real.sinh z := by
      dsimp only [ibpTerm, ccoshSubCos]
      rw [hu1, show ((1 : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ) = 1 + Complex.I by simp,
        complex_cosh_sub_cos_one_add_I, hsin_z]
      simp only [Complex.ofReal_one, mul_one]
      have hmI_ne : ((m : ℂ) + Complex.I) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this
      have hmI_sub_ne : ((m : ℂ) - Complex.I) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this
      have hmI' : ((m : ℂ) + Complex.I) * ((m : ℂ) - Complex.I) = (m : ℂ) ^ 2 + 1 := by
        linear_combination -Complex.I_sq
      have h1 : (2 * Complex.I * (Real.sinh z : ℂ)) / ((z : ℂ) * ((m : ℂ) + Complex.I)) =
          (((2 / (z * (m ^ 2 + 1)) * Real.sinh z : ℝ) : ℂ)) * (1 + Complex.I * (m : ℂ)) := by
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
          Complex.ofReal_one, Complex.ofReal_ofNat]
        rw [← hmI']; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne', hmI_ne, hmI_sub_ne]
        linear_combination -(Real.sinh z : ℂ) * Complex.I_sq
      rw [h1]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, m]; ring
    have hF0_norm : ‖ibpTerm u z 0‖ ≤ 2 * Real.exp (|u 0| * z) / z := by
      dsimp only [ibpTerm]
      exact norm_div_z_slope_le hz_pos
        (norm_cosh_cos_sinh_sin_le hz_pos.le (by simp) (by simp [abs_nonneg])).1
    have hre_lhs := re_integral_complexKernel u z 0 1 hu_c3.continuous
    have hre_diff : |squareGeneratingLHS u z - (2 / (z * (m ^ 2 + 1))) * Real.sinh z| ≤
        C * Real.exp (1 * z) / z ^ 2 + 2 * Real.exp (|u 0| * z) / z := by
      let diffC : ℂ := ((∫ s in (0 : ℝ)..1,
        complexKernel u z s) - (ibpTerm u z 1 - ibpTerm u z 0)) -
        ibpTerm u z 0
      have hsplit : squareGeneratingLHS u z - (2 / (z * (m ^ 2 + 1))) * Real.sinh z = diffC.re := by
        dsimp only [diffC]; simp only [Complex.sub_re, hre_lhs, squareGeneratingLHS, hF1_re]; ring
      rw [hsplit]
      calc |diffC.re| ≤ ‖diffC‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(∫ s in (0 : ℝ)..1, complexKernel u z s) - (ibpTerm u z 1 - ibpTerm u z 0)‖ +
            ‖ibpTerm u z 0‖ := norm_sub_le _ _
        _ ≤ C * Real.exp (1 * z) / z ^ 2 + 2 * Real.exp (|u 0| * z) / z :=
          add_le_add (hC_ibp z hz_pos) hF0_norm
    have hscaled : |(z / Real.sinh z) * squareGeneratingLHS u z - 2 / (m ^ 2 + 1)| ≤
        4 * C / z + 8 * Real.exp (-η * z) := by
      have heq_id : (z / Real.sinh z) * squareGeneratingLHS u z - 2 / (m ^ 2 + 1) =
          (z / Real.sinh z) * (squareGeneratingLHS u z - (2 / (z * (m ^ 2
            + 1))) * Real.sinh z) := by
        field_simp [hz_pos.ne', hsinh_pos.ne']
      rw [heq_id, abs_mul, abs_of_pos (div_pos hz_pos hsinh_pos)]
      have hterm1 : (z / Real.sinh z) * (C * Real.exp (1 * z) / z ^ 2) ≤ 4 * C / z := by
        have h1 : Real.exp (1 * z) ≤ 4 * Real.sinh z := by rw [one_mul]; linarith
        calc (z / Real.sinh z) * (C * Real.exp (1 * z) / z ^ 2)
            ≤ (z / Real.sinh z) * (C * (4 * Real.sinh z) / z ^ 2) := by gcongr
          _ = 4 * C / z := by field_simp [hz_pos.ne', hsinh_pos.ne']
      have hterm2 : (z / Real.sinh z) * (2 * Real.exp (|u 0| * z) / z) ≤ 8 * Real.exp (-η * z) := by
        have hexp_prod : Real.exp (|u 0| * z) = Real.exp z * Real.exp (-η * z) := by
          rw [← Real.exp_add]; congr 1; dsimp only [η]; ring
        have h1 : (z / Real.sinh z) * (2 * Real.exp (|u 0| * z) / z) =
            2 * (Real.exp z / Real.sinh z) * Real.exp (-η * z) := by
          rw [hexp_prod]; field_simp [hz_pos.ne', hsinh_pos.ne']
        have h2 : Real.exp z / Real.sinh z ≤ 4 := by rw [div_le_iff₀ hsinh_pos]; linarith
        rw [h1]; nlinarith [Real.exp_pos (-η * z)]
      calc (z / Real.sinh z) * |squareGeneratingLHS u z - (2 / (z * (m ^ 2 + 1))) * Real.sinh z|
          ≤ (z / Real.sinh z) * (C * Real.exp (1 * z) / z ^ 2 + 2 * Real.exp (|u 0| * z) / z) :=
            mul_le_mul_of_nonneg_left hre_diff (div_nonneg hz_pos.le hsinh_pos.le)
        _ ≤ 4 * C / z + 8 * Real.exp (-η * z) := by linarith [hterm1, hterm2]
    have hb1 := hN₁ k ((le_max_left N₁ _).trans hk)
    have hb2 := hN₂ k ((le_max_left N₂ 1).trans ((le_max_right N₁ _).trans hk))
    rw [Real.dist_eq, sub_zero] at hb1 hb2
    simp only [Function.comp_apply, abs_of_pos (Real.exp_pos _)] at hb1
    rw [abs_of_pos (div_pos zero_lt_one hz_pos)] at hb2
    have h4C : 4 * C / z < ε / 2 := by
      have hstep : 1 / z * (C + 1) < ε / (8 * (C + 1)) * (C + 1) :=
        mul_lt_mul_of_pos_right hb2 (by linarith)
      have hstep2 : (C + 1) / z < ε / 8 := by
        have hC1 : (C + 1 : ℝ) ≠ 0 := by linarith
        calc (C + 1) / z = 1 / z * (C + 1) := by ring
          _ < ε / (8 * (C + 1)) * (C + 1) := hstep
          _ = ε / 8 := by field_simp [hC1]
      have hstep3 : C / z ≤ (C + 1) / z := div_le_div_of_nonneg_right (by linarith) hz_pos.le
      have h4C_eq : 4 * C / z = 4 * (C / z) := by ring
      linarith
    rw [Real.dist_eq]; linarith
  have heq_seq : (fun k : ℕ ↦
      let z : ℝ := 2 * Real.pi * k + Real.pi / 2
      (z / Real.sinh z) * squareGeneratingLHS u z) = fun _ ↦ ω + 1 := by
    ext k; dsimp only; set z : ℝ := 2 * Real.pi * k + Real.pi / 2
    have hz_pos : 0 < z := by positivity
    have hsinh_ne : Real.sinh z ≠ 0 := (Real.sinh_pos_iff.mpr hz_pos).ne'
    have hsin_z : Real.sin z = 1 := by
      dsimp only [z]; rw [Real.sin_add_pi_div_two, mul_comm (2 * Real.pi), Real.cos_nat_mul_two_pi]
    rw [heq z hz_pos.ne', squareGeneratingRHS, hsin_z]; field_simp [hz_pos.ne', hsinh_ne]
  rw [heq_seq] at hlim_lhs
  have hval : ω + 1 = 2 / (m ^ 2 + 1) := tendsto_nhds_unique tendsto_const_nhds hlim_lhs
  have hm2_pos : 0 < m ^ 2 + 1 := by positivity
  have hm2_ge : 1 ≤ m ^ 2 + 1 := by linarith [sq_nonneg m]
  have hpos : 0 < 2 / (m ^ 2 + 1) := div_pos zero_lt_two hm2_pos
  have hle2 : 2 / (m ^ 2 + 1) ≤ 2 := (div_le_iff₀ hm2_pos).mpr (by linarith)
  rcases hω with hω_le | hω_gt <;> linarith

private lemma exists_large_nat_linear_bounds {α θ δ b₁ b₂ : ℝ}
    (hα : 0 < α) (hθ : 0 ≤ θ) (hδ : 0 < δ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∃ k : ℕ, 1 ≤ k ∧
      let z : ℝ := (2 * Real.pi * k + θ) / α
      Real.exp (-δ * z) < b₁ ∧ 1 / z < b₂ := by
  have hlin : Tendsto (fun k : ℕ ↦ (2 * Real.pi * (k : ℝ) + θ) / α) atTop atTop :=
    (tendsto_atTop_add_const_right atTop θ
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))).atTop_div_const hα
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp
    (Real.tendsto_exp_atBot.comp (hlin.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)))) b₁ hb₁
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (tendsto_const_nhds.div_atTop hlin)) b₂ hb₂
  let k : ℕ := max N₁ (max N₂ 1)
  have hk1 : 1 ≤ k := (le_max_right N₂ 1).trans ((le_max_right N₁ _).trans le_rfl)
  refine ⟨k, hk1, ?_⟩
  dsimp only
  have h1 := hN₁ k (le_max_left N₁ _)
  have h2 := hN₂ k ((le_max_left N₂ 1).trans (le_max_right N₁ _))
  rw [Real.dist_eq, sub_zero, Function.comp_apply, abs_of_pos (Real.exp_pos _)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos zero_lt_one (div_pos (by positivity) hα))] at h2
  exact ⟨h1, h2⟩

private lemma corner_tail_lt (C c0norm κ δ_gap u0α γ_sub z : ℝ)
    (hz_pos : 0 < z) (hκ_pos : 0 < κ) (hC_nonneg : 0 ≤ C) (hc0_nonneg : 0 ≤ c0norm)
    (hb1 : Real.exp (-δ_gap * z) < κ / (64 * (c0norm + 6)))
    (hb2 : 1 / z < κ / (16 * (C + 1)))
    (hexp_split : Real.exp (γ_sub * z) = Real.exp (u0α * z) * Real.exp (-δ_gap * z)) :
    C * Real.exp (u0α * z) / z ^ 2 + (c0norm + 5) * Real.exp (γ_sub * z) / z <
      (κ / 4) * Real.exp (u0α * z) / z := by
  have h1 : C / z < κ / 8 := by
    have hstep : 1 / z * (C + 1) < κ / (16 * (C + 1)) * (C + 1) :=
      mul_lt_mul_of_pos_right hb2 (by linarith)
    have hstep2 : (C + 1) / z < κ / 16 := by
      have hC1 : (C + 1 : ℝ) ≠ 0 := by linarith
      calc (C + 1) / z = 1 / z * (C + 1) := by ring
        _ < κ / (16 * (C + 1)) * (C + 1) := hstep
        _ = κ / 16 := by field_simp [hC1]
    have hstep3 : C / z ≤ (C + 1) / z := div_le_div_of_nonneg_right (by linarith) hz_pos.le
    linarith
  have h2 : (c0norm + 5) * Real.exp (-δ_gap * z) < κ / 8 := by
    rw [div_mul_eq_div_div] at hb1
    have hstep : Real.exp (-δ_gap * z) * (c0norm + 6) < κ / 64 :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < c0norm + 6)).mp hb1
    nlinarith [Real.exp_pos (-δ_gap * z)]
  have hpos_ez : 0 < Real.exp (u0α * z) / z := div_pos (Real.exp_pos _) hz_pos
  have hterm1 : C * Real.exp (u0α * z) / z ^ 2 < (κ / 8) * Real.exp (u0α * z) / z := by
    calc C * Real.exp (u0α * z) / z ^ 2 = (C / z) * (Real.exp (u0α * z) / z) := by ring
      _ < (κ / 8) * (Real.exp (u0α * z) / z) := mul_lt_mul_of_pos_right h1 hpos_ez
      _ = (κ / 8) * Real.exp (u0α * z) / z := by ring
  have hterm2 : (c0norm + 5) * Real.exp (γ_sub * z) / z < (κ / 8) * Real.exp (u0α * z) / z := by
    rw [hexp_split]
    calc (c0norm + 5) * (Real.exp (u0α * z) * Real.exp (-δ_gap * z)) / z
        = ((c0norm + 5) * Real.exp (-δ_gap * z)) * (Real.exp (u0α * z) / z) := by ring
      _ < (κ / 8) * (Real.exp (u0α * z) / z) := mul_lt_mul_of_pos_right h2 hpos_ez
      _ = (κ / 8) * Real.exp (u0α * z) / z := by ring
  have hq : (κ / 8) * Real.exp (u0α * z) / z + (κ / 8) * Real.exp (u0α * z) / z =
      (κ / 4) * Real.exp (u0α * z) / z := by ring
  linarith

private lemma localizedCorner_leading_lower (c₀ : ℂ) (θ₀ α u0α γ_sub δ_gap κ z : ℝ) (k : ℕ)
    (hz_pos : 0 < z) (hκ_pos : 0 < κ) (hα_pos : 0 < α) (hu0α_pos : 0 < u0α)
    (hκ_def : κ = |(c₀ * ((Real.cos θ₀ : ℂ) + Complex.I * (Real.sin θ₀ : ℂ))).re|)
    (hz_mul_α : z * α = 2 * Real.pi * k + θ₀)
    (hγ_le : α ≤ γ_sub) (hδ_def : δ_gap = u0α - γ_sub)
    (hb1 : Real.exp (-δ_gap * z) < κ / (64 * (‖c₀‖ + 6))) :
    (κ / 4) * Real.exp (u0α * z) / z ≤
      |(c₀ * Complex.cosh ((z : ℂ) * ((u0α : ℂ) + Complex.I * (α : ℂ))) / (z : ℂ)).re| := by
  have hcos_zα : Real.cos (z * α) = Real.cos θ₀ := by
    rw [hz_mul_α, show 2 * Real.pi * k + θ₀ = θ₀ + k * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  have hsin_zα : Real.sin (z * α) = Real.sin θ₀ := by
    rw [hz_mul_α, show 2 * Real.pi * k + θ₀ = θ₀ + k * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]
  have hcosh_expand : (c₀ * Complex.cosh ((z : ℂ) * ((u0α : ℂ) + Complex.I * (α : ℂ)))).re =
      (c₀ * ((Real.cos θ₀ : ℂ) + Complex.I * (Real.sin θ₀ : ℂ))).re * Real.cosh (u0α * z) -
        (c₀ * ((Real.sin θ₀ : ℂ) * Complex.I)).re * Real.exp (-u0α * z) := by
    have harg : (z : ℂ) * ((u0α : ℂ) + Complex.I * (α : ℂ)) =
        (((u0α * z : ℝ) : ℂ)) + Complex.I * (((z * α : ℝ) : ℂ)) := by push_cast; ring
    rw [harg, Complex.cosh_add, mul_comm Complex.I _, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hcos_zα, hsin_zα]
    have hexp_diff : Real.cosh (u0α * z) - Real.sinh (u0α * z) = Real.exp (-u0α * z) := by
      rw [Real.cosh_eq, Real.sinh_eq, neg_mul]; ring
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination -(-c₀.im * Real.sin θ₀) * hexp_diff
  rw [Complex.div_ofReal_re, abs_div, abs_of_pos hz_pos, hcosh_expand]
  have hmain_ge : (κ / 2) * Real.exp (u0α * z) ≤
      |(c₀ * ((Real.cos θ₀ : ℂ) + Complex.I * (Real.sin θ₀ : ℂ))).re * Real.cosh (u0α * z)| := by
    rw [abs_mul, abs_of_pos (Real.cosh_pos _), ← hκ_def]
    have hcosh_ge : Real.exp (u0α * z) / 2 ≤ Real.cosh (u0α * z) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(u0α * z))]
    calc (κ / 2) * Real.exp (u0α * z) = κ * (Real.exp (u0α * z) / 2) := by ring
      _ ≤ κ * Real.cosh (u0α * z) := mul_le_mul_of_nonneg_left hcosh_ge hκ_pos.le
  have hrem_exp : |(c₀ * ((Real.sin θ₀ : ℂ) * Complex.I)).re * Real.exp (-u0α * z)| ≤
      ‖c₀‖ * Real.exp (γ_sub * z) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |(c₀ * ((Real.sin θ₀ : ℂ) * Complex.I)).re| ≤ ‖c₀‖ := by
      calc |(c₀ * ((Real.sin θ₀ : ℂ) * Complex.I)).re|
          ≤ ‖c₀ * ((Real.sin θ₀ : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
        _ = ‖c₀‖ * (|Real.sin θ₀| * 1) := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
        _ ≤ ‖c₀‖ * (1 * 1) := by gcongr; exact Real.abs_sin_le_one _
        _ = ‖c₀‖ := by ring
    exact mul_le_mul h1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hz_pos.le))
      (Real.exp_pos _).le (norm_nonneg _)
  have hsub_abs := abs_sub_abs_le_abs_sub
    ((c₀ * ((Real.cos θ₀ : ℂ) + Complex.I * (Real.sin θ₀ : ℂ))).re * Real.cosh (u0α * z))
    ((c₀ * ((Real.sin θ₀ : ℂ) * Complex.I)).re * Real.exp (-u0α * z))
  have hrem_le : ‖c₀‖ * Real.exp (γ_sub * z) ≤ (κ / 4) * Real.exp (u0α * z) := by
    rw [show Real.exp (γ_sub * z) = Real.exp (u0α * z) * Real.exp (-δ_gap * z) by
      rw [← Real.exp_add]; congr 1; rw [hδ_def]; ring]
    rw [div_mul_eq_div_div] at hb1
    have hstep : Real.exp (-δ_gap * z) * (‖c₀‖ + 6) < κ / 64 :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖c₀‖ + 6)).mp hb1
    have h1 : ‖c₀‖ * Real.exp (-δ_gap * z) ≤ κ / 4 := by
      nlinarith [Real.exp_pos (-δ_gap * z), norm_nonneg c₀]
    calc ‖c₀‖ * (Real.exp (u0α * z) * Real.exp (-δ_gap * z))
        = (‖c₀‖ * Real.exp (-δ_gap * z)) * Real.exp (u0α * z) := by ring
      _ ≤ (κ / 4) * Real.exp (u0α * z) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hnum_ge : (κ / 4) * Real.exp (u0α * z) ≤
      |(c₀ * ((Real.cos θ₀ : ℂ) + Complex.I * (Real.sin θ₀ : ℂ))).re * Real.cosh (u0α * z) -
        (c₀ * ((Real.sin θ₀ : ℂ) * Complex.I)).re * Real.exp (-u0α * z)| := by linarith
  exact div_le_div_of_nonneg_right hnum_ge hz_pos.le

private lemma localizedCorner_error_bound (ω α C z : ℝ) (u : ℝ → ℝ)
    (hω1 : 0 < ω) (hω2 : ω < 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hz_pos : 0 < z)
    (hu_cont : Continuous u)
    (hmatch : ∀ s ∈ Set.Icc α 1, u s = 1 + cornerSlope ω * (s - 1))
    (hu0_le : |u 0| ≤ max (1 - cornerSlope ω) α)
    (hC_ibp : ‖(∫ s in (0 : ℝ)..α, complexKernel u z s) - (ibpTerm u z α - ibpTerm u z 0)‖ ≤
      C * Real.exp ((1 + cornerSlope ω * (α - 1)) * z) / z ^ 2) :
    let m : ℝ := cornerSlope ω
    let u0α : ℝ := 1 + m * (α - 1)
    let γ_sub : ℝ := max (1 - m) α
    let c₀ : ℂ := 1 / (((deriv u α : ℝ) : ℂ) + Complex.I) - 1 / ((m : ℂ) + Complex.I)
    ∃ err_real : ℝ,
      (squareGeneratingLHS u z - squareGeneratingLHS (fun s ↦ 1 + m * (s - 1)) z) +
        upertRemainder ω m z =
        (c₀ * Complex.cosh ((z : ℂ) * ((u0α : ℂ) + Complex.I * (α : ℂ))) / (z : ℂ)).re + err_real ∧
      |err_real| ≤ C * Real.exp (u0α * z) / z ^ 2 + (‖c₀‖ + 5) * Real.exp (γ_sub * z) / z := by
  dsimp only
  set m : ℝ := cornerSlope ω
  set u0α : ℝ := 1 + m * (α - 1)
  set γ_sub : ℝ := max (1 - m) α
  set c₀ : ℂ := 1 / (((deriv u α : ℝ) : ℂ) + Complex.I) - 1 / ((m : ℂ) + Complex.I)
  have hm_lt_one : m < 1 := by
    rw [show m = Real.sqrt ((1 - ω) / (1 + ω)) from rfl,
      Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]; linarith
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm_lt_one
  have hγ_sub_pos : 0 < γ_sub := lt_of_lt_of_le h1m_pos (le_max_left _ _)
  have huα : u α = u0α := hmatch α (Set.left_mem_Icc.mpr hα.2.le)
  let ζα : ℂ := (u0α : ℂ) + Complex.I * (α : ℂ)
  let T₀ : ℂ := ccoshSubCos z ((1 - m : ℝ) : ℂ) / ((z : ℂ) * ((m : ℂ) + Complex.I))
  let Tα₀ : ℂ := ccoshSubCos z ζα / ((z : ℂ) * ((m : ℂ) + Complex.I))
  let errC : ℂ := ((∫ s in (0 : ℝ)..α, complexKernel u z s) - (ibpTerm u z α - ibpTerm u z 0)) -
    (c₀ * Complex.cos ((z : ℂ) * ζα) / (z : ℂ)) - (ibpTerm u z 0 - T₀)
  refine ⟨errC.re + upertRemainder ω m z, ?_, ?_⟩
  · have hint_u : IntervalIntegrable (fun s ↦
        Real.cos (z * s) * Real.sinh (z * u s)
          + Real.sin (z * u s) * Real.cosh (z * s)) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hint_u₀ : IntervalIntegrable (fun s ↦
        Real.cos (z * s) * Real.sinh (z * (1 + m * (s - 1))) +
          Real.sin (z * (1 + m * (s - 1))) * Real.cosh (z * s)) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hα_mem : α ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨hα.1.le, hα.2.le⟩
    have hsplit_int : squareGeneratingLHS u z - squareGeneratingLHS (fun s ↦ 1 + m * (s - 1)) z =
        (∫ s in (0 : ℝ)..α,
          (Real.cos (z * s) * Real.sinh (z * u s) + Real.sin (z * u s) * Real.cosh (z * s))) -
        (∫ s in (0 : ℝ)..α,
          (Real.cos (z * s) * Real.sinh (z * (1 + m * (s - 1))) +
            Real.sin (z * (1 + m * (s - 1))) * Real.cosh (z * s))) := by
      dsimp only [squareGeneratingLHS]
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_u.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hα_mem))
          (hint_u.mono_set (Set.uIcc_subset_uIcc hα_mem Set.right_mem_uIcc)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_u₀.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hα_mem))
          (hint_u₀.mono_set (Set.uIcc_subset_uIcc hα_mem Set.right_mem_uIcc))]
      have htail : ∫ s in α..1,
          (Real.cos (z * s) * Real.sinh (z * u s) + Real.sin (z * u s) * Real.cosh (z * s)) =
          ∫ s in α..1,
            (Real.cos (z * s) * Real.sinh (z * (1 + m * (s - 1))) +
              Real.sin (z * (1 + m * (s - 1))) * Real.cosh (z * s)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hα.2.le] at hs; rw [hmatch s hs]
      rw [htail]; ring
    have hdiff_α : squareGeneratingLHS u z - squareGeneratingLHS (fun s ↦ 1 + m * (s - 1)) z =
        (∫ s in (0 : ℝ)..α, complexKernel u z s).re - (Tα₀ - T₀).re := by
      rw [hsplit_int, re_integral_complexKernel u z 0 α hu_cont,
        ← re_integral_complexKernel (fun s ↦ 1 + m * (s - 1)) z 0 α (by fun_prop),
        integral_complexKernel_linearAnsatz m hz_pos.ne' 0 α]
      congr 1; dsimp only [Tα₀, T₀, ζα, u0α]
      rw [show (((1 + m * (0 - 1) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) = ((1 - m : ℝ) : ℂ) by
        push_cast; ring, sub_div]
    have hc_eq : (c₀ * Complex.cosh ((z : ℂ) * ζα) / (z : ℂ)) -
        (c₀ * Complex.cos ((z : ℂ) * ζα) / (z : ℂ)) = ibpTerm u z α - Tα₀ := by
      have h1 : (((deriv u α : ℝ) : ℂ) + Complex.I) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this
      have h2 : ((m : ℂ) + Complex.I) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this
      dsimp only [ibpTerm, Tα₀, ccoshSubCos, ζα, c₀]; rw [huα]
      field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne', h1, h2]
    have hc_re := congrArg Complex.re hc_eq
    simp only [Complex.sub_re] at hc_re
    rw [hdiff_α]; dsimp only [errC]; simp only [Complex.sub_re]; linarith
  · have hcos_u₀α_norm : ‖c₀ * Complex.cos ((z : ℂ) * ζα) / (z : ℂ)‖ ≤
        ‖c₀‖ * Real.exp (γ_sub * z) / z := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_pos]
      have hcos_le : ‖Complex.cos ((z : ℂ) * ζα)‖ ≤ Real.exp (γ_sub * z) := by
        rw [Complex.cos, norm_div, Complex.norm_ofNat]
        have h1 : ‖Complex.exp ((z : ℂ) * ζα * Complex.I)‖ ≤ Real.exp (γ_sub * z) := by
          rw [Complex.norm_exp, show ((z : ℂ) * ζα * Complex.I).re = (-α) * z by simp [ζα]; ring]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by linarith [hα.1, le_max_right (1 - m) α]) hz_pos.le)
        have h2 : ‖Complex.exp (-((z : ℂ) * ζα) * Complex.I)‖ ≤ Real.exp (γ_sub * z) := by
          rw [Complex.norm_exp, show (-((z : ℂ) * ζα) * Complex.I).re = α * z by simp [ζα]; ring]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right (1 - m) α) hz_pos.le)
        linarith [norm_add_le (Complex.exp ((z : ℂ) * ζα * Complex.I))
          (Complex.exp (-((z : ℂ) * ζα) * Complex.I))]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcos_le (norm_nonneg c₀))
        hz_pos.le
    have hF0_sub_norm : ‖ibpTerm u z 0 - T₀‖ ≤ 4 * Real.exp (γ_sub * z) / z := by
      have hre0 : |((u 0 : ℂ) + Complex.I * ((0 : ℝ) : ℂ)).re| ≤ γ_sub := by
        simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re]; exact hu0_le
      have him0 : |((u 0 : ℂ) + Complex.I * ((0 : ℝ) : ℂ)).im| ≤ γ_sub := by
        simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_im, abs_zero]
        exact hγ_sub_pos.le
      have hre1m : |((1 - m : ℝ) : ℂ).re| ≤ γ_sub := by
        rw [Complex.ofReal_re, abs_of_pos h1m_pos]; exact le_max_left (1 - m) α
      have him1m : |((1 - m : ℝ) : ℂ).im| ≤ γ_sub := by
        rw [Complex.ofReal_im, abs_zero]; exact hγ_sub_pos.le
      have h1 := norm_div_z_slope_le (d_val := deriv u 0) hz_pos
        (norm_cosh_cos_sinh_sin_le hz_pos.le hre0 him0).1
      have h2 := norm_div_z_slope_le (d_val := m) hz_pos
        (norm_cosh_cos_sinh_sin_le hz_pos.le hre1m him1m).1
      have htri := norm_sub_le (ibpTerm u z 0) T₀
      dsimp only [ibpTerm, T₀] at htri ⊢
      have hsum0 : 2 * Real.exp (γ_sub * z) / z + 2 * Real.exp (γ_sub * z) / z =
          4 * Real.exp (γ_sub * z) / z := by ring
      linarith
    have hrem_R_abs : |upertRemainder ω m z| ≤ Real.exp (γ_sub * z) / z := by
      dsimp only [upertRemainder]
      rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (mul_pos two_pos hz_pos)]
      have hsqrt_le : Real.sqrt (1 - ω ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_iff]; exact ⟨zero_le_one, by nlinarith⟩
      have hdiff_le : |Real.cos ((1 - m) * z) - Real.cosh ((1 - m) * z)| ≤
          2 * Real.exp (γ_sub * z) := by
        have hcos1 : |Real.cos ((1 - m) * z)| ≤ Real.exp (γ_sub * z) :=
          (Real.abs_cos_le_one _).trans (Real.one_le_exp (mul_nonneg hγ_sub_pos.le hz_pos.le))
        have hcosh1 : |Real.cosh ((1 - m) * z)| ≤ Real.exp (γ_sub * z) := by
          rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
          have h1 : Real.exp ((1 - m) * z) ≤ Real.exp (γ_sub * z) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left (1 - m) α) hz_pos.le)
          have h2 : Real.exp (-((1 - m) * z)) ≤ Real.exp (γ_sub * z) :=
            Real.exp_le_exp.mpr (by nlinarith [h1m_pos, hγ_sub_pos])
          linarith
        linarith [abs_sub (Real.cos ((1 - m) * z)) (Real.cosh ((1 - m) * z))]
      calc Real.sqrt (1 - ω ^ 2) * |Real.cos ((1 - m) * z) - Real.cosh ((1 - m) * z)| / (2 * z)
          ≤ 1 * (2 * Real.exp (γ_sub * z)) / (2 * z) := by gcongr
        _ = Real.exp (γ_sub * z) / z := by ring
    have hnorm : ‖errC‖ ≤
        ‖(∫ s in (0 : ℝ)..α, complexKernel u z s) - (ibpTerm u z α - ibpTerm u z 0)‖ +
          ‖c₀ * Complex.cos ((z : ℂ) * ζα) / (z : ℂ)‖ + ‖ibpTerm u z 0 - T₀‖ := by
      dsimp only [errC]
      linarith [norm_sub_le ((∫ s in (0 : ℝ)..α, complexKernel u z s) -
        (ibpTerm u z α - ibpTerm u z 0) - c₀ * Complex.cos ((z : ℂ) * ζα) / (z : ℂ))
        (ibpTerm u z 0 - T₀),
        norm_sub_le ((∫ s in (0 : ℝ)..α, complexKernel u z s) - (ibpTerm u z α - ibpTerm u z 0))
          (c₀ * Complex.cos ((z : ℂ) * ζα) / (z : ℂ))]
    have hsum1 : ‖c₀‖ * Real.exp (γ_sub * z) / z + 4 * Real.exp (γ_sub * z) / z =
        (‖c₀‖ + 4) * Real.exp (γ_sub * z) / z := by ring
    have hsum2 : (‖c₀‖ + 4) * Real.exp (γ_sub * z) / z + Real.exp (γ_sub * z) / z =
        (‖c₀‖ + 5) * Real.exp (γ_sub * z) / z := by ring
    linarith [abs_add_le errC.re (upertRemainder ω m z), Complex.abs_re_le_norm errC,
      hC_ibp, hcos_u₀α_norm, hF0_sub_norm, hrem_R_abs]

/-- Non-existence of localized corner-matched solutions for $\omega \in (0, 1)$ (lines 1715–1725
of `GT_JElas2023b.tex`): there does not exist a smooth function $u$ matching
$u_0(s) = 1 + m(\omega)(s-1)$ on $[\alpha, 1]$ ($0 < \alpha < 1$) with $u'(\alpha) \ne m(\omega)$,
$|u(0)| \le \max(1 - m(\omega), \alpha)$, and $|u(s)| \le u_0(\alpha)$ on $[0, \alpha]$ that
solves `\eqref{genf1}` for all $z \ne 0$. -/
theorem not_exists_localizedCornerPerturbation_squareGeneratingEq {ω : ℝ}
    (hω1 : 0 < ω) (hω2 : ω < 1) :
    ¬ ∃ (u : ℝ → ℝ) (α : ℝ),
      ContDiff ℝ 3 u ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ s ∈ Set.Icc α 1, u s = 1 + cornerSlope ω * (s - 1)) ∧
      deriv u α ≠ cornerSlope ω ∧
      |u 0| ≤ max (1 - cornerSlope ω) α ∧
      (∀ s ∈ Set.Icc (0 : ℝ) α, |u s| ≤ 1 + cornerSlope ω * (α - 1)) ∧
      ∀ z : ℝ, z ≠ 0 → squareGeneratingLHS u z = squareGeneratingRHS ω z := by
  rintro ⟨u, α, hu_c3, hα, hmatch, hslope_ne, hu0_le, hbound_α, heq⟩
  set m : ℝ := cornerSlope ω
  set u0α : ℝ := 1 + m * (α - 1)
  set γ_sub : ℝ := max (1 - m) α
  set δ_gap : ℝ := u0α - γ_sub
  set c₀ : ℂ := 1 / (((deriv u α : ℝ) : ℂ) + Complex.I) - 1 / ((m : ℂ) + Complex.I)
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hm_lt_one : m < 1 := by
    rw [show m = Real.sqrt ((1 - ω) / (1 + ω)) from rfl,
      Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]; linarith
  have hu0α_gt_1m : 1 - m < u0α := by dsimp only [u0α]; nlinarith [hα.1]
  have hu0α_gt_α : α < u0α := by dsimp only [u0α]; nlinarith [hα.2, sub_pos.mpr hm_lt_one]
  have hu0α_pos : 0 < u0α := by linarith [hα.1]
  have hδ_gap : 0 < δ_gap := sub_pos.mpr (max_lt hu0α_gt_1m hu0α_gt_α)
  obtain ⟨C, hC_nonneg, hC_ibp⟩ := complex_integral_ibp_bound hα.1.le hu_c3 hbound_α
    (fun s hs ↦ by rw [abs_of_nonneg hs.1]; exact hs.2.trans hu0α_gt_α.le)
  have hc₀_ne : c₀ ≠ 0 := by
    intro hc0; dsimp only [c₀] at hc0
    rw [sub_eq_zero, one_div, one_div, inv_inj] at hc0
    have hre := congrArg Complex.re hc0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero] at hre
    exact hslope_ne hre
  obtain ⟨θ₀, hθ₀_nonneg, hθ₀_ne⟩ : ∃ θ₀ : ℝ, 0 ≤ θ₀ ∧
      (c₀ * ((Real.cos θ₀ : ℂ) + Complex.I * (Real.sin θ₀ : ℂ))).re ≠ 0 := by
    by_cases hre0 : c₀.re = 0
    · refine ⟨Real.pi / 2, by positivity, ?_⟩
      simp only [Real.cos_pi_div_two, Complex.ofReal_zero, Real.sin_pi_div_two, Complex.ofReal_one,
        mul_one, zero_add, Complex.mul_re, hre0, Complex.I_re, mul_zero, Complex.I_im]
      intro him0; exact hc₀_ne (Complex.ext hre0 (by simpa using him0))
    · exact ⟨0, le_rfl, by simpa using hre0⟩
  set κ : ℝ := |(c₀ * ((Real.cos θ₀ : ℂ) + Complex.I * (Real.sin θ₀ : ℂ))).re|
  have hκ_pos : 0 < κ := abs_pos.mpr hθ₀_ne
  obtain ⟨k, _, hb1, hb2⟩ := exists_large_nat_linear_bounds hα.1 hθ₀_nonneg hδ_gap
    (div_pos hκ_pos (by positivity : (0 : ℝ) < 64 * (‖c₀‖ + 6)))
    (div_pos hκ_pos (by linarith : (0 : ℝ) < 16 * (C + 1)))
  set z : ℝ := (2 * Real.pi * k + θ₀) / α
  have hz_pos : 0 < z := div_pos (by positivity) hα.1
  have hz_mul_α : z * α = 2 * Real.pi * k + θ₀ := div_mul_cancel₀ _ hα.1.ne'
  obtain ⟨err_real, hdecomp, herr_bound⟩ := localizedCorner_error_bound ω α C z u hω1 hω2
    hα hz_pos hu_c3.continuous hmatch hu0_le (hC_ibp z hz_pos)
  have hzero : (squareGeneratingLHS u z - squareGeneratingLHS (fun s ↦ 1 + m * (s - 1)) z) +
      upertRemainder ω m z = 0 := by
    have h1 := heq z hz_pos.ne'
    have h2 := squareGeneratingLHS_linearAnsatz_cornerSlope (by linarith : -1 < ω) hω2.le hz_pos.ne'
    linear_combination h1 - h2
  have hlead := localizedCorner_leading_lower c₀ θ₀ α u0α γ_sub δ_gap κ z k
    hz_pos hκ_pos hα.1 hu0α_pos rfl hz_mul_α (le_max_right _ _) rfl hb1
  have hexp_split : Real.exp (γ_sub * z) = Real.exp (u0α * z) * Real.exp (-δ_gap * z) := by
    rw [← Real.exp_add]; congr 1
    have hδ_eq : δ_gap = u0α - γ_sub := rfl
    rw [hδ_eq]; ring
  have htail := corner_tail_lt C ‖c₀‖ κ δ_gap u0α γ_sub z
    hz_pos hκ_pos hC_nonneg (norm_nonneg c₀) hb1 hb2 hexp_split
  rw [hdecomp] at hzero
  have hcontra : |(c₀ * Complex.cosh ((z : ℂ) * ((u0α : ℂ) + Complex.I * (α : ℂ))) / (z : ℂ)).re| =
      |err_real| := by
    rw [show (c₀ * Complex.cosh ((z : ℂ) * ((u0α : ℂ) + Complex.I * (α : ℂ))) / (z : ℂ)).re =
      -err_real by linear_combination hzero, abs_neg]
  linarith

end GeneratingFunction

end Papers.arxiv_2301_01870
