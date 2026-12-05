/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Characterization of entire
   solutions of systems of quadratic trinomial difference and partial differential difference
   equations in $\mathbb{C}^n$", arXiv:2311.00011, https://arxiv.org/abs/2311.00011. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00011.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Examples 3.1 and 3.2 for Quadratic Trinomial Difference Systems

This module formalizes Examples 3.1 and 3.2 of `arXiv:2311.00011` (`main.tex`, Section 3) for the
system of quadratic trinomial difference equations `\eqref{e2.1}` in $\mathbb{C}^n$:

* `Papers.arxiv_2311_00011.trinomialA1_two`, `Papers.arxiv_2311_00011.trinomialA2_two`:
  closed-form evaluation of $A_1(2), A_2(2)$ used in Example 3.2.
* `Papers.arxiv_2311_00011.example_trinomial_difference_case1`:
  verification of Example 3.1 ($n = 2$, $w = 3$, Case (i)).
* `Papers.arxiv_2311_00011.example_trinomial_difference_case2`,
  `Papers.arxiv_2311_00011.example_trinomial_difference_case2_concrete`,
  `Papers.arxiv_2311_00011.example_trinomial_difference_case2_literal_counterexample`:
  verification of Example 3.2 ($n = 3$, $w = 2$, Case (ii)(a)) for $c$-periodic $\Phi, \Psi$, and a
  concrete counterexample at $z = 0$ for the unshifted polynomials in the source statement.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2311_00011

/-! ### Section 3: Examples 3.1 and 3.2 -/

private lemma complex_sqrt_ofReal_pos {r : ℝ} (hr : 0 < r) :
    Complex.sqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  have hsq : Complex.sqrt (r : ℂ) ^ 2 = (Real.sqrt r : ℂ) ^ 2 := by
    rw [Complex.sq_sqrt, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hre := Complex.sqrt_re_nonneg (r : ℂ)
    rw [h] at hre; simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith [Real.sqrt_pos.mpr hr]

private lemma complex_sqrt_four : Complex.sqrt (4 : ℂ) = 2 := by
  have h := complex_sqrt_ofReal_pos (show (0 : ℝ) < 4 by norm_num)
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [h4] using h

private lemma complex_sqrt_neg_one : Complex.sqrt (-1 : ℂ) = Complex.I := by
  have hsq : Complex.sqrt (-1 : ℂ) ^ 2 = Complex.I ^ 2 := by rw [Complex.sq_sqrt, Complex.I_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso; have him := Complex.sqrt_im_nonneg (z := (-1 : ℂ)) (by simp)
    rw [h] at him; simp at him; norm_num at him

private lemma inv_two_mul_sqrt_three : 1 / (2 * Complex.sqrt (3 : ℂ)) = (Real.sqrt 3 : ℂ) / 6 := by
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, complex_sqrt_ofReal_pos (by norm_num)]
  calc 1 / (2 * (Real.sqrt 3 : ℂ))
      = (Real.sqrt 3 : ℂ) / (2 * (Real.sqrt 3 : ℂ) ^ 2) := by field_simp [hs3]
    _ = (Real.sqrt 3 : ℂ) / 6 := by rw [hsq3]; ring

/-- Closed-form value $A_1(2) = -\frac{3 - \sqrt{3}}{6}$ used in Example 3.2. -/
theorem trinomialA1_two :
    trinomialA1 2 = -((3 : ℂ) - (Real.sqrt 3 : ℂ)) / 6 := by
  rw [trinomialA1_def, show (1 : ℂ) + 2 = 3 by norm_num, show (1 : ℂ) - 2 = -1 by norm_num,
    inv_two_mul_sqrt_three, complex_sqrt_neg_one]
  calc (Real.sqrt 3 : ℂ) / 6 + 1 / (2 * Complex.I * Complex.I)
      = (Real.sqrt 3 : ℂ) / 6 + 1 / (2 * Complex.I ^ 2) := by ring
    _ = -((3 : ℂ) - (Real.sqrt 3 : ℂ)) / 6 := by rw [Complex.I_sq]; ring

/-- Closed-form value $A_2(2) = \frac{3 + \sqrt{3}}{6}$ used in Example 3.2. -/
theorem trinomialA2_two :
    trinomialA2 2 = ((3 : ℂ) + (Real.sqrt 3 : ℂ)) / 6 := by
  rw [trinomialA2_def, show (1 : ℂ) + 2 = 3 by norm_num, show (1 : ℂ) - 2 = -1 by norm_num,
    inv_two_mul_sqrt_three, complex_sqrt_neg_one]
  calc (Real.sqrt 3 : ℂ) / 6 - 1 / (2 * Complex.I * Complex.I)
      = (Real.sqrt 3 : ℂ) / 6 - 1 / (2 * Complex.I ^ 2) := by ring
    _ = ((3 : ℂ) + (Real.sqrt 3 : ℂ)) / 6 := by rw [Complex.I_sq]; ring

/-- **Example 3.1** (`arXiv:2311.00011`, Section 3): for $n = 2$, $w = 3$, $\xi_1 = \xi_2 = 1$,
$c = (\pi i, \pi i)$, $d_1 = \pi i$, $d_2 = -\pi i$, and
$g_j(z) = z_1 + z_2 + (z_1 - z_2)^3 + d_j$, the pair
$$f(z) = \frac{1}{2\sqrt{2}} e^{\frac{1}{2}[z_1 + z_2 + (z_1 - z_2)^3 + d_1]}, \qquad
g(z) = \frac{1}{2\sqrt{2}} e^{\frac{1}{2}[z_1 + z_2 + (z_1 - z_2)^3 + d_2]}$$
is transcendental entire of finite order, satisfies the Case (i) relations of Theorem `\ref{t1}`,
and solves the quadratic trinomial difference system `\eqref{e2.1}`. -/
theorem example_trinomial_difference_case1 :
    let w : ℂ := 3
    let c : Fin 2 → ℂ := ![Complex.I * Real.pi, Complex.I * Real.pi]
    let d₁ : ℂ := Complex.I * Real.pi
    let d₂ : ℂ := -(Complex.I * Real.pi)
    let Φ : MvPolynomial (Fin 2) ℂ := (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 3
    let g₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 + Φ + MvPolynomial.C d₁
    let g₂ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 + Φ + MvPolynomial.C d₂
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦
      1 / (2 * Complex.sqrt 2) *
        Complex.exp ((z 0 + z 1 + (z 0 - z 1) ^ 3 + d₁) / 2)
    let g : (Fin 2 → ℂ) → ℂ := fun z ↦
      1 / (2 * Complex.sqrt 2) *
        Complex.exp ((z 0 + z 1 + (z 0 - z 1) ^ 3 + d₂) / 2)
    w ≠ 0 ∧ w ^ 2 ≠ 1 ∧
    IsShiftPeriodicPoly c Φ ∧
    (trinomialA1 w * 1 + trinomialA2 w * (1 : ℂ)⁻¹) / Complex.sqrt 2 = 1 / (2 * Complex.sqrt 2) ∧
    Complex.exp (∑ j : Fin 2, (1 : ℂ) * c j) =
      ((trinomialA2 w * 1 + trinomialA1 w * (1 : ℂ)⁻¹) *
        (trinomialA2 w * 1 + trinomialA1 w * (1 : ℂ)⁻¹)) /
      ((trinomialA1 w * 1 + trinomialA2 w * (1 : ℂ)⁻¹) *
        (trinomialA1 w * 1 + trinomialA2 w * (1 : ℂ)⁻¹)) ∧
    Complex.exp (d₁ - d₂) =
      ((trinomialA2 w * 1 + trinomialA1 w * (1 : ℂ)⁻¹) *
        (trinomialA1 w * 1 + trinomialA2 w * (1 : ℂ)⁻¹)) /
      ((trinomialA1 w * 1 + trinomialA2 w * (1 : ℂ)⁻¹) *
        (trinomialA2 w * 1 + trinomialA1 w * (1 : ℂ)⁻¹)) ∧
    Complex.IsTranscendentalEntireOn f ∧
    Complex.IsTranscendentalEntireOn g ∧
    Complex.IsFiniteOrderOn f ∧
    Complex.IsFiniteOrderOn g ∧
    (∀ z : Fin 2 → ℂ,
      f z ^ 2 + 2 * w * f z * g (z + c) + g (z + c) ^ 2 =
        Complex.exp (MvPolynomial.eval z g₁)) ∧
    (∀ z : Fin 2 → ℂ,
      g z ^ 2 + 2 * w * g z * f (z + c) + f (z + c) ^ 2 =
        Complex.exp (MvPolynomial.eval z g₂)) := by
  intro w c d₁ d₂ Φ g₁ g₂ f g
  have hw0 : w ≠ 0 := by norm_num [w]
  have hw1 : w ^ 2 ≠ 1 := by norm_num [w]
  have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
  have h2ne : Complex.sqrt 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq2; norm_num at hsq2
  have h1w : (1 : ℂ) + w = 4 := by norm_num [w]
  have hA_sum : trinomialA1 w * 1 + trinomialA2 w * (1 : ℂ)⁻¹ = 1 / 2 := by
    rw [trinomialA1_def, trinomialA2_def, h1w, complex_sqrt_four]; ring
  have hA_swap : trinomialA2 w * 1 + trinomialA1 w * (1 : ℂ)⁻¹ = 1 / 2 := by
    rw [trinomialA1_def, trinomialA2_def, h1w, complex_sqrt_four]; ring
  have hΦ_per : IsShiftPeriodicPoly c Φ := fun z ↦ by
    simp only [Φ, c, map_pow, map_sub, MvPolynomial.eval_X, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  let P₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (1 / 2 : ℂ) * g₁
  let P₂ : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (1 / 2 : ℂ) * g₂
  have hP₁_nc : ∀ a : ℂ, P₁ ≠ MvPolynomial.C a := by
    intro a ha
    have h0 := congrArg (MvPolynomial.eval ![0, 0]) ha
    have h1 := congrArg (MvPolynomial.eval ![1, 1]) ha
    simp only [P₁, g₁, Φ, map_mul, map_add, map_pow, map_sub, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h10 : (1 : ℂ) = 0 := by linear_combination h1 - h0
    norm_num at h10
  have hP₂_nc : ∀ a : ℂ, P₂ ≠ MvPolynomial.C a := by
    intro a ha
    have h0 := congrArg (MvPolynomial.eval ![0, 0]) ha
    have h1 := congrArg (MvPolynomial.eval ![1, 1]) ha
    simp only [P₂, g₂, Φ, map_mul, map_add, map_pow, map_sub, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h10 : (1 : ℂ) = 0 := by linear_combination h1 - h0
    norm_num at h10
  have hf_eqP : f = fun z ↦ (1 / (2 * Complex.sqrt 2)) * Complex.exp (MvPolynomial.eval z P₁) :=
    funext fun z ↦ by
      simp only [f, P₁, g₁, Φ, map_mul, map_add, map_pow, map_sub, MvPolynomial.eval_C,
        MvPolynomial.eval_X]; ring_nf
  have hg_eqP : g = fun z ↦ (1 / (2 * Complex.sqrt 2)) * Complex.exp (MvPolynomial.eval z P₂) :=
    funext fun z ↦ by
      simp only [g, P₂, g₂, Φ, map_mul, map_add, map_pow, map_sub, MvPolynomial.eval_C,
        MvPolynomial.eval_X]; ring_nf
  have ha_ne : (1 / (2 * Complex.sqrt 2) : ℂ) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero two_ne_zero h2ne)
  have hLc : (∑ j : Fin 2, (1 : ℂ) * c j) = 2 * Real.pi * Complex.I := by
    simp only [Fin.sum_univ_two, c, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hd_diff : d₁ - d₂ = 2 * Real.pi * Complex.I := by dsimp only [d₁, d₂]; ring
  refine ⟨hw0, hw1, hΦ_per, by rw [hA_sum]; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLc, Complex.exp_two_pi_mul_I, hA_sum, hA_swap]; norm_num
  · rw [hd_diff, Complex.exp_two_pi_mul_I, hA_sum, hA_swap]; norm_num
  · rw [hf_eqP]; exact MvPolynomial.isTranscendentalEntireOn_const_mul_cexp ha_ne hP₁_nc
  · rw [hg_eqP]; exact MvPolynomial.isTranscendentalEntireOn_const_mul_cexp ha_ne hP₂_nc
  · rw [hf_eqP]; exact (Complex.cexp_mvPolynomial_isFiniteOrderOn P₁).const_mul _
  · rw [hg_eqP]; exact (Complex.cexp_mvPolynomial_isFiniteOrderOn P₂).const_mul _
  · intro z
    have hgc : g (z + c) = f z := by
      simp only [f, g, c, d₁, d₂, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 2; ring
    rw [hgc]
    have hrec := trinomial_reconstruction hw1
      (MvPolynomial.eval z g₁ / 2) (MvPolynomial.eval z g₁ / 2)
    have hX : (trinomialA1 w * Complex.exp (MvPolynomial.eval z g₁ / 2) +
        trinomialA2 w * Complex.exp (MvPolynomial.eval z g₁ / 2)) / Complex.sqrt 2 = f z := by
      have hfac : (trinomialA1 w * Complex.exp (MvPolynomial.eval z g₁ / 2) +
          trinomialA2 w * Complex.exp (MvPolynomial.eval z g₁ / 2)) / Complex.sqrt 2 =
          (trinomialA1 w * 1 + trinomialA2 w * (1 : ℂ)⁻¹) / Complex.sqrt 2 *
            Complex.exp (MvPolynomial.eval z g₁ / 2) := by ring
      rw [hfac, hA_sum]
      simp only [f, g₁, Φ, map_add, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      ring
    dsimp only at hrec
    rw [show trinomialA2 w * Complex.exp (MvPolynomial.eval z g₁ / 2) +
        trinomialA1 w * Complex.exp (MvPolynomial.eval z g₁ / 2) =
        trinomialA1 w * Complex.exp (MvPolynomial.eval z g₁ / 2) +
        trinomialA2 w * Complex.exp (MvPolynomial.eval z g₁ / 2) by ring, hX,
      show MvPolynomial.eval z g₁ / 2 + MvPolynomial.eval z g₁ / 2 = MvPolynomial.eval z g₁ by ring]
      at hrec
    exact hrec
  · intro z
    have hfc : f (z + c) = g z := by
      simp only [f, g, c, d₁, d₂, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have harg : ((z 0 + Complex.I * Real.pi) + (z 1 + Complex.I * Real.pi) +
          ((z 0 + Complex.I * Real.pi) - (z 1 + Complex.I * Real.pi)) ^ 3 +
          Complex.I * Real.pi) / 2 =
          (z 0 + z 1 + (z 0 - z 1) ^ 3 + -(Complex.I * Real.pi)) / 2 +
            2 * Real.pi * Complex.I := by ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hfc]
    have hrec := trinomial_reconstruction hw1
      (MvPolynomial.eval z g₂ / 2) (MvPolynomial.eval z g₂ / 2)
    have hX : (trinomialA1 w * Complex.exp (MvPolynomial.eval z g₂ / 2) +
        trinomialA2 w * Complex.exp (MvPolynomial.eval z g₂ / 2)) / Complex.sqrt 2 = g z := by
      have hfac : (trinomialA1 w * Complex.exp (MvPolynomial.eval z g₂ / 2) +
          trinomialA2 w * Complex.exp (MvPolynomial.eval z g₂ / 2)) / Complex.sqrt 2 =
          (trinomialA1 w * 1 + trinomialA2 w * (1 : ℂ)⁻¹) / Complex.sqrt 2 *
            Complex.exp (MvPolynomial.eval z g₂ / 2) := by ring
      rw [hfac, hA_sum]
      simp only [g, g₂, Φ, map_add, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      ring
    dsimp only at hrec
    rw [show trinomialA2 w * Complex.exp (MvPolynomial.eval z g₂ / 2) +
        trinomialA1 w * Complex.exp (MvPolynomial.eval z g₂ / 2) =
        trinomialA1 w * Complex.exp (MvPolynomial.eval z g₂ / 2) +
        trinomialA2 w * Complex.exp (MvPolynomial.eval z g₂ / 2) by ring, hX,
      show MvPolynomial.eval z g₂ / 2 + MvPolynomial.eval z g₂ / 2 = MvPolynomial.eval z g₂ by ring]
      at hrec
    exact hrec

/-- **Example 3.2 (repaired with $c$-shift-periodic $\Phi, \Psi$)** (`arXiv:2311.00011`,
Section 3): for $w = 2$, $n = 3$, $L_1(z) = z_1 + z_2 + z_3$, $L_2(z) = z_1 + z_2 - z_3$,
$c = (\pi i, 2\pi i, -\pi i)$, $d_1 - d_2 = 2\pi i$, $d_3 - d_4 = 4\pi i$, and any
$c$-shift-periodic polynomials $\Phi, \Psi$ with $L_1 + \Phi - (L_2 + \Psi)$ non-constant,
the pair
$$f(z) = \frac{1}{\sqrt{2}}\left[-\frac{3-\sqrt{3}}{6} e^{L_1(z)+\Phi(z)+d_1} +
\frac{3+\sqrt{3}}{6} e^{L_2(z)+\Psi(z)+d_3}\right],$$
$$g(z) = \frac{1}{\sqrt{2}}\left[-\frac{3-\sqrt{3}}{6} e^{L_2(z)+\Psi(z)+d_3} +
\frac{3+\sqrt{3}}{6} e^{L_1(z)+\Phi(z)+d_1}\right]$$
is transcendental entire of finite order, matches Case (ii)(a) of Theorem `\ref{t1}`, and
solves `\eqref{e2.1}`. -/
theorem example_trinomial_difference_case2
    (Φ Ψ : MvPolynomial (Fin 3) ℂ)
    (hΦ_per : IsShiftPeriodicPoly
      ![Complex.I * Real.pi, 2 * Complex.I * Real.pi, -(Complex.I * Real.pi)] Φ)
    (hΨ_per : IsShiftPeriodicPoly
      ![Complex.I * Real.pi, 2 * Complex.I * Real.pi, -(Complex.I * Real.pi)] Ψ)
    (hdiff_nc : ∀ a : ℂ,
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + Φ) -
        (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2 + Ψ) ≠ MvPolynomial.C a)
    (d₁ d₂ d₃ d₄ : ℂ)
    (hd12 : d₁ - d₂ = 2 * Complex.I * Real.pi)
    (hd34 : d₃ - d₄ = 4 * Complex.I * Real.pi) :
    let w : ℂ := 2
    let c : Fin 3 → ℂ := ![Complex.I * Real.pi, 2 * Complex.I * Real.pi, -(Complex.I * Real.pi)]
    let L₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
    let L₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2
    let g₁ : MvPolynomial (Fin 3) ℂ := L₁ + L₂ + Φ + Ψ + MvPolynomial.C (d₁ + d₃)
    let g₂ : MvPolynomial (Fin 3) ℂ := L₁ + L₂ + Φ + Ψ + MvPolynomial.C (d₂ + d₄)
    let f : (Fin 3 → ℂ) → ℂ := fun z ↦
      (-((3 : ℂ) - (Real.sqrt 3 : ℂ)) / 6 *
          Complex.exp (MvPolynomial.eval z L₁ + MvPolynomial.eval z Φ + d₁) +
        ((3 : ℂ) + (Real.sqrt 3 : ℂ)) / 6 *
          Complex.exp (MvPolynomial.eval z L₂ + MvPolynomial.eval z Ψ + d₃)) / Complex.sqrt 2
    let g : (Fin 3 → ℂ) → ℂ := fun z ↦
      (-((3 : ℂ) - (Real.sqrt 3 : ℂ)) / 6 *
          Complex.exp (MvPolynomial.eval z L₂ + MvPolynomial.eval z Ψ + d₃) +
        ((3 : ℂ) + (Real.sqrt 3 : ℂ)) / 6 *
          Complex.exp (MvPolynomial.eval z L₁ + MvPolynomial.eval z Φ + d₁)) / Complex.sqrt 2
    w ≠ 0 ∧ w ^ 2 ≠ 1 ∧
    Complex.exp (MvPolynomial.eval c L₁) = 1 ∧
    Complex.exp (MvPolynomial.eval c L₂) = 1 ∧
    Complex.exp (d₁ - d₂) = 1 ∧
    Complex.exp (d₃ - d₄) = 1 ∧
    Complex.IsTranscendentalEntireOn f ∧
    Complex.IsTranscendentalEntireOn g ∧
    Complex.IsFiniteOrderOn f ∧
    Complex.IsFiniteOrderOn g ∧
    (∀ z : Fin 3 → ℂ,
      f z ^ 2 + 2 * w * f z * g (z + c) + g (z + c) ^ 2 =
        Complex.exp (MvPolynomial.eval z g₁)) ∧
    (∀ z : Fin 3 → ℂ,
      g z ^ 2 + 2 * w * g z * f (z + c) + f (z + c) ^ 2 =
        Complex.exp (MvPolynomial.eval z g₂)) := by
  intro w c L₁ L₂ g₁ g₂ f g
  have hw0 : w ≠ 0 := by norm_num [w]
  have hw1 : w ^ 2 ≠ 1 := by norm_num [w]
  have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
  have h2ne : Complex.sqrt 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq2; norm_num at hsq2
  have hc0 : c 0 = Complex.I * Real.pi := rfl
  have hc1 : c 1 = 2 * Complex.I * Real.pi := rfl
  have hc2 : c 2 = -(Complex.I * Real.pi) := rfl
  have hL₁c : MvPolynomial.eval c L₁ = 2 * Real.pi * Complex.I := by
    simp only [L₁, map_add, MvPolynomial.eval_X]; rw [hc0, hc1, hc2]; ring
  have hL₂c : MvPolynomial.eval c L₂ = 2 * (2 * Real.pi * Complex.I) := by
    simp only [L₂, map_add, map_sub, MvPolynomial.eval_X]; rw [hc0, hc1, hc2]; ring
  have hexp_L₁c : Complex.exp (MvPolynomial.eval c L₁) = 1 := by
    rw [hL₁c, Complex.exp_two_pi_mul_I]
  have hexp_L₂c : Complex.exp (MvPolynomial.eval c L₂) = 1 := by
    rw [hL₂c, two_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp_d12 : Complex.exp (d₁ - d₂) = 1 := by
    rw [show d₁ - d₂ = 2 * Real.pi * Complex.I by linear_combination hd12,
      Complex.exp_two_pi_mul_I]
  have hexp_d34 : Complex.exp (d₃ - d₄) = 1 := by
    rw [show d₃ - d₄ = 2 * (2 * Real.pi * Complex.I) by linear_combination hd34,
      two_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hc₁_ne : (-((3 : ℂ) - (Real.sqrt 3 : ℂ)) / 6) / Complex.sqrt 2 ≠ 0 := by
    rw [← trinomialA1_two]; exact div_ne_zero (trinomialA1_ne_zero hw1) h2ne
  let E₁ : MvPolynomial (Fin 3) ℂ := L₁ + Φ + MvPolynomial.C d₁
  let E₂ : MvPolynomial (Fin 3) ℂ := L₂ + Ψ + MvPolynomial.C d₃
  have hE₁_nc : ∀ a : ℂ, E₁ ≠ MvPolynomial.C a := by
    intro a ha
    have h0 := congrArg (MvPolynomial.eval 0) ha
    have hc := congrArg (MvPolynomial.eval c) ha
    have hL₁0 : MvPolynomial.eval 0 L₁ = 0 := by simp [L₁]
    simp only [E₁, map_add, MvPolynomial.eval_C, hL₁c, hL₁0, zero_add] at h0 hc
    rw [show MvPolynomial.eval c Φ = MvPolynomial.eval 0 Φ from by
      simpa [zero_add] using hΦ_per 0] at hc
    have hpi : (2 * Real.pi * Complex.I : ℂ) = 0 := by linear_combination hc - h0
    have him := congrArg Complex.im hpi
    simp at him
  have hE₂_nc : ∀ a : ℂ, E₂ ≠ MvPolynomial.C a := by
    intro a ha
    have h0 := congrArg (MvPolynomial.eval 0) ha
    have hc := congrArg (MvPolynomial.eval c) ha
    have hL₂0 : MvPolynomial.eval 0 L₂ = 0 := by simp [L₂]
    simp only [E₂, map_add, MvPolynomial.eval_C, hL₂c, hL₂0, zero_add] at h0 hc
    rw [show MvPolynomial.eval c Ψ = MvPolynomial.eval 0 Ψ from by
      simpa [zero_add] using hΨ_per 0] at hc
    have hpi : (2 * (2 * Real.pi * Complex.I) : ℂ) = 0 := by linear_combination hc - h0
    have him := congrArg Complex.im hpi
    simp at him
  have hE₁₂_nc : ∀ a : ℂ, E₁ - E₂ ≠ MvPolynomial.C a := by
    intro a ha
    apply hdiff_nc (a - (d₁ - d₃))
    have heq : (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + Φ) -
        (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2 + Ψ) =
        (E₁ - E₂) - MvPolynomial.C (d₁ - d₃) := by
      dsimp only [E₁, E₂, L₁, L₂]; simp only [map_sub]; ring
    rw [heq, ha, ← map_sub]
  have hf_two : f = fun z ↦
      ((-((3 : ℂ) - (Real.sqrt 3 : ℂ)) / 6) / Complex.sqrt 2) *
        Complex.exp (MvPolynomial.eval z E₁) +
      (((3 : ℂ) + (Real.sqrt 3 : ℂ)) / 6 / Complex.sqrt 2) *
        Complex.exp (MvPolynomial.eval z E₂) :=
    funext fun z ↦ by simp only [f, E₁, E₂, map_add, MvPolynomial.eval_C]; ring
  have hg_two : g = fun z ↦
      ((-((3 : ℂ) - (Real.sqrt 3 : ℂ)) / 6) / Complex.sqrt 2) *
        Complex.exp (MvPolynomial.eval z E₂) +
      (((3 : ℂ) + (Real.sqrt 3 : ℂ)) / 6 / Complex.sqrt 2) *
        Complex.exp (MvPolynomial.eval z E₁) :=
    funext fun z ↦ by simp only [g, E₁, E₂, map_add, MvPolynomial.eval_C]; ring
  have hL₁_zc : ∀ z : Fin 3 → ℂ,
      MvPolynomial.eval (z + c) L₁ = MvPolynomial.eval z L₁ + MvPolynomial.eval c L₁ := fun z ↦ by
    simp only [L₁, map_add, MvPolynomial.eval_X, Pi.add_apply]; ring
  have hL₂_zc : ∀ z : Fin 3 → ℂ,
      MvPolynomial.eval (z + c) L₂ = MvPolynomial.eval z L₂ + MvPolynomial.eval c L₂ := fun z ↦ by
    simp only [L₂, map_add, map_sub, MvPolynomial.eval_X, Pi.add_apply]; ring
  have hexp_shift₁ : ∀ z : Fin 3 → ℂ,
      Complex.exp (MvPolynomial.eval z L₁ + MvPolynomial.eval c L₁ + MvPolynomial.eval z Φ + d₁) =
        Complex.exp (MvPolynomial.eval z L₁ + MvPolynomial.eval z Φ + d₁) := by
    intro z
    rw [show MvPolynomial.eval z L₁ + MvPolynomial.eval c L₁ + MvPolynomial.eval z Φ + d₁ =
        (MvPolynomial.eval z L₁ + MvPolynomial.eval z Φ + d₁) + MvPolynomial.eval c L₁ by ring,
      Complex.exp_add, hexp_L₁c, mul_one]
  have hexp_shift₂ : ∀ z : Fin 3 → ℂ,
      Complex.exp (MvPolynomial.eval z L₂ + MvPolynomial.eval c L₂ + MvPolynomial.eval z Ψ + d₃) =
        Complex.exp (MvPolynomial.eval z L₂ + MvPolynomial.eval z Ψ + d₃) := by
    intro z
    rw [show MvPolynomial.eval z L₂ + MvPolynomial.eval c L₂ + MvPolynomial.eval z Ψ + d₃ =
        (MvPolynomial.eval z L₂ + MvPolynomial.eval z Ψ + d₃) + MvPolynomial.eval c L₂ by ring,
      Complex.exp_add, hexp_L₂c, mul_one]
  refine ⟨hw0, hw1, hexp_L₁c, hexp_L₂c, hexp_d12, hexp_d34, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_two]; exact MvPolynomial.isTranscendentalEntireOn_two_cexp hc₁_ne hE₁_nc hE₁₂_nc
  · rw [hg_two]; exact MvPolynomial.isTranscendentalEntireOn_two_cexp hc₁_ne hE₂_nc
      (fun a ha ↦ hE₁₂_nc (-a) (by simpa [neg_sub] using congrArg Neg.neg ha))
  · rw [hf_two]; exact ((Complex.cexp_mvPolynomial_isFiniteOrderOn E₁).const_mul _).add
      ((Complex.cexp_mvPolynomial_isFiniteOrderOn E₂).const_mul _)
  · rw [hg_two]; exact ((Complex.cexp_mvPolynomial_isFiniteOrderOn E₂).const_mul _).add
      ((Complex.cexp_mvPolynomial_isFiniteOrderOn E₁).const_mul _)
  · intro z
    have hgc : g (z + c) =
        (trinomialA2 w * Complex.exp (MvPolynomial.eval z E₁) +
          trinomialA1 w * Complex.exp (MvPolynomial.eval z E₂)) / Complex.sqrt 2 := by
      simp only [g, E₁, E₂, map_add, MvPolynomial.eval_C, hL₁_zc z, hL₂_zc z]
      rw [hΦ_per z, hΨ_per z, hexp_shift₂ z, hexp_shift₁ z,
        ← trinomialA1_two, ← trinomialA2_two]
      dsimp only [w]; ring
    have hf_A : f z =
        (trinomialA1 w * Complex.exp (MvPolynomial.eval z E₁) +
          trinomialA2 w * Complex.exp (MvPolynomial.eval z E₂)) / Complex.sqrt 2 := by
      simp only [f, E₁, E₂, map_add, MvPolynomial.eval_C, ← trinomialA1_two, ← trinomialA2_two]
      dsimp only [w]
    have hrec := trinomial_reconstruction hw1 (MvPolynomial.eval z E₁) (MvPolynomial.eval z E₂)
    dsimp only at hrec
    rw [← hf_A, ← hgc] at hrec
    rw [show MvPolynomial.eval z E₁ + MvPolynomial.eval z E₂ = MvPolynomial.eval z g₁ by
      simp only [E₁, E₂, g₁, map_add, MvPolynomial.eval_C]; ring] at hrec
    exact hrec
  · intro z
    have hfc : f (z + c) =
        (trinomialA2 w * Complex.exp (MvPolynomial.eval z E₂) +
          trinomialA1 w * Complex.exp (MvPolynomial.eval z E₁)) / Complex.sqrt 2 := by
      simp only [f, E₁, E₂, map_add, MvPolynomial.eval_C, hL₁_zc z, hL₂_zc z]
      rw [hΦ_per z, hΨ_per z, hexp_shift₁ z, hexp_shift₂ z,
        ← trinomialA1_two, ← trinomialA2_two]
      dsimp only [w]; ring
    have hg_A : g z =
        (trinomialA1 w * Complex.exp (MvPolynomial.eval z E₂) +
          trinomialA2 w * Complex.exp (MvPolynomial.eval z E₁)) / Complex.sqrt 2 := by
      simp only [g, E₁, E₂, map_add, MvPolynomial.eval_C, ← trinomialA1_two, ← trinomialA2_two]
      dsimp only [w]
    have hexp_g₂ : Complex.exp (MvPolynomial.eval z E₂ + MvPolynomial.eval z E₁) =
        Complex.exp (MvPolynomial.eval z g₂) := by
      have harg : MvPolynomial.eval z E₂ + MvPolynomial.eval z E₁ =
          MvPolynomial.eval z g₂ + 3 * (2 * Real.pi * Complex.I) := by
        simp only [E₁, E₂, g₂, map_add, MvPolynomial.eval_C]
        linear_combination hd12 + hd34
      have h3 : Complex.exp (3 * (2 * Real.pi * Complex.I)) = 1 := by
        rw [show (3 : ℂ) * (2 * Real.pi * Complex.I) =
            2 * Real.pi * Complex.I + 2 * Real.pi * Complex.I + 2 * Real.pi * Complex.I by ring,
          Complex.exp_add, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, mul_one]
      rw [harg, Complex.exp_add, h3, mul_one]
    have hrec := trinomial_reconstruction hw1 (MvPolynomial.eval z E₂) (MvPolynomial.eval z E₁)
    dsimp only at hrec
    rw [← hg_A, ← hfc, hexp_g₂] at hrec
    exact hrec

/-- Concrete instantiation of Example 3.2 with $c$-orthogonal linear forms
$2z_1 - z_2$, $z_1 + z_3$, $z_2 + 2z_3$ in $\Phi$ and $z_1 - z_2 - z_3$ in $\Psi$, and
$d_1 = 0, d_2 = -2\pi i, d_3 = 0, d_4 = -4\pi i$. -/
theorem example_trinomial_difference_case2_concrete :
    let w : ℂ := 2
    let c : Fin 3 → ℂ := ![Complex.I * Real.pi, 2 * Complex.I * Real.pi, -(Complex.I * Real.pi)]
    let Φ : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.C (-(Real.pi : ℂ) ^ 2) * (2 * MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 +
        MvPolynomial.C (Complex.I * (Real.pi : ℂ) ^ 3) * (MvPolynomial.X 0 + MvPolynomial.X 2) ^ 3 +
        MvPolynomial.C ((Real.pi : ℂ) ^ 4) * (MvPolynomial.X 1 + 2 * MvPolynomial.X 2) ^ 4
    let Ψ : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.C ((Real.pi : ℂ) ^ 4) *
        (MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2) ^ 2
    let L₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
    let L₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2
    let g₁ : MvPolynomial (Fin 3) ℂ := L₁ + L₂ + Φ + Ψ
    let g₂ : MvPolynomial (Fin 3) ℂ := L₁ + L₂ + Φ + Ψ + MvPolynomial.C (-(6 * Complex.I * Real.pi))
    let f : (Fin 3 → ℂ) → ℂ := fun z ↦
      (-((3 : ℂ) - (Real.sqrt 3 : ℂ)) / 6 *
          Complex.exp (MvPolynomial.eval z L₁ + MvPolynomial.eval z Φ) +
        ((3 : ℂ) + (Real.sqrt 3 : ℂ)) / 6 *
          Complex.exp (MvPolynomial.eval z L₂ + MvPolynomial.eval z Ψ)) / Complex.sqrt 2
    let g : (Fin 3 → ℂ) → ℂ := fun z ↦
      (-((3 : ℂ) - (Real.sqrt 3 : ℂ)) / 6 *
          Complex.exp (MvPolynomial.eval z L₂ + MvPolynomial.eval z Ψ) +
        ((3 : ℂ) + (Real.sqrt 3 : ℂ)) / 6 *
          Complex.exp (MvPolynomial.eval z L₁ + MvPolynomial.eval z Φ)) / Complex.sqrt 2
    Complex.IsTranscendentalEntireOn f ∧ Complex.IsTranscendentalEntireOn g ∧
    Complex.IsFiniteOrderOn f ∧ Complex.IsFiniteOrderOn g ∧
    (∀ z : Fin 3 → ℂ, f z ^ 2 + 2 * w * f z * g (z + c) + g (z + c) ^ 2 =
      Complex.exp (MvPolynomial.eval z g₁)) ∧
    (∀ z : Fin 3 → ℂ, g z ^ 2 + 2 * w * g z * f (z + c) + f (z + c) ^ 2 =
      Complex.exp (MvPolynomial.eval z g₂)) := by
  intro w c Φ Ψ L₁ L₂ g₁ g₂ f g
  have hc0 : c 0 = Complex.I * Real.pi := rfl
  have hc1 : c 1 = 2 * Complex.I * Real.pi := rfl
  have hc2 : c 2 = -(Complex.I * Real.pi) := rfl
  have hΦ_per : IsShiftPeriodicPoly c Φ := fun z ↦ by
    simp only [Φ, map_add, map_mul, map_pow, map_sub, MvPolynomial.eval_C,
      MvPolynomial.eval_X, MvPolynomial.eval_ofNat, Pi.add_apply, hc0, hc1, hc2]
    ring
  have hΨ_per : IsShiftPeriodicPoly c Ψ := fun z ↦ by
    simp only [Ψ, map_mul, map_pow, map_sub, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Pi.add_apply, hc0, hc1, hc2]
    ring
  have hdiff_nc : ∀ a : ℂ,
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + Φ) -
        (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2 + Ψ) ≠ MvPolynomial.C a := by
    intro a ha
    have h0 : (0 : ℂ) = a := by simpa [Φ, Ψ] using congrArg (MvPolynomial.eval 0) ha
    have hz2 : 1 + (Complex.I * (Real.pi : ℂ) ^ 3 + (Real.pi : ℂ) ^ 4 * 2 ^ 4) -
        (-1 + (Real.pi : ℂ) ^ 4) = a := by
      simpa [Φ, Ψ] using congrArg (MvPolynomial.eval ![0, 0, 1]) ha
    have hlin : 2 + Complex.I * (Real.pi : ℂ) ^ 3 + 15 * (Real.pi : ℂ) ^ 4 = 0 := by
      linear_combination hz2 - h0
    have hre := congrArg Complex.re hlin
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.im_ofNat, zero_mul, Complex.zero_re] at hre
    have hpi3_im : ((Real.pi : ℂ) ^ 3).im = 0 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    have hpi4_re : ((Real.pi : ℂ) ^ 4).re = Real.pi ^ 4 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hpi3_im, hpi4_re] at hre
    linarith [pow_pos Real.pi_pos 4]
  have h := example_trinomial_difference_case2 Φ Ψ hΦ_per hΨ_per hdiff_nc
    0 (-(2 * Complex.I * Real.pi)) 0 (-(4 * Complex.I * Real.pi)) (by ring) (by ring)
  obtain ⟨_, _, _, _, _, _, hft, hgt, hfo, hgo, he1, he2⟩ := h
  have hg₂_eq : MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 +
      (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2) + Φ + Ψ +
      MvPolynomial.C (-(2 * Complex.I * Real.pi) + -(4 * Complex.I * Real.pi)) = g₂ := by
    dsimp only [g₂, L₁, L₂]; congr 1; congr 1; ring
  rw [hg₂_eq] at he2
  dsimp only [f, g, w, c, L₁, L₂, g₁] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hft
  · simpa using hgt
  · simpa using hfo
  · simpa using hgo
  · intro z; simpa using he1 z
  · intro z; simpa using he2 z

/-- Counterexample showing that in the literal statement of Example 3.2
(`main.tex`, Section 3), with $c = (\pi i, 2\pi i, -\pi i)$,
$\Phi_{\mathrm{lit}}(z) = -\pi^2(z_1 - z_2)^2 + i\pi^3(z_1 + z_2)^3 + \pi^4(z_2 - z_3)^4$,
and $\Psi_{\mathrm{lit}}(z) = \pi^4(z_1 + 2z_2 - z_3)^2$, neither $\Phi_{\mathrm{lit}}$ nor
$\Psi_{\mathrm{lit}}$ is $c$-shift-periodic, and the first equation of `\eqref{e2.1}` fails at
$z = 0$ (for $d_1 = 0, d_2 = -2\pi i, d_3 = 0, d_4 = -4\pi i$). -/
theorem example_trinomial_difference_case2_literal_counterexample :
    let w : ℂ := 2
    let c : Fin 3 → ℂ := ![Complex.I * Real.pi, 2 * Complex.I * Real.pi, -(Complex.I * Real.pi)]
    let Φ_lit : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.C (-(Real.pi : ℂ) ^ 2) * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 +
        MvPolynomial.C (Complex.I * (Real.pi : ℂ) ^ 3) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 3 +
        MvPolynomial.C ((Real.pi : ℂ) ^ 4) * (MvPolynomial.X 1 - MvPolynomial.X 2) ^ 4
    let Ψ_lit : MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.C ((Real.pi : ℂ) ^ 4) *
        (MvPolynomial.X 0 + 2 * MvPolynomial.X 1 - MvPolynomial.X 2) ^ 2
    let L₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
    let L₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2
    let g₁ : MvPolynomial (Fin 3) ℂ := L₁ + L₂ + Φ_lit + Ψ_lit
    let f : (Fin 3 → ℂ) → ℂ := fun z ↦
      (-((3 : ℂ) - (Real.sqrt 3 : ℂ)) / 6 *
          Complex.exp (MvPolynomial.eval z L₁ + MvPolynomial.eval z Φ_lit) +
        ((3 : ℂ) + (Real.sqrt 3 : ℂ)) / 6 *
          Complex.exp (MvPolynomial.eval z L₂ + MvPolynomial.eval z Ψ_lit)) / Complex.sqrt 2
    let g : (Fin 3 → ℂ) → ℂ := fun z ↦
      (-((3 : ℂ) - (Real.sqrt 3 : ℂ)) / 6 *
          Complex.exp (MvPolynomial.eval z L₂ + MvPolynomial.eval z Ψ_lit) +
        ((3 : ℂ) + (Real.sqrt 3 : ℂ)) / 6 *
          Complex.exp (MvPolynomial.eval z L₁ + MvPolynomial.eval z Φ_lit)) / Complex.sqrt 2
    ¬ IsShiftPeriodicPoly c Φ_lit ∧
    ¬ IsShiftPeriodicPoly c Ψ_lit ∧
    f 0 ^ 2 + 2 * w * f 0 * g (0 + c) + g (0 + c) ^ 2 ≠
      Complex.exp (MvPolynomial.eval 0 g₁) := by
  intro w c Φ_lit Ψ_lit L₁ L₂ g₁ f g
  have hΦ0 : MvPolynomial.eval 0 Φ_lit = 0 := by simp [Φ_lit]
  have hΨ0 : MvPolynomial.eval 0 Ψ_lit = 0 := by simp [Ψ_lit]
  have hΦc : MvPolynomial.eval c Φ_lit =
      ((Real.pi ^ 4 + 27 * Real.pi ^ 6 + 81 * Real.pi ^ 8 : ℝ) : ℂ) := by
    simp only [Φ_lit, c, map_add, map_mul, map_pow, map_sub, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    calc -(Real.pi : ℂ) ^ 2 * (Complex.I * Real.pi - 2 * Complex.I * Real.pi) ^ 2 +
          Complex.I * (Real.pi : ℂ) ^ 3 * (Complex.I * Real.pi + 2 * Complex.I * Real.pi) ^ 3 +
          (Real.pi : ℂ) ^ 4 * (2 * Complex.I * Real.pi - -(Complex.I * Real.pi)) ^ 4
        = -(Real.pi : ℂ) ^ 2 * ((Real.pi : ℂ) ^ 2 * Complex.I ^ 2) +
            (Real.pi : ℂ) ^ 3 * (27 * (Real.pi : ℂ) ^ 3 * Complex.I ^ 4) +
            (Real.pi : ℂ) ^ 4 * (81 * (Real.pi : ℂ) ^ 4 * Complex.I ^ 4) := by ring
      _ = (Real.pi : ℂ) ^ 4 + 27 * (Real.pi : ℂ) ^ 6 + 81 * (Real.pi : ℂ) ^ 8 := by
            rw [Complex.I_sq, hI4]; ring
  have hΨc : MvPolynomial.eval c Ψ_lit = ((-36 * Real.pi ^ 6 : ℝ) : ℂ) := by
    simp only [Ψ_lit, c, map_mul, map_pow, map_sub, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X, MvPolynomial.eval_ofNat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_pow]
    calc (Real.pi : ℂ) ^ 4 *
          (Complex.I * Real.pi + 2 * (2 * Complex.I * Real.pi) - -(Complex.I * Real.pi)) ^ 2
        = (Real.pi : ℂ) ^ 4 * (36 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2) := by ring
      _ = -36 * (Real.pi : ℂ) ^ 6 := by rw [Complex.I_sq]; ring
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · intro hper
    have h0 := hper 0
    rw [zero_add, hΦ0, hΦc] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    have hpos : (0 : ℝ) < Real.pi ^ 4 + 27 * Real.pi ^ 6 + 81 * Real.pi ^ 8 := by positivity
    linarith
  · intro hper
    have h0 := hper 0
    rw [zero_add, hΨ0, hΨc] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    have hpos : (0 : ℝ) < 36 * Real.pi ^ 6 := by positivity
    linarith
  · have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
    have h2ne : Complex.sqrt 2 ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hsq2; norm_num at hsq2
    have hL₁c : MvPolynomial.eval c L₁ = 2 * Real.pi * Complex.I := by
      simp [L₁, c]; ring
    have hL₂c : MvPolynomial.eval c L₂ = 2 * (2 * Real.pi * Complex.I) := by
      simp [L₂, c]; ring
    have hexp_L₁c : Complex.exp (MvPolynomial.eval c L₁) = 1 := by
      rw [hL₁c, Complex.exp_two_pi_mul_I]
    have hexp_L₂c : Complex.exp (MvPolynomial.eval c L₂) = 1 := by
      rw [hL₂c, two_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hf0 : f 0 = ((Real.sqrt 3 / 3 : ℝ) : ℂ) / Complex.sqrt 2 := by
      simp only [f, L₁, L₂, hΦ0, hΨ0, map_add, map_sub, MvPolynomial.eval_X, Pi.zero_apply,
        add_zero, sub_zero, Complex.exp_zero, mul_one, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    have hgc : g (0 + c) =
        ((-(3 - Real.sqrt 3) / 6 * Real.exp (-36 * Real.pi ^ 6) +
          (3 + Real.sqrt 3) / 6 *
            Real.exp (Real.pi ^ 4 + 27 * Real.pi ^ 6 + 81 * Real.pi ^ 8) : ℝ) : ℂ) /
          Complex.sqrt 2 := by
      rw [zero_add]
      simp only [g, hΦc, hΨc]
      rw [Complex.exp_add, hexp_L₂c, one_mul, Complex.exp_add, hexp_L₁c, one_mul,
        ← Complex.ofReal_exp, ← Complex.ofReal_exp]
      push_cast; ring
    have hg₁0 : Complex.exp (MvPolynomial.eval 0 g₁) = 1 := by
      simp only [g₁, L₁, L₂, map_add, map_sub, MvPolynomial.eval_X, Pi.zero_apply, hΦ0, hΨ0]
      norm_num
    intro heq
    rw [hf0, hgc, hg₁0] at heq
    have hmul := congrArg (· * 2) heq
    have hmul' : (((Real.sqrt 3 / 3 : ℝ) : ℂ) ^ 2 +
        2 * w * ((Real.sqrt 3 / 3 : ℝ) : ℂ) *
          ((-(3 - Real.sqrt 3) / 6 * Real.exp (-36 * Real.pi ^ 6) +
            (3 + Real.sqrt 3) / 6 *
              Real.exp (Real.pi ^ 4 + 27 * Real.pi ^ 6 + 81 * Real.pi ^ 8) : ℝ) : ℂ) +
        ((-(3 - Real.sqrt 3) / 6 * Real.exp (-36 * Real.pi ^ 6) +
            (3 + Real.sqrt 3) / 6 *
              Real.exp (Real.pi ^ 4 + 27 * Real.pi ^ 6 + 81 * Real.pi ^ 8) : ℝ) : ℂ) ^ 2) = 2 := by
      calc _ = (((Real.sqrt 3 / 3 : ℝ) : ℂ) / Complex.sqrt 2) ^ 2 * 2 +
            2 * w * (((Real.sqrt 3 / 3 : ℝ) : ℂ) / Complex.sqrt 2) *
              (((-(3 - Real.sqrt 3) / 6 * Real.exp (-36 * Real.pi ^ 6) +
                (3 + Real.sqrt 3) / 6 *
                  Real.exp (Real.pi ^ 4 + 27 * Real.pi ^ 6 + 81 * Real.pi ^ 8) : ℝ) : ℂ) /
                Complex.sqrt 2) * 2 +
            (((-(3 - Real.sqrt 3) / 6 * Real.exp (-36 * Real.pi ^ 6) +
                (3 + Real.sqrt 3) / 6 *
                  Real.exp (Real.pi ^ 4 + 27 * Real.pi ^ 6 + 81 * Real.pi ^ 8) : ℝ) : ℂ) /
                Complex.sqrt 2) ^ 2 * 2 := by
              field_simp [h2ne]; rw [hsq2]; ring
        _ = 2 := by linear_combination hmul
    have hre := congrArg Complex.re hmul'
    simp only [w, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, sq, sub_zero, mul_zero] at hre
    set x : ℝ := Real.sqrt 3 / 3
    set y : ℝ := -(3 - Real.sqrt 3) / 6 * Real.exp (-36 * Real.pi ^ 6) +
      (3 + Real.sqrt 3) / 6 * Real.exp (Real.pi ^ 4 + 27 * Real.pi ^ 6 + 81 * Real.pi ^ 8)
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have hx_sq : x * x = 1 / 3 := by
      dsimp only [x]
      rw [show Real.sqrt 3 / 3 * (Real.sqrt 3 / 3) = Real.sqrt 3 * Real.sqrt 3 / 9 by ring, hsq3]
      norm_num
    have hxy : x < y := by
      have hexp1 : 0 < Real.exp (-36 * Real.pi ^ 6) := Real.exp_pos _
      have hexp1_lt : Real.exp (-36 * Real.pi ^ 6) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith [pow_pos Real.pi_pos 6])
      have harg2_pos : 0 < Real.pi ^ 4 + 27 * Real.pi ^ 6 + 81 * Real.pi ^ 8 := by positivity
      have hexp2 : 1 < Real.exp (Real.pi ^ 4 + 27 * Real.pi ^ 6 + 81 * Real.pi ^ 8) := by
        simpa using Real.exp_lt_exp.mpr harg2_pos
      have hs3_lt : Real.sqrt 3 < 3 := by
        have h9 : Real.sqrt 9 = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith [Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 3 by norm_num) (show (3 : ℝ) < 9 by norm_num)]
      have hterm1 : -(3 - Real.sqrt 3) / 6 * 1 <
          -(3 - Real.sqrt 3) / 6 * Real.exp (-36 * Real.pi ^ 6) := by
        have hpos' : 0 < (3 - Real.sqrt 3) / 6 := by linarith
        have hmul1 := mul_lt_mul_of_pos_left hexp1_lt hpos'
        linarith only [hmul1]
      have hterm2 : (3 + Real.sqrt 3) / 6 * 1 <
          (3 + Real.sqrt 3) / 6 * Real.exp (Real.pi ^ 4 + 27 * Real.pi ^ 6 + 81 * Real.pi ^ 8) := by
        have hpos : 0 < (3 + Real.sqrt 3) / 6 := by
          have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
          linarith only [hs3_pos]
        have hmul2 := mul_lt_mul_of_pos_left hexp2 hpos
        linarith only [hmul2]
      dsimp only [x, y]
      linarith only [hterm1, hterm2]
    have hy_pos : 0 < y := hx_pos.trans hxy
    have hgt2 : 2 < x * x + 2 * 2 * x * y + y * y := by nlinarith
    linarith only [hre, hgt2]

end Papers.arxiv_2311_00011
