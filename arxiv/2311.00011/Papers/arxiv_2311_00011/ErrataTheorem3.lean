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

public import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2311_00011.Basic
public import Papers.arxiv_2311_00011.Errata
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Borel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Kernel-Perturbation and Degenerate-Derivative Counterexamples for Theorem 3

This module constructs and verifies two further concrete counterexamples on genuine finite-order
transcendental entire non-$c$-periodic solutions $(f, g)$ of system `\eqref{e1.6}` in
`arXiv:2311.00011` (`main.tex` lines 158–166):

* `Papers.arxiv_2311_00011.counterexample_theorem3_kernel_perturbation`:
  perturbing a branch-(ii) solution by $P_f(z) = e^{z_1}$ yields a genuine solution that is not
  a 2-exponential sum.
* `Papers.arxiv_2311_00011.counterexample_theorem3_alpha_zero`:
  for $k = 1$, $w = 2$, and $c = (0, 2\pi i)$,
  $f(z) = g(z) = z_0 U(z_1) + \frac{z_1}{2\pi i} V(z_1)$ solves `\eqref{e1.6}` with $\alpha = 0$,
  violating $\alpha^k \neq 0$ in Theorem `\ref{t3}`(i)–(ii).
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2311_00011

private lemma trinomial_comb_one_ne_zero {a b : ℂ} (hb : b ≠ 0)
    (hre_lt : (-a / b).re < 4) (h : a * Complex.exp (-1) + b * Complex.exp 1 = 0) : False := by
  rw [Complex.exp_neg] at h
  have hmul := congrArg (· * Complex.exp 1) h
  simp only [add_mul, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero 1), mul_one,
    zero_mul] at hmul
  rw [← Complex.exp_add, one_add_one_eq_two] at hmul
  have hexp2 : Complex.exp (2 : ℂ) = -a / b := by
    rw [eq_div_iff hb]
    linear_combination hmul
  have hre := congrArg Complex.re hexp2
  have hre_lhs : (Complex.exp (2 : ℂ)).re = Real.exp 2 := by
    have h2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [← h2, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hre_lhs] at hre
  have h1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith

private lemma cexp_shift_eq_ratio {w α γ d U0 : ℂ} {Φ₁ : Polynomial ℂ}
    (hd : d = 0 + Φ₁.eval 0 + γ)
    (h2ne : Complex.sqrt 2 ≠ 0) (hα_ne : α ≠ 0)
    (hmul0 : U0 * Complex.sqrt 2 = trinomialA1 w * Complex.exp d + trinomialA2 w * Complex.exp (-d))
    (t : ℝ) (ht_pos : 0 < t)
    (hstep : U0 = (trinomialA1 w * Complex.exp (α * ((t : ℂ) / α) + 0 + Φ₁.eval 0 + γ) +
      trinomialA2 w * Complex.exp (-(α * ((t : ℂ) / α) + 0 + Φ₁.eval 0 + γ))) /
      Complex.sqrt 2) :
    trinomialA2 w * Complex.exp (-d) = trinomialA1 w * Complex.exp d * Complex.exp (t : ℂ) := by
  have hα_t : α * ((t : ℂ) / α) + 0 + Φ₁.eval 0 + γ = d + (t : ℂ) := by
    rw [mul_div_cancel₀ _ hα_ne, hd]; ring
  rw [hα_t, show -(d + (t : ℂ)) = -d + -(t : ℂ) by ring,
    Complex.exp_add, Complex.exp_add] at hstep
  have hmulh := congrArg (· * Complex.sqrt 2) hstep
  rw [div_mul_cancel₀ _ h2ne] at hmulh
  have he_inv : Complex.exp (t : ℂ) * Complex.exp (-(t : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hprod : (Complex.exp (t : ℂ) - 1) *
      (trinomialA1 w * Complex.exp d * Complex.exp (t : ℂ) - trinomialA2 w * Complex.exp (-d)) =
      0 := by
    calc (Complex.exp (t : ℂ) - 1) *
          (trinomialA1 w * Complex.exp d * Complex.exp (t : ℂ) - trinomialA2 w * Complex.exp (-d))
        = ((trinomialA1 w * (Complex.exp d * Complex.exp (t : ℂ)) +
              trinomialA2 w * (Complex.exp (-d) * Complex.exp (-(t : ℂ)))) -
            U0 * Complex.sqrt 2) * Complex.exp (t : ℂ) -
          ((trinomialA1 w * Complex.exp d + trinomialA2 w * Complex.exp (-d)) -
            U0 * Complex.sqrt 2) * Complex.exp (t : ℂ) +
          trinomialA2 w * Complex.exp (-d) *
            (1 - Complex.exp (t : ℂ) * Complex.exp (-(t : ℂ))) := by ring
      _ = 0 := by rw [← hmulh, ← hmul0, he_inv]; ring
  have hne1 : Complex.exp (t : ℂ) - 1 ≠ 0 := by
    intro h0
    have he1 : Complex.exp (t : ℂ) = 1 := sub_eq_zero.mp h0
    have hre : Real.exp t = 1 := by
      have := congrArg Complex.re he1
      rw [← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re] at this
      exact this
    linarith [Real.add_one_lt_exp (ne_of_gt ht_pos)]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne1)).symm

/-- **Counterexample 2 (missing $z_0$-polynomial / $c$-periodic kernel terms $P_f, P_g$)**:
for $k = 2$, $w = 2$, $c = (1, 2\pi i)$, $\alpha = i\sqrt{2}$, and
$\beta = \frac{\pi i - \alpha}{2\pi i}$, perturbing the Example 3.5 solution $(f_0, g_0)$ by
$P_f(z) = e^{z_1}$ gives a genuine finite-order transcendental entire non-$c$-periodic solution
$(f_0 + P_f, g_0)$ of `\eqref{e1.6}` that is not a 2-exponential combination of the form in
Theorem `\ref{t3}`(i) or (ii). -/
theorem counterexample_theorem3_kernel_perturbation :
    let w : ℂ := 2
    let α : ℂ := Complex.I * Complex.sqrt 2
    let β : ℂ := (Complex.I * Real.pi - α) / (2 * Complex.I * Real.pi)
    let c : Fin 2 → ℂ := ![1, 2 * Complex.I * Real.pi]
    let f₀ : (Fin 2 → ℂ) → ℂ := fun z ↦
      (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + 1) +
        trinomialA2 w * Complex.exp (-(α * z 0 + β * z 1 + 1))) /
        (Complex.sqrt 2 * α ^ 2)
    let g₀ : (Fin 2 → ℂ) → ℂ := fun z ↦
      (trinomialA1 w * Complex.exp (-(α * z 0 + β * z 1 + 1)) +
        trinomialA2 w * Complex.exp (α * z 0 + β * z 1 + 1)) /
        (Complex.sqrt 2 * α ^ 2)
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦ f₀ z + Complex.exp (z 1)
    let g : (Fin 2 → ℂ) → ℂ := g₀
    Complex.IsTranscendentalEntireOn f ∧
    Complex.IsTranscendentalEntireOn g ∧
    Complex.IsFiniteOrderOn f ∧
    Complex.IsFiniteOrderOn g ∧
    (¬ ∀ z : Fin 2 → ℂ, f (z + c) = f z) ∧
    (¬ ∀ z : Fin 2 → ℂ, g (z + c) = g z) ∧
    SolvesTrinomialPDDDiffSystem 2 c w f g ∧
    (¬ ∃ (c₁ c₂ : ℂ) (Q : MvPolynomial (Fin 2) ℂ),
      ∀ z : Fin 2 → ℂ,
        f z = c₁ * Complex.exp (MvPolynomial.eval z Q) +
          c₂ * Complex.exp (-MvPolynomial.eval z Q)) := by
  intro w α β c f₀ g₀ f g
  have hw2 : w ^ 2 ≠ 1 := by norm_num [w]
  have hA1 : trinomialA1 w ≠ 0 := trinomialA1_ne_zero hw2
  have hA2 : trinomialA2 w ≠ 0 := trinomialA2_ne_zero hw2
  have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
  have h2ne : Complex.sqrt 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq2; norm_num at hsq2
  have hα2 : α ^ 2 = -2 := by
    dsimp only [α]; rw [mul_pow, Complex.I_sq, hsq2]; norm_num
  have hα_ne : α ≠ 0 := by intro h0; rw [h0] at hα2; norm_num at hα2
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pii_ne : (2 : ℂ) * Complex.I * Real.pi ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hpi_ne
  have hden_ne : Complex.sqrt 2 * α ^ 2 ≠ 0 := mul_ne_zero h2ne (pow_ne_zero 2 hα_ne)
  have hαc_βc : α * c 0 + β * c 1 = Complex.I * Real.pi := by
    simp only [c, β, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rw [div_mul_cancel₀ _ h2pii_ne]
    ring
  have hexp_Lc : Complex.exp (α * c 0 + β * c 1) = -1 := by
    rw [hαc_βc, mul_comm Complex.I _, Complex.exp_pi_mul_I]
  have henexp_Lc : Complex.exp (-(α * c 0 + β * c 1)) = -1 := by
    rw [Complex.exp_neg, hexp_Lc]; norm_num
  have hexp_c1 : Complex.exp (c 1) = 1 := by
    simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (2 : ℂ) * Complex.I * Real.pi = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  let P₁ : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 + 1
  let P₃ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  have hP₁_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P₁ = α * z 0 + β * z 1 + 1 := fun z ↦ by
    simp [P₁]
  have hP₃_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P₃ = z 1 := fun z ↦ by simp [P₃]
  have hnc_x0 : ∀ (Q : MvPolynomial (Fin 2) ℂ) (r : ℂ), r ≠ 0 →
      MvPolynomial.pderiv 0 Q = MvPolynomial.C r → ∀ a : ℂ, Q ≠ MvPolynomial.C a := by
    intro Q r hr hpd a ha
    have := congrArg (MvPolynomial.pderiv 0) ha
    rw [hpd, MvPolynomial.pderiv_C] at this
    have hz := congrArg (MvPolynomial.eval 0) this
    have hz' : r = 0 := by simpa using hz
    exact hr hz'
  have hP₁_nc : ∀ a : ℂ, P₁ ≠ MvPolynomial.C a :=
    hnc_x0 P₁ α hα_ne (by simp [P₁])
  have h2P₁_nc : ∀ a : ℂ, P₁ - (-P₁) ≠ MvPolynomial.C a :=
    hnc_x0 (P₁ - (-P₁)) (2 * α) (mul_ne_zero (by norm_num) hα_ne)
      (by simp [P₁, two_mul])
  have hP₁_P₃_nc : ∀ a : ℂ, P₁ - P₃ ≠ MvPolynomial.C a :=
    hnc_x0 (P₁ - P₃) α hα_ne (by simp [P₁, P₃])
  have hnP₁_P₃_nc : ∀ a : ℂ, (-P₁) - P₃ ≠ MvPolynomial.C a :=
    hnc_x0 ((-P₁) - P₃) (-α) (neg_ne_zero.mpr hα_ne) (by simp [P₁, P₃])
  have hf_trans : Complex.IsTranscendentalEntireOn f := by
    let coeff : Fin 3 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.C (trinomialA1 w / (Complex.sqrt 2 * α ^ 2)),
        MvPolynomial.C (trinomialA2 w / (Complex.sqrt 2 * α ^ 2)), 1]
    let expn : Fin 3 → MvPolynomial (Fin 2) ℂ := ![P₁, -P₁, P₃]
    have hfn : f = fun z : Fin 2 → ℂ ↦
        ∑ i : Fin 3, MvPolynomial.eval z (coeff i) *
          Complex.exp (MvPolynomial.eval z (expn i)) := by
      ext z
      simp [Fin.sum_univ_three, coeff, expn, hP₁_eval, hP₃_eval, f, f₀]
      ring
    rw [hfn]
    refine MvPolynomial.isTranscendentalEntireOn_sum_cexp Finset.univ coeff expn ?_
      (Finset.mem_univ 0) ?_ hP₁_nc
    · intro i _ j _ hij a ha
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact h2P₁_nc a ha
      · exact hP₁_P₃_nc a ha
      · exact h2P₁_nc (-a) (by
          have ha' : -P₁ - P₁ = MvPolynomial.C a := ha
          have : P₁ - -P₁ = -(-P₁ - P₁) := by ring
          rw [this, ha', map_neg])
      · exact hij rfl
      · exact hnP₁_P₃_nc a ha
      · exact hP₁_P₃_nc (-a) (by
          have ha' : P₃ - P₁ = MvPolynomial.C a := ha
          have : P₁ - P₃ = -(P₃ - P₁) := by ring
          rw [this, ha', map_neg])
      · exact hnP₁_P₃_nc (-a) (by
          have ha' : P₃ - -P₁ = MvPolynomial.C a := ha
          have : -P₁ - P₃ = -(P₃ - -P₁) := by ring
          rw [this, ha', map_neg])
      · exact hij rfl
    · intro h0
      have hz := congrArg (MvPolynomial.eval 0) h0
      have hz' : trinomialA1 w = 0 ∨ Complex.sqrt 2 = 0 ∨ α = 0 := by
        simpa [coeff] using hz
      rcases hz' with h | h | h
      · exact hA1 h
      · exact h2ne h
      · exact hα_ne h
  have hg_trans : Complex.IsTranscendentalEntireOn g := by
    have hfn : g = fun z : Fin 2 → ℂ ↦
        (trinomialA1 w / (Complex.sqrt 2 * α ^ 2)) * Complex.exp (MvPolynomial.eval z (-P₁)) +
        (trinomialA2 w / (Complex.sqrt 2 * α ^ 2)) * Complex.exp (MvPolynomial.eval z P₁) := by
      ext z; simp only [g, g₀, hP₁_eval, map_neg]; ring
    rw [hfn]
    exact MvPolynomial.isTranscendentalEntireOn_two_cexp (div_ne_zero hA1 hden_ne)
      (fun a ha ↦ hP₁_nc (-a) (by rw [← neg_neg P₁, ha, map_neg]))
      (fun a ha ↦ h2P₁_nc (-a) (by
        have : P₁ - -P₁ = -(-P₁ - P₁) := by ring
        rw [this, ha, map_neg]))
  have hf₀_ord : Complex.IsFiniteOrderOn f₀ := by
    have h1 := (Complex.cexp_mvPolynomial_isFiniteOrderOn P₁).const_mul
      (trinomialA1 w / (Complex.sqrt 2 * α ^ 2))
    have h2 := (Complex.cexp_mvPolynomial_isFiniteOrderOn (-P₁)).const_mul
      (trinomialA2 w / (Complex.sqrt 2 * α ^ 2))
    rcases h1.add h2 with ⟨A, hA⟩
    refine ⟨A, ?_⟩
    convert hA using 1
    ext z; simp only [f₀, hP₁_eval, map_neg]; ring
  have hf_ord : Complex.IsFiniteOrderOn f := by
    have h3 : Complex.IsFiniteOrderOn (fun z : Fin 2 → ℂ ↦ Complex.exp (z 1)) := by
      simpa [hP₃_eval] using Complex.cexp_mvPolynomial_isFiniteOrderOn P₃
    exact hf₀_ord.add h3
  have hg_ord : Complex.IsFiniteOrderOn g := by
    have h1 := (Complex.cexp_mvPolynomial_isFiniteOrderOn (-P₁)).const_mul
      (trinomialA1 w / (Complex.sqrt 2 * α ^ 2))
    have h2 := (Complex.cexp_mvPolynomial_isFiniteOrderOn P₁).const_mul
      (trinomialA2 w / (Complex.sqrt 2 * α ^ 2))
    rcases h1.add h2 with ⟨A, hA⟩
    refine ⟨A, ?_⟩
    convert hA using 1
    ext z; simp only [g, g₀, hP₁_eval, map_neg]; ring
  have hf₀_shift : ∀ z : Fin 2 → ℂ, f₀ (z + c) = -f₀ z := by
    intro z
    dsimp only [f₀]; simp only [Pi.add_apply]
    have harg : α * (z 0 + c 0) + β * (z 1 + c 1) + 1 =
        (α * z 0 + β * z 1 + 1) + (α * c 0 + β * c 1) := by ring
    have hnarg : -((α * z 0 + β * z 1 + 1) + (α * c 0 + β * c 1)) =
        -(α * z 0 + β * z 1 + 1) + -(α * c 0 + β * c 1) := by ring
    rw [harg, hnarg, Complex.exp_add, Complex.exp_add (-(α * z 0 + β * z 1 + 1)),
      hexp_Lc, henexp_Lc]; ring
  have hg_shift : ∀ z : Fin 2 → ℂ, g (z + c) = -g z := by
    intro z
    dsimp only [g, g₀]; simp only [Pi.add_apply]
    have harg : α * (z 0 + c 0) + β * (z 1 + c 1) + 1 =
        (α * z 0 + β * z 1 + 1) + (α * c 0 + β * c 1) := by ring
    have hnarg : -((α * z 0 + β * z 1 + 1) + (α * c 0 + β * c 1)) =
        -(α * z 0 + β * z 1 + 1) + -(α * c 0 + β * c 1) := by ring
    rw [harg, hnarg, Complex.exp_add, Complex.exp_add, hexp_Lc, henexp_Lc]; ring
  have hf_shift : ∀ z : Fin 2 → ℂ, f (z + c) - f z = -2 * f₀ z := by
    intro z
    dsimp only [f]; simp only [Pi.add_apply]
    rw [Complex.exp_add, hexp_c1, mul_one, hf₀_shift z]
    ring
  have hf₀_0_ne : f₀ 0 ≠ 0 := by
    intro h0
    dsimp only [f₀] at h0
    have hz0 : (0 : Fin 2 → ℂ) 0 = 0 := rfl
    have hz1 : (0 : Fin 2 → ℂ) 1 = 0 := rfl
    rw [hz0, hz1] at h0
    simp only [mul_zero, zero_add] at h0
    have hnum := (div_eq_zero_iff.mp h0).resolve_right hden_ne
    have hre_rhs : (-trinomialA2 w / trinomialA1 w).re < 4 := by
      dsimp only [w]
      rw [trinomialA1_two_errata, trinomialA2_two_errata, complex_sqrt_three_eq]
      have hsqrt_lt : Real.sqrt 3 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hden_r : (Real.sqrt 3 - 3 : ℝ) ≠ 0 := by linarith
      have hcast : -((((Real.sqrt 3 : ℝ) : ℂ) + 3) / 6) / ((((Real.sqrt 3 : ℝ) : ℂ) - 3) / 6) =
          ((-(Real.sqrt 3 + 3) / (Real.sqrt 3 - 3) : ℝ) : ℂ) := by
        push_cast; field_simp [hden_r]
      rw [hcast, Complex.ofReal_re]
      rw [div_lt_iff_of_neg (by linarith)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact trinomial_comb_one_ne_zero hA1 hre_rhs
      (add_comm (trinomialA1 w * Complex.exp 1) _ ▸ hnum)
  have hg0_ne : g 0 ≠ 0 := by
    intro h0
    dsimp only [g, g₀] at h0
    have hz0 : (0 : Fin 2 → ℂ) 0 = 0 := rfl
    have hz1 : (0 : Fin 2 → ℂ) 1 = 0 := rfl
    rw [hz0, hz1] at h0
    simp only [mul_zero, zero_add] at h0
    have hnum := (div_eq_zero_iff.mp h0).resolve_right hden_ne
    have hre_rhs : (-trinomialA1 w / trinomialA2 w).re < 4 := by
      dsimp only [w]
      rw [trinomialA1_two_errata, trinomialA2_two_errata, complex_sqrt_three_eq]
      have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hden_r : (Real.sqrt 3 + 3 : ℝ) ≠ 0 := by linarith
      have hcast : -((((Real.sqrt 3 : ℝ) : ℂ) - 3) / 6) / ((((Real.sqrt 3 : ℝ) : ℂ) + 3) / 6) =
          ((-(Real.sqrt 3 - 3) / (Real.sqrt 3 + 3) : ℝ) : ℂ) := by
        push_cast; field_simp [hden_r]
      rw [hcast, Complex.ofReal_re]
      have hlt1 : -(Real.sqrt 3 - 3) / (Real.sqrt 3 + 3) < 1 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    exact trinomial_comb_one_ne_zero hA2 hre_rhs hnum
  have hf_not_per : ¬ ∀ z : Fin 2 → ℂ, f (z + c) = f z := by
    intro hper
    have h0 := hf_shift 0
    rw [hper 0, sub_self] at h0
    have hzero : (-2 : ℂ) * f₀ 0 = 0 := h0.symm
    exact hf₀_0_ne ((mul_eq_zero.mp hzero).resolve_left (by norm_num))
  have hg_not_per : ¬ ∀ z : Fin 2 → ℂ, g (z + c) = g z := by
    intro hper
    have h0 := hper 0
    rw [hg_shift 0] at h0
    have hzero : (2 : ℂ) * g 0 = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.mpr h0.symm
    exact hg0_ne ((mul_eq_zero.mp hzero).resolve_left (by norm_num))
  have hL_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ α * z 0 + β * z 1 + 1) :=
    (((differentiable_apply 0).const_mul α).add ((differentiable_apply 1).const_mul β)).add
      (differentiable_const 1)
  have hpd_e1 : ∀ z : Fin 2 → ℂ,
      (TauCeti.partialDeriv 0)^[2] (fun u : Fin 2 → ℂ ↦ Complex.exp (u 1)) z = 0 := by
    intro z
    have hfn : (fun u : Fin 2 → ℂ ↦ Complex.exp (u 1)) =
        fun u ↦ Complex.exp (0 * u 0 + 1 * u 1 + (0 : Polynomial ℂ).eval (u 1) + 0) := by
      ext u; simp
    rw [hfn, iterate_partialDeriv_cexp_affine_finTwo 0 1 0 0 2 z]
    simp
  have hpdf : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[2] f z =
      (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + 1) +
        trinomialA2 w * Complex.exp (-(α * z 0 + β * z 1 + 1))) / Complex.sqrt 2 := by
    intro z
    have hL_neg_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ -(α * z 0 + β * z 1 + 1)) :=
      hL_diff.neg
    have hnum_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
        trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + 1) +
          trinomialA2 w * Complex.exp (-(α * z 0 + β * z 1 + 1))) :=
      (hL_diff.cexp.const_mul (trinomialA1 w)).add (hL_neg_diff.cexp.const_mul (trinomialA2 w))
    have hf₀_diff : Differentiable ℂ f₀ := by
      have hmul_diff := hnum_diff.mul_const ((Complex.sqrt 2 * α ^ 2)⁻¹)
      simpa [f₀, div_eq_mul_inv] using hmul_diff
    have he1_diff : Differentiable ℂ (fun u : Fin 2 → ℂ ↦ Complex.exp (u 1)) :=
      (differentiable_apply 1).cexp
    have hf_eq : f = f₀ + fun u : Fin 2 → ℂ ↦ Complex.exp (u 1) := rfl
    rw [hf_eq, TauCeti.iterate_partialDeriv_add hf₀_diff he1_diff 0 2, Pi.add_apply, hpd_e1 z,
      add_zero]
    let L : (Fin 2 → ℂ) → ℂ :=
      fun u ↦ α * u 0 + β * u 1 + (0 : Polynomial ℂ).eval (u 1) + 1
    have hL1 : Differentiable ℂ L := by
      have : L = fun u : Fin 2 → ℂ ↦ α * u 0 + β * u 1 + 1 := by ext u; simp [L]
      rw [this]; exact hL_diff
    have hf₀_sum : f₀ =
        (fun u ↦ (trinomialA1 w / (Complex.sqrt 2 * α ^ 2)) * Complex.exp (L u)) +
        (fun u ↦ (trinomialA2 w / (Complex.sqrt 2 * α ^ 2)) * Complex.exp ((-L) u)) := by
      ext u; simp only [f₀, L, Pi.add_apply, Pi.neg_apply, Polynomial.eval_zero, add_zero]; ring
    rw [hf₀_sum,
      TauCeti.iterate_partialDeriv_add (hL1.cexp.const_mul _) (hL1.neg.cexp.const_mul _) 0 2,
      Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 2,
      TauCeti.iterate_partialDeriv_const_mul _ 0 2]
    dsimp only [L, Pi.neg_apply]
    rw [iterate_partialDeriv_cexp_affine_finTwo α β 1 0 2 z,
      iterate_partialDeriv_cexp_neg_affine_finTwo α β 1 0 2 z]
    simp only [Polynomial.eval_zero, add_zero, neg_sq]
    field_simp [hden_ne]
  have hpdg : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[2] g z =
      (trinomialA1 w * Complex.exp (-(α * z 0 + β * z 1 + 1)) +
        trinomialA2 w * Complex.exp (α * z 0 + β * z 1 + 1)) / Complex.sqrt 2 := by
    intro z
    let L : (Fin 2 → ℂ) → ℂ :=
      fun u ↦ α * u 0 + β * u 1 + (0 : Polynomial ℂ).eval (u 1) + 1
    have hL1 : Differentiable ℂ L := by
      have : L = fun u : Fin 2 → ℂ ↦ α * u 0 + β * u 1 + 1 := by ext u; simp [L]
      rw [this]; exact hL_diff
    have hg_sum : g =
        (fun u ↦ (trinomialA1 w / (Complex.sqrt 2 * α ^ 2)) * Complex.exp ((-L) u)) +
        (fun u ↦ (trinomialA2 w / (Complex.sqrt 2 * α ^ 2)) * Complex.exp (L u)) := by
      ext u; simp only [g, g₀, L, Pi.add_apply, Pi.neg_apply, Polynomial.eval_zero, add_zero]; ring
    rw [hg_sum,
      TauCeti.iterate_partialDeriv_add (hL1.neg.cexp.const_mul _) (hL1.cexp.const_mul _) 0 2,
      Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 2,
      TauCeti.iterate_partialDeriv_const_mul _ 0 2]
    dsimp only [L, Pi.neg_apply]
    rw [iterate_partialDeriv_cexp_neg_affine_finTwo α β 1 0 2 z,
      iterate_partialDeriv_cexp_affine_finTwo α β 1 0 2 z]
    simp only [Polynomial.eval_zero, add_zero, neg_sq]
    field_simp [hden_ne]
  have hdg : ∀ z : Fin 2 → ℂ, g (z + c) - g z =
      (trinomialA2 w * Complex.exp (α * z 0 + β * z 1 + 1) +
        trinomialA1 w * Complex.exp (-(α * z 0 + β * z 1 + 1))) / Complex.sqrt 2 := by
    intro z
    rw [hg_shift z]
    dsimp only [g, g₀]
    rw [hα2]
    field_simp [h2ne]; ring
  have hdf : ∀ z : Fin 2 → ℂ, f (z + c) - f z =
      (trinomialA2 w * Complex.exp (-(α * z 0 + β * z 1 + 1)) +
        trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + 1)) / Complex.sqrt 2 := by
    intro z
    rw [hf_shift z]
    dsimp only [f₀]
    rw [hα2]
    field_simp [h2ne]; ring
  refine ⟨hf_trans, hg_trans, hf_ord, hg_ord, hf_not_per, hg_not_per,
    ⟨fun z ↦ ?_, fun z ↦ ?_⟩, ?_⟩
  · rw [hpdf z, hdg z]
    simpa [add_neg_cancel] using trinomial_reconstruction hw2
      (α * z 0 + β * z 1 + 1) (-(α * z 0 + β * z 1 + 1))
  · rw [hpdg z, hdf z]
    have hrec := trinomial_reconstruction hw2
      (-(α * z 0 + β * z 1 + 1)) (α * z 0 + β * z 1 + 1)
    have h0 : -(α * z 0 + β * z 1 + 1) + (α * z 0 + β * z 1 + 1) = 0 := neg_add_cancel _
    rw [h0, Complex.exp_zero] at hrec
    exact hrec
  · rintro ⟨c₁, c₂, Q, hQ_eq⟩
    let coeff : Fin 5 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.C (trinomialA1 w / (Complex.sqrt 2 * α ^ 2)),
        MvPolynomial.C (trinomialA2 w / (Complex.sqrt 2 * α ^ 2)),
        1, MvPolynomial.C (-c₁), MvPolynomial.C (-c₂)]
    let expn : Fin 5 → MvPolynomial (Fin 2) ℂ := ![P₁, -P₁, P₃, Q, -Q]
    have hsum : ∀ z : Fin 2 → ℂ,
        ∑ i : Fin 5, MvPolynomial.eval z (coeff i) *
          Complex.exp (MvPolynomial.eval z (expn i)) = 0 := by
      intro z
      have hz := hQ_eq z
      dsimp only [f, f₀] at hz
      rw [← hP₁_eval z, ← hP₃_eval z] at hz
      simp [Fin.sum_univ_five, coeff, expn]
      linear_combination hz
    -- In `hsum`, index `2` (`P₃ = X 1`) has coefficient `1 ≠ 0`, so `Q - P₃ = C d` or
    -- `-Q - P₃ = C d`. Either way `pderiv 0 Q = 0`, isolating `0` (`P₁`) and forcing `A₁ = 0`.
    have hQ_pd0 : MvPolynomial.pderiv 0 Q = 0 := by
      have hmatch3 : (∃ d : ℂ, Q - P₃ = MvPolynomial.C d) ∨
          (∃ d : ℂ, -Q - P₃ = MvPolynomial.C d) := by
        by_contra hnone
        push Not at hnone
        have hiso2 : ∀ j ∈ (Finset.univ : Finset (Fin 5)), j ≠ 2 →
            ∀ d : ℂ, expn j - expn 2 ≠ MvPolynomial.C d := by
          intro j _ hj d hd
          fin_cases j
          · exact hP₁_P₃_nc d hd
          · exact hnP₁_P₃_nc d hd
          · exact hj rfl
          · exact hnone.1 d hd
          · exact hnone.2 d hd
        have hc2 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
          Finset.univ coeff expn hsum (Finset.mem_univ 2) hiso2
        have h00 := congrArg (MvPolynomial.eval 0) hc2
        simp [coeff] at h00
      rcases hmatch3 with ⟨d, hd⟩ | ⟨d, hd⟩
      · have hpd := congrArg (MvPolynomial.pderiv 0) hd
        simp only [P₃, map_sub, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C] at hpd
        simpa using hpd
      · have hpd := congrArg (MvPolynomial.pderiv 0) hd
        simp only [P₃, map_sub, map_neg, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C] at hpd
        have : -MvPolynomial.pderiv 0 Q = 0 := by simpa using hpd
        exact neg_eq_zero.mp this
    have hiso0 : ∀ j ∈ (Finset.univ : Finset (Fin 5)), j ≠ 0 →
        ∀ d : ℂ, expn j - expn 0 ≠ MvPolynomial.C d := by
      intro j _ hj d hd
      fin_cases j
      · exact hj rfl
      · exact h2P₁_nc (-d) (by
          have hd' : -P₁ - P₁ = MvPolynomial.C d := hd
          have : P₁ - -P₁ = -(-P₁ - P₁) := by ring
          rw [this, hd', map_neg])
      · exact hP₁_P₃_nc (-d) (by
          have hd' : P₃ - P₁ = MvPolynomial.C d := hd
          have : P₁ - P₃ = -(P₃ - P₁) := by ring
          rw [this, hd', map_neg])
      · exact hnc_x0 (Q - P₁) (-α) (neg_ne_zero.mpr hα_ne)
          (by simp [P₁, hQ_pd0]) d hd
      · exact hnc_x0 (-Q - P₁) (-α) (neg_ne_zero.mpr hα_ne)
          (by simp [P₁, hQ_pd0]) d hd
    have hc0 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      Finset.univ coeff expn hsum (Finset.mem_univ 0) hiso0
    have h00 := congrArg (MvPolynomial.eval 0) hc0
    have h00' : trinomialA1 w = 0 ∨ Complex.sqrt 2 = 0 ∨ α = 0 := by
      simpa [coeff] using h00
    rcases h00' with h | h | h
    · exact hA1 h
    · exact h2ne h
    · exact hα_ne h

/-- **Counterexample 3 (degenerate $\alpha = 0$ branch)**:
for $k = 1$, $w = 2$, and $c = (0, 2\pi i)$, the functions
$$f(z_0, z_1) = g(z_0, z_1) = z_0 U(z_1) + \frac{z_1}{2\pi i} V(z_1),$$
where $U(z_1) = \frac{A_1 e^{z_1} + A_2 e^{-z_1}}{\sqrt{2}}$ and
$V(z_1) = \frac{A_2 e^{z_1} + A_1 e^{-z_1}}{\sqrt{2}}$, satisfy every hypothesis of Theorem
`\ref{t3}` (`IsTranscendentalEntireOn`, `IsFiniteOrderOn`, non-$c$-periodicity, and system
`\eqref{e1.6}`), yet $\partial_{z_0} f$ is independent of $z_0$ ($\alpha = 0$), so $(f, g)$ cannot
belong to Theorem `\ref{t3}`(i) or (ii) where $\alpha^k \neq 0$. -/
theorem counterexample_theorem3_alpha_zero :
    let w : ℂ := 2
    let c : Fin 2 → ℂ := ![0, 2 * Complex.I * Real.pi]
    let U : ℂ → ℂ := fun z₂ ↦
      (trinomialA1 w * Complex.exp z₂ + trinomialA2 w * Complex.exp (-z₂)) / Complex.sqrt 2
    let V : ℂ → ℂ := fun z₂ ↦
      (trinomialA2 w * Complex.exp z₂ + trinomialA1 w * Complex.exp (-z₂)) / Complex.sqrt 2
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦
      z 0 * U (z 1) + (z 1 / (2 * Complex.I * Real.pi)) * V (z 1)
    let g : (Fin 2 → ℂ) → ℂ := f
    Complex.IsTranscendentalEntireOn f ∧
    Complex.IsTranscendentalEntireOn g ∧
    Complex.IsFiniteOrderOn f ∧
    Complex.IsFiniteOrderOn g ∧
    (¬ ∀ z : Fin 2 → ℂ, f (z + c) = f z) ∧
    (¬ ∀ z : Fin 2 → ℂ, g (z + c) = g z) ∧
    SolvesTrinomialPDDDiffSystem 1 c w f g ∧
    (∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[1] f z = (TauCeti.partialDeriv 0)^[1] f ![0, z 1]) ∧
    (¬ ∃ (α β γ : ℂ) (Φ₁ : Polynomial ℂ),
      α ≠ 0 ∧
      ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[1] f z =
        (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) +
          trinomialA2 w * Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ))) /
          Complex.sqrt 2) := by
  intro w c U V f g
  have hw2 : w ^ 2 ≠ 1 := by norm_num [w]
  have hA1 : trinomialA1 w ≠ 0 := trinomialA1_ne_zero hw2
  have hA2 : trinomialA2 w ≠ 0 := trinomialA2_ne_zero hw2
  have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
  have h2ne : Complex.sqrt 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq2; norm_num at hsq2
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pii_ne : (2 : ℂ) * Complex.I * Real.pi ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hpi_ne
  have hexp_2pi : Complex.exp (2 * Complex.I * Real.pi) = 1 := by
    rw [show (2 : ℂ) * Complex.I * Real.pi = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  have henexp_2pi : Complex.exp (-(2 * Complex.I * Real.pi)) = 1 := by
    rw [Complex.exp_neg, hexp_2pi, inv_one]
  have hU_per : ∀ z₂ : ℂ, U (z₂ + 2 * Complex.I * Real.pi) = U z₂ := fun z₂ ↦ by
    dsimp only [U]
    rw [Complex.exp_add, neg_add, Complex.exp_add, hexp_2pi, henexp_2pi, mul_one, mul_one]
  have hV_per : ∀ z₂ : ℂ, V (z₂ + 2 * Complex.I * Real.pi) = V z₂ := fun z₂ ↦ by
    dsimp only [V]
    rw [Complex.exp_add, neg_add, Complex.exp_add, hexp_2pi, henexp_2pi, mul_one, mul_one]
  have hU_diff : Differentiable ℂ U :=
    ((Complex.differentiable_exp.const_mul _).add
      ((Complex.differentiable_exp.comp differentiable_neg).const_mul _)).div_const _
  have hV_diff : Differentiable ℂ V :=
    ((Complex.differentiable_exp.const_mul _).add
      ((Complex.differentiable_exp.comp differentiable_neg).const_mul _)).div_const _
  have hf_diff : Differentiable ℂ f := by
    have hz0 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 0) := differentiable_apply 0
    have hz1 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 1) := differentiable_apply 1
    have hcomb := (hz0.mul (hU_diff.comp hz1)).add
      ((hz1.mul_const ((2 * Complex.I * Real.pi)⁻¹)).mul (hV_diff.comp hz1))
    exact hcomb
  have hf_trans : Complex.IsTranscendentalEntireOn f := by
    refine ⟨hf_diff, fun P hP ↦ ?_⟩
    let q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![0, Polynomial.X] P
    have hq_eval : ∀ t : ℂ, q.eval t = MvPolynomial.eval ![0, t] P := fun t ↦ by
      clear hP
      dsimp only [q]
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ hp₁ hp₂ =>
        rw [MvPolynomial.eval₂_add, MvPolynomial.eval_add, Polynomial.eval_add, hp₁, hp₂]
      | mul_X p₁ i hp₁ =>
        fin_cases i
        · simp
        · simp [hp₁]
    let coeff : Fin 3 → Polynomial ℂ :=
      ![Polynomial.C (trinomialA2 w) * Polynomial.X,
        Polynomial.C (trinomialA1 w) * Polynomial.X,
        Polynomial.C (-(Complex.sqrt 2 * (2 * Complex.I * Real.pi))) * q]
    let expn : Fin 3 → Polynomial ℂ := ![Polynomial.X, -Polynomial.X, 0]
    have hsum : ∀ t : ℂ,
        ∑ i : Fin 3, (coeff i).eval t * Complex.exp ((expn i).eval t) = 0 := by
      intro t
      have ht := congrFun hP ![0, t]
      dsimp only [f, V] at ht
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add] at ht
      rw [← hq_eval t] at ht
      have hmul := congrArg (· * (Complex.sqrt 2 * (2 * Complex.I * Real.pi))) ht
      field_simp [h2ne, h2pii_ne] at hmul
      simp [Fin.sum_univ_three, coeff, expn]
      linear_combination hmul
    have hX_nc : ∀ a : ℂ, Polynomial.X ≠ Polynomial.C a := by
      intro a ha
      have := congrArg (fun p : Polynomial ℂ ↦ p.eval 1 - p.eval 0) ha
      simp at this
    have hc0 := Polynomial.sum_mul_cexp_eq_zero_of_pairwise_nonconst_sub
      Finset.univ coeff expn (by
        intro i _ j _ hij a ha
        have hX01 : expn 0 - expn 1 = Polynomial.C 2 * Polynomial.X := by
          apply Polynomial.funext; intro t; simp [expn]; ring
        have hX10 : expn 1 - expn 0 = Polynomial.C (-2) * Polynomial.X := by
          apply Polynomial.funext; intro t; simp [expn]; ring
        fin_cases i <;> fin_cases j
        · exact hij rfl
        · exact hX_nc (a / 2) (by
            apply Polynomial.funext; intro t
            have hz := congrArg (fun p : Polynomial ℂ ↦ p.eval t) (hX01.symm.trans ha)
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hz ⊢
            linear_combination (1 / 2 : ℂ) * hz)
        · exact hX_nc a (by simpa [expn] using ha)
        · exact hX_nc (-a / 2) (by
            apply Polynomial.funext; intro t
            have hz := congrArg (fun p : Polynomial ℂ ↦ p.eval t) (hX10.symm.trans ha)
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hz ⊢
            linear_combination -(1 / 2 : ℂ) * hz)
        · exact hij rfl
        · have ha' : -Polynomial.X - 0 = Polynomial.C a := by simpa [expn] using ha
          exact hX_nc (-a) (by
            apply Polynomial.funext; intro t
            have hz := congrArg (fun p : Polynomial ℂ ↦ p.eval t) ha'
            simp only [Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_X,
              Polynomial.eval_zero, Polynomial.eval_C] at hz ⊢
            linear_combination -hz)
        · have ha' : 0 - Polynomial.X = Polynomial.C a := by simpa [expn] using ha
          exact hX_nc (-a) (by
            apply Polynomial.funext; intro t
            have hz := congrArg (fun p : Polynomial ℂ ↦ p.eval t) ha'
            simp only [Polynomial.eval_sub, Polynomial.eval_zero, Polynomial.eval_X,
              Polynomial.eval_C] at hz ⊢
            linear_combination -hz)
        · have ha' : 0 - -Polynomial.X = Polynomial.C a := by simpa [expn] using ha
          exact hX_nc a (by
            apply Polynomial.funext; intro t
            have hz := congrArg (fun p : Polynomial ℂ ↦ p.eval t) ha'
            simp only [Polynomial.eval_sub, Polynomial.eval_zero, Polynomial.eval_neg,
              Polynomial.eval_X, Polynomial.eval_C] at hz ⊢
            linear_combination hz)
        · exact hij rfl)
      hsum 0 (Finset.mem_univ 0)
    have h1 := congrArg (fun p : Polynomial ℂ ↦ p.eval 1) hc0
    exact hA2 (by simpa [coeff] using h1)
  have hf_ord : Complex.IsFiniteOrderOn f := by
    let X₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
    have hX₁_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z X₁ = z 1 := fun z ↦ by simp [X₁]
    have hU_ord : Complex.IsFiniteOrderOn (fun z : Fin 2 → ℂ ↦ U (z 1)) := by
      have h1 := (Complex.cexp_mvPolynomial_isFiniteOrderOn X₁).const_mul
        (trinomialA1 w / Complex.sqrt 2)
      have h2 := (Complex.cexp_mvPolynomial_isFiniteOrderOn (-X₁)).const_mul
        (trinomialA2 w / Complex.sqrt 2)
      rcases h1.add h2 with ⟨A, hA⟩
      refine ⟨A, ?_⟩
      convert hA using 1
      ext z; simp only [U, hX₁_eval, map_neg]; ring
    have hV_ord : Complex.IsFiniteOrderOn (fun z : Fin 2 → ℂ ↦ V (z 1)) := by
      have h1 := (Complex.cexp_mvPolynomial_isFiniteOrderOn X₁).const_mul
        (trinomialA2 w / Complex.sqrt 2)
      have h2 := (Complex.cexp_mvPolynomial_isFiniteOrderOn (-X₁)).const_mul
        (trinomialA1 w / Complex.sqrt 2)
      rcases h1.add h2 with ⟨A, hA⟩
      refine ⟨A, ?_⟩
      convert hA using 1
      ext z; simp only [V, hX₁_eval, map_neg]; ring
    have hz0_ord : Complex.IsFiniteOrderOn (fun z : Fin 2 → ℂ ↦ z 0) := by
      simpa using Complex.mvPolynomial_isFiniteOrderOn (MvPolynomial.X (0 : Fin 2))
    have hz1_ord :
        Complex.IsFiniteOrderOn (fun z : Fin 2 → ℂ ↦ z 1 / (2 * Complex.I * Real.pi)) := by
      rcases (Complex.mvPolynomial_isFiniteOrderOn X₁).const_mul (1 / (2 * Complex.I * Real.pi))
        with ⟨A, hA⟩
      refine ⟨A, ?_⟩
      convert hA using 1
      ext z; simp [hX₁_eval, div_eq_mul_inv, mul_comm]
    exact (hz0_ord.mul hU_ord).add (hz1_ord.mul hV_ord)
  have hshift : ∀ z : Fin 2 → ℂ, f (z + c) - f z = V (z 1) := by
    intro z
    dsimp only [f]
    simp only [c, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
      hU_per, hV_per]
    rw [add_div, div_self h2pii_ne]
    ring
  have hf_not_per : ¬ ∀ z : Fin 2 → ℂ, f (z + c) = f z := by
    intro hper
    have h0 := hshift 0
    rw [hper 0, sub_self] at h0
    dsimp only [V] at h0
    simp only [Pi.zero_apply, Complex.exp_zero, neg_zero, mul_one] at h0
    have h0' : trinomialA2 w + trinomialA1 w = 0 := by
      have hmul := congrArg (· * Complex.sqrt 2) h0
      rw [zero_mul, div_mul_cancel₀ _ h2ne] at hmul
      exact hmul.symm
    dsimp only [w] at h0'
    rw [trinomialA1_two_errata, trinomialA2_two_errata] at h0'
    have : Complex.sqrt 3 = 0 := by linear_combination (3 : ℂ) * h0'
    exact Complex.sq_sqrt 3 |> fun hsq3 ↦ by rw [this] at hsq3; norm_num at hsq3
  have hpdf : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[1] f z = U (z 1) := by
    intro z
    rw [iterate_one, TauCeti.partialDeriv_eq_deriv_update (hf_diff z) 0]
    have hfn : (fun s : ℂ ↦ f (Function.update z 0 s)) =
        fun s : ℂ ↦ s * U (z 1) + (z 1 / (2 * Complex.I * Real.pi)) * V (z 1) := by
      ext s; simp [f]
    rw [hfn]
    have hd1 : HasDerivAt (fun s : ℂ ↦ s * U (z 1)) (1 * U (z 1)) (z 0) :=
      (hasDerivAt_id (z 0)).mul_const (U (z 1))
    have hd2 := hd1.add_const ((z 1 / (2 * Complex.I * Real.pi)) * V (z 1))
    rw [hd2.deriv, one_mul]
  refine ⟨hf_trans, hf_trans, hf_ord, hf_ord, hf_not_per, hf_not_per,
    ⟨fun z ↦ ?_, fun z ↦ ?_⟩, fun z ↦ ?_, ?_⟩
  · rw [hpdf z, hshift z]
    simpa [add_neg_cancel] using trinomial_reconstruction hw2 (z 1) (-z 1)
  · rw [hpdf z, hshift z]
    simpa [add_neg_cancel] using trinomial_reconstruction hw2 (z 1) (-z 1)
  · rw [hpdf z, hpdf ![0, z 1]]; simp
  · rintro ⟨α, β, γ, Φ₁, hα_ne, hform⟩
    have h0 := hform ![0, 0]
    rw [hpdf ![0, 0]] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at h0
    set d : ℂ := β * 0 + Φ₁.eval 0 + γ
    have h0' : U 0 = (trinomialA1 w * Complex.exp d +
        trinomialA2 w * Complex.exp (-d)) / Complex.sqrt 2 := by
      simpa [d] using h0
    have hmul0 := congrArg (· * Complex.sqrt 2) h0'
    field_simp [h2ne] at hmul0
    have hstep1 := hform ![((1 : ℝ) : ℂ) / α, 0]
    rw [hpdf ![((1 : ℝ) : ℂ) / α, 0]] at hstep1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero] at hstep1
    have hrat1 := cexp_shift_eq_ratio (by dsimp only [d]; ring) h2ne hα_ne hmul0 1
      zero_lt_one hstep1
    have hstep2 := hform ![((2 : ℝ) : ℂ) / α, 0]
    rw [hpdf ![((2 : ℝ) : ℂ) / α, 0]] at hstep2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero] at hstep2
    have hrat2 := cexp_shift_eq_ratio (by dsimp only [d]; ring) h2ne hα_ne hmul0 2
      (by norm_num) hstep2
    have heq12 : Complex.exp ((2 : ℝ) : ℂ) = Complex.exp ((1 : ℝ) : ℂ) := by
      have hmul := hrat2.symm.trans hrat1
      exact (mul_right_inj' (mul_ne_zero hA1 (Complex.exp_ne_zero d))).mp hmul
    have he1 : Complex.exp ((1 : ℝ) : ℂ) = 1 := by
      have h2 : ((2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) := by norm_num
      rw [h2, Complex.exp_add] at heq12
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) (heq12.trans (mul_one _).symm)
    have hreal : Real.exp 1 = 1 := by
      have := congrArg Complex.re he1
      rw [← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re] at this
      exact this
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

end Papers.arxiv_2311_00011
