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
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2311_00011.Basic
public import Papers.arxiv_2311_00011.Theorem2Defs
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Borel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Counterexample for Theorem 2 of `arXiv:2311.00011`

This module constructs and verifies a concrete counterexample on genuine finite-order
transcendental entire solutions $(f, g)$ of system `\eqref{e2.3}` in `arXiv:2311.00011`
(`main.tex` lines 137–152), demonstrating why the non-degeneracy hypothesis
$\partial_{z_0}^k f \neq 0$, $\partial_{z_0}^k g \neq 0$ in
`Papers.arxiv_2311_00011.characterization_trinomial_pdd_system` is necessary:

* `Papers.arxiv_2311_00011.counterexample_theorem2_degenerate_derivative`:
  for $k = 1$, $w = 2$, $c = (1, 2\pi i)$, and $g_1(z) = g_2(z) = 2 z_1$, the functions
  $f(z) = g(z) = e^{z_1}$ are finite-order transcendental entire on $\mathbb{C}^2$ and satisfy
  `\eqref{e2.3}` with $\partial_{z_0} f \equiv \partial_{z_0} g \equiv 0$, yet belong to none of
  the three families `TrinomialPDDCase1`, `TrinomialPDDCase2`, or `TrinomialPDDCase3` (since
  $a_1 \neq 0$ in Branch (i) and $a_1^k \neq 0, b_1^k \neq 0$ in Branches (ii)–(iii)).
-/

@[expose] public section

namespace Papers.arxiv_2311_00011

private lemma mvPoly_ne_C_of_two_pts {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (z₀ z₁ : Fin n → ℂ) (hne : MvPolynomial.eval z₀ P ≠ MvPolynomial.eval z₁ P) (a : ℂ) :
    P ≠ MvPolynomial.C a := by
  intro heq
  apply hne
  have h0 := congrArg (MvPolynomial.eval z₀) heq
  have h1 := congrArg (MvPolynomial.eval z₁) heq
  simp only [MvPolynomial.eval_C] at h0 h1
  rw [h0, h1]

private lemma not_two_exp_eq_single_exp {w : ℂ} (hw1 : w ^ 2 ≠ 1)
    (P₁ P₂ : MvPolynomial (Fin 2) ℂ)
    (hdiff_nonconst : ∀ d : ℂ, P₁ - P₂ ≠ MvPolynomial.C d)
    (heq : ∀ z : Fin 2 → ℂ,
      Complex.exp (z 1) =
        (trinomialA2 w * Complex.exp (MvPolynomial.eval z P₂) +
          trinomialA1 w * Complex.exp (MvPolynomial.eval z P₁)) / Complex.sqrt 2) :
    False := by
  have hA1 : trinomialA1 w ≠ 0 := trinomialA1_ne_zero hw1
  have hA2 : trinomialA2 w ≠ 0 := trinomialA2_ne_zero hw1
  have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
  have h2ne : Complex.sqrt 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq2; norm_num at hsq2
  let X₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  by_cases hP1_X1 : ∃ d : ℂ, P₁ - X₁ = MvPolynomial.C d
  · obtain ⟨d, hd⟩ := hP1_X1
    have hP2_X1 : ∀ d' : ℂ, P₂ - X₁ ≠ MvPolynomial.C d' := by
      intro d' hd'
      apply hdiff_nonconst (d - d')
      have : P₁ - P₂ = (P₁ - X₁) - (P₂ - X₁) := by ring
      rw [this, hd, hd', map_sub]
    let coeff : Fin 3 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.C (trinomialA2 w), MvPolynomial.C (trinomialA1 w),
        MvPolynomial.C (-Complex.sqrt 2)]
    let expn : Fin 3 → MvPolynomial (Fin 2) ℂ := ![P₂, P₁, X₁]
    have hsum : ∀ z : Fin 2 → ℂ,
        ∑ i : Fin 3, MvPolynomial.eval z (coeff i) *
          Complex.exp (MvPolynomial.eval z (expn i)) = 0 := by
      intro z
      have hz := congrArg (· * Complex.sqrt 2) (heq z)
      rw [div_mul_cancel₀ _ h2ne] at hz
      simp [Fin.sum_univ_three, coeff, expn, X₁]
      linear_combination -hz
    have hc0 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      Finset.univ coeff expn hsum (Finset.mem_univ 0) fun j _ hj a ↦ by
        fin_cases j
        · exact absurd rfl hj
        · exact hdiff_nonconst a
        · intro ha
          have ha' : X₁ - P₂ = MvPolynomial.C a := by simpa [expn] using ha
          apply hP2_X1 (-a)
          calc P₂ - X₁ = -(X₁ - P₂) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp
    have h00 := congrArg (MvPolynomial.eval 0) hc0
    simp only [coeff, Matrix.cons_val_zero, MvPolynomial.eval_C, map_zero] at h00
    exact hA2 h00
  · push Not at hP1_X1
    let coeff : Fin 3 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.C (trinomialA1 w), MvPolynomial.C (trinomialA2 w),
        MvPolynomial.C (-Complex.sqrt 2)]
    let expn : Fin 3 → MvPolynomial (Fin 2) ℂ := ![P₁, P₂, X₁]
    have hsum : ∀ z : Fin 2 → ℂ,
        ∑ i : Fin 3, MvPolynomial.eval z (coeff i) *
          Complex.exp (MvPolynomial.eval z (expn i)) = 0 := by
      intro z
      have hz := congrArg (· * Complex.sqrt 2) (heq z)
      rw [div_mul_cancel₀ _ h2ne] at hz
      simp [Fin.sum_univ_three, coeff, expn, X₁]
      linear_combination -hz
    have hc0 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      Finset.univ coeff expn hsum (Finset.mem_univ 0) fun j _ hj a ↦ by
        fin_cases j
        · exact absurd rfl hj
        · intro ha
          have ha' : P₂ - P₁ = MvPolynomial.C a := by simpa [expn] using ha
          apply hdiff_nonconst (-a)
          calc P₁ - P₂ = -(P₂ - P₁) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp
        · intro ha
          have ha' : X₁ - P₁ = MvPolynomial.C a := by simpa [expn] using ha
          apply hP1_X1 (-a)
          calc P₁ - X₁ = -(X₁ - P₁) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp
    have h00 := congrArg (MvPolynomial.eval 0) hc0
    simp only [coeff, Matrix.cons_val_zero, MvPolynomial.eval_C, map_zero] at h00
    exact hA1 h00

private lemma eval_eval₂_X1 (Φ : Polynomial ℂ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) Φ) = Φ.eval (z 1) := by
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m r => simp

/-- **Counterexample for Theorem `\ref{t2}` (omitted non-degeneracy $\partial_{z_0}^k f \neq 0$,
$\partial_{z_0}^k g \neq 0$)**:
for $k = 1$, $w = 2$, $c = (1, 2\pi i)$, and $g_1(z) = g_2(z) = 2 z_1$, the functions
$f(z) = g(z) = e^{z_1}$ are finite-order transcendental entire on $\mathbb{C}^2$ and solve
system `\eqref{e2.3}`, yet satisfy none of the three families `TrinomialPDDCase1`,
`TrinomialPDDCase2`, or `TrinomialPDDCase3`. -/
theorem counterexample_theorem2_degenerate_derivative :
    let w : ℂ := 2
    let c : Fin 2 → ℂ := ![1, 2 * Complex.I * Real.pi]
    let g₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.C 2 * MvPolynomial.X 1
    let g₂ : MvPolynomial (Fin 2) ℂ := MvPolynomial.C 2 * MvPolynomial.X 1
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦ Complex.exp (z 1)
    let g : (Fin 2 → ℂ) → ℂ := fun z ↦ Complex.exp (z 1)
    Complex.IsTranscendentalEntireOn f ∧
    Complex.IsTranscendentalEntireOn g ∧
    Complex.IsFiniteOrderOn f ∧
    Complex.IsFiniteOrderOn g ∧
    (∀ z : Fin 2 → ℂ,
      ((TauCeti.partialDeriv 0)^[1] f z) ^ 2 +
        2 * w * ((TauCeti.partialDeriv 0)^[1] f z) * g (z + c) + g (z + c) ^ 2 =
        Complex.exp (MvPolynomial.eval z g₁)) ∧
    (∀ z : Fin 2 → ℂ,
      ((TauCeti.partialDeriv 0)^[1] g z) ^ 2 +
        2 * w * ((TauCeti.partialDeriv 0)^[1] g z) * f (z + c) + f (z + c) ^ 2 =
        Complex.exp (MvPolynomial.eval z g₂)) ∧
    ¬ TrinomialPDDCase1 1 c w g₁ g₂ f g ∧
    ¬ TrinomialPDDCase2 1 c w g₁ g₂ f g ∧
    ¬ TrinomialPDDCase3 1 c w g₁ g₂ f g := by
  intro w c g₁ g₂ f g
  have hw1 : w ^ 2 ≠ 1 := by norm_num [w]
  have hX1_nc : ∀ a : ℂ, MvPolynomial.X (1 : Fin 2) ≠ MvPolynomial.C a :=
    mvPoly_ne_C_of_two_pts (MvPolynomial.X 1) ![0, 0] ![0, 1] (by simp)
  have hf_eqP : f = fun z : Fin 2 → ℂ ↦ 1 * Complex.exp (MvPolynomial.eval z (MvPolynomial.X 1)) :=
    funext fun z ↦ by simp [f]
  have hf_trans : Complex.IsTranscendentalEntireOn f := by
    rw [hf_eqP]
    exact MvPolynomial.isTranscendentalEntireOn_const_mul_cexp one_ne_zero hX1_nc
  have hf_ord : Complex.IsFiniteOrderOn f := by
    simpa [f] using Complex.cexp_mvPolynomial_isFiniteOrderOn (MvPolynomial.X (1 : Fin 2))
  have hpdf : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[1] f z = 0 := by
    intro z
    have hfn : f = fun u : Fin 2 → ℂ ↦
        Complex.exp (0 * u 0 + 1 * u 1 + (0 : Polynomial ℂ).eval (u 1) + 0) :=
      funext fun u ↦ by simp [f]
    rw [hfn, iterate_partialDeriv_cexp_affine_finTwo 0 1 0 0 1 z]
    simp
  have hshift : ∀ z : Fin 2 → ℂ, f (z + c) = Complex.exp (z 1) := by
    intro z
    simp only [f, c, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.exp_add]
    have h2pi : 2 * Complex.I * Real.pi = 2 * Real.pi * Complex.I := by ring
    rw [h2pi, Complex.exp_two_pi_mul_I, mul_one]
  refine ⟨hf_trans, hf_trans, hf_ord, hf_ord, fun z ↦ ?_, fun z ↦ ?_, ?_, ?_, ?_⟩
  · have hgc : g (z + c) = Complex.exp (z 1) := hshift z
    rw [hpdf z, hgc]
    simp only [g₁, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sq, ← Complex.exp_add]
    ring_nf
  · rw [hpdf z, hshift z]
    simp only [g₂, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sq, ← Complex.exp_add]
    ring_nf
  · rintro ⟨a₁, a₂, d₁, d₂, ξ₁, ξ₂, χ, _, _, ha₁, _, _, _, _, hf_eq, _, _, _⟩
    have h0 := hf_eq ![0, 0]
    have h1 := hf_eq ![1 / a₁, 0]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.exp_zero, mul_zero, zero_add,
      add_zero] at h0 h1
    set K : ℂ := (trinomialA2 w * ξ₂ + trinomialA1 w * ξ₂⁻¹) / Complex.sqrt 2
    set E₀ : ℂ := (χ.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂) / 2
    have h0' : (1 : ℂ) = K * Complex.exp E₀ := by simpa [K, E₀] using h0
    have harg : (a₁ * (1 / a₁) + χ.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂) / 2 = E₀ + 1 / 2 := by
      have ha_inv : a₁ * (1 / a₁) = 1 := mul_one_div_cancel ha₁
      dsimp only [E₀]; linear_combination (1 / 2 : ℂ) * ha_inv
    have h1' : (1 : ℂ) = K * Complex.exp (E₀ + 1 / 2) := by
      rw [harg] at h1; exact h1
    rw [Complex.exp_add, ← mul_assoc, ← h0', one_mul] at h1'
    have hre := congrArg Complex.re h1'.symm
    have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [← hcast, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re] at hre
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  · rintro ⟨a₁, a₂, b₁, b₂, d₁, d₂, d₃, d₄, Φ₁, Ψ₁, _, _, _, _, _, hf_eq, _, hbr⟩
    let P₁ : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C a₂ * MvPolynomial.X 1 +
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) Φ₁ +
        MvPolynomial.C (-(a₁ * c 0 + a₂ * c 1) + d₂)
    let P₂ : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C b₁ * MvPolynomial.X 0 + MvPolynomial.C b₂ * MvPolynomial.X 1 +
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) Ψ₁ +
        MvPolynomial.C (-(b₁ * c 0 + b₂ * c 1) + d₄)
    have hP₁_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P₁ =
        a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₂ := by
      intro z
      simp only [P₁, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, eval_eval₂_X1]
      ring
    have hP₂_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P₂ =
        b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1) - (b₁ * c 0 + b₂ * c 1) + d₄ := by
      intro z
      simp only [P₂, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, eval_eval₂_X1]
      ring
    by_cases hP12 : ∃ d : ℂ, P₁ - P₂ = MvPolynomial.C d
    · obtain ⟨d, hd⟩ := hP12
      have ha₁_eq_b₁ : a₁ = b₁ := by
        have h0 := congrArg (MvPolynomial.eval ![0, 0]) hd
        have h1 := congrArg (MvPolynomial.eval ![1, 0]) hd
        simp only [map_sub, hP₁_eval, hP₂_eval, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, zero_add, mul_one, MvPolynomial.eval_C] at h0 h1
        linear_combination h1 - h0
      have hb₁_zero : b₁ = 0 := by
        by_contra hb₁_ne
        have h0 := hf_eq ![0, 0]
        have hhalf := hf_eq ![1 / (2 * b₁), 0]
        simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.exp_zero, mul_zero,
          zero_add, add_zero] at h0 hhalf
        have hb1_half : b₁ * (1 / (2 * b₁)) = 1 / 2 := by field_simp [hb₁_ne]
        have ha1_half : a₁ * (1 / (2 * b₁)) = 1 / 2 := by rw [ha₁_eq_b₁, hb1_half]
        have hP₁h : a₁ * (1 / (2 * b₁)) + Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂ =
            (Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂) + 1 / 2 := by
          rw [ha1_half]; ring
        have hP₂h : b₁ * (1 / (2 * b₁)) + Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄ =
            (Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄) + 1 / 2 := by
          rw [hb1_half]; ring
        have hexp1 : Complex.exp ((Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂) + 1 / 2) =
            Complex.exp (Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂) * Complex.exp (1 / 2) :=
          Complex.exp_add _ _
        have hexp2 : Complex.exp ((Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄) + 1 / 2) =
            Complex.exp (Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄) * Complex.exp (1 / 2) :=
          Complex.exp_add _ _
        rw [hP₁h, hP₂h, hexp1, hexp2] at hhalf
        have hhalf' : (1 : ℂ) = ((trinomialA2 w *
            Complex.exp (Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄) +
          trinomialA1 w *
            Complex.exp (Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂)) /
          Complex.sqrt 2) * Complex.exp (1 / 2 : ℂ) := by
          calc (1 : ℂ) = (trinomialA2 w *
                (Complex.exp (Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄) * Complex.exp (1 / 2)) +
              trinomialA1 w *
                (Complex.exp (Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂) * Complex.exp (1 / 2))) /
              Complex.sqrt 2 := hhalf
            _ = ((trinomialA2 w *
                Complex.exp (Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄) +
              trinomialA1 w *
                Complex.exp (Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂)) /
              Complex.sqrt 2) * Complex.exp (1 / 2 : ℂ) := by ring
        rw [← h0, one_mul] at hhalf'
        have hre := congrArg Complex.re hhalf'.symm
        have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
        rw [← hcast, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re] at hre
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      have ha₁_zero : a₁ = 0 := ha₁_eq_b₁.trans hb₁_zero
      rcases hbr with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;>
        simp [ha₁_zero] at h1
    · push Not at hP12
      exact not_two_exp_eq_single_exp hw1 P₁ P₂ hP12 fun z ↦ by
        have hfz := hf_eq z
        dsimp only [f] at hfz
        rw [hfz, hP₁_eval z, hP₂_eval z]
  · rintro ⟨a₁, a₂, b₁, b₂, d₁, d₂, d₃, d₄, Φ₁, Ψ₁, _, _, _, _, _, hf_eq, _, hbr⟩
    let P₁ : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C a₂ * MvPolynomial.X 1 +
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) Φ₁ +
        MvPolynomial.C (-(a₁ * c 0 + a₂ * c 1) + d₂)
    let P₂ : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C b₁ * MvPolynomial.X 0 + MvPolynomial.C b₂ * MvPolynomial.X 1 +
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) Ψ₁ +
        MvPolynomial.C (-(b₁ * c 0 + b₂ * c 1) + d₄)
    have hP₁_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P₁ =
        a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₂ := by
      intro z
      simp only [P₁, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, eval_eval₂_X1]
      ring
    have hP₂_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P₂ =
        b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1) - (b₁ * c 0 + b₂ * c 1) + d₄ := by
      intro z
      simp only [P₂, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, eval_eval₂_X1]
      ring
    by_cases hP12 : ∃ d : ℂ, P₁ - P₂ = MvPolynomial.C d
    · obtain ⟨d, hd⟩ := hP12
      have ha₁_eq_b₁ : a₁ = b₁ := by
        have h0 := congrArg (MvPolynomial.eval ![0, 0]) hd
        have h1 := congrArg (MvPolynomial.eval ![1, 0]) hd
        simp only [map_sub, hP₁_eval, hP₂_eval, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, zero_add, mul_one, MvPolynomial.eval_C] at h0 h1
        linear_combination h1 - h0
      have hb₁_zero : b₁ = 0 := by
        by_contra hb₁_ne
        have h0 := hf_eq ![0, 0]
        have hhalf := hf_eq ![1 / (2 * b₁), 0]
        simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.exp_zero, mul_zero,
          zero_add, add_zero] at h0 hhalf
        have hb1_half : b₁ * (1 / (2 * b₁)) = 1 / 2 := by field_simp [hb₁_ne]
        have ha1_half : a₁ * (1 / (2 * b₁)) = 1 / 2 := by rw [ha₁_eq_b₁, hb1_half]
        have hP₁h : a₁ * (1 / (2 * b₁)) + Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂ =
            (Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂) + 1 / 2 := by
          rw [ha1_half]; ring
        have hP₂h : b₁ * (1 / (2 * b₁)) + Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄ =
            (Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄) + 1 / 2 := by
          rw [hb1_half]; ring
        have hexp1 : Complex.exp ((Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂) + 1 / 2) =
            Complex.exp (Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂) * Complex.exp (1 / 2) :=
          Complex.exp_add _ _
        have hexp2 : Complex.exp ((Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄) + 1 / 2) =
            Complex.exp (Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄) * Complex.exp (1 / 2) :=
          Complex.exp_add _ _
        rw [hP₁h, hP₂h, hexp1, hexp2] at hhalf
        have hhalf' : (1 : ℂ) = ((trinomialA2 w *
            Complex.exp (Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂) +
          trinomialA1 w *
            Complex.exp (Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄)) /
          Complex.sqrt 2) * Complex.exp (1 / 2 : ℂ) := by
          calc (1 : ℂ) = (trinomialA2 w *
                (Complex.exp (Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂) * Complex.exp (1 / 2)) +
              trinomialA1 w *
                (Complex.exp (Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄) * Complex.exp (1 / 2))) /
              Complex.sqrt 2 := hhalf
            _ = ((trinomialA2 w *
                Complex.exp (Φ₁.eval 0 - (a₁ * c 0 + a₂ * c 1) + d₂) +
              trinomialA1 w *
                Complex.exp (Ψ₁.eval 0 - (b₁ * c 0 + b₂ * c 1) + d₄)) /
              Complex.sqrt 2) * Complex.exp (1 / 2 : ℂ) := by ring
        rw [← h0, one_mul] at hhalf'
        have hre := congrArg Complex.re hhalf'.symm
        have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
        rw [← hcast, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re] at hre
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      have ha₁_zero : a₁ = 0 := ha₁_eq_b₁.trans hb₁_zero
      rcases hbr with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;>
        simp [ha₁_zero] at h1
    · push Not at hP12
      exact not_two_exp_eq_single_exp hw1 P₂ P₁
        (fun d hd ↦ hP12 (-d) (by
          have hneg : P₁ - P₂ = -(P₂ - P₁) := by ring
          rw [hneg, hd, map_neg]))
        fun z ↦ by
          have hfz := hf_eq z
          dsimp only [f] at hfz
          rw [hfz, hP₁_eval z, hP₂_eval z]

end Papers.arxiv_2311_00011
