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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_00011.Basic
public import TauCeti.Analysis.Complex.PartialDeriv
public import TauCeti.Analysis.Complex.Sqrt

import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Borel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Basic.Complex.Basic
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Counterexamples for Theorem 3 of `arXiv:2311.00011`

This module defines the system predicate `Papers.arxiv_2311_00011.SolvesTrinomialPDDDiffSystem`
for `\eqref{e1.6}` in `arXiv:2311.00011` (`main.tex` lines 158–166) and constructs three concrete
counterexamples on genuine finite-order transcendental entire non-$c$-periodic solutions $(f, g)$,
proving under standard Lean axioms why each structural refinement in
`Papers.arxiv_2311_00011.characterization_trinomial_pdd_difference_system` is necessary:

1. `Papers.arxiv_2311_00011.counterexample_theorem3_odd_k_sign` (this module):
   for odd $k = 1$ and $w = 2$, the genuine solution carries $(-1)^k A_2 = -A_2$ rather than
   $+A_2$, falsifying the un-repaired formula in Theorem `\ref{t3}`(i).
2. `Papers.arxiv_2311_00011.counterexample_theorem3_kernel_perturbation`
   (`Papers.arxiv-2311.00011.ErrataTheorem3`):
   for $k = 2$, $w = 2$, and $c = (1, 2\pi i)$, adding $P_f(z) = e^{z_1}$ to a branch-(ii)
   solution yields a genuine solution that is not a 2-exponential sum.
3. `Papers.arxiv_2311_00011.counterexample_theorem3_alpha_zero`
   (`Papers.arxiv-2311.00011.ErrataTheorem3`):
   for $k = 1$, $w = 2$, and $c = (0, 2\pi i)$, the solution
   $f(z) = g(z) = z_0 U(z_1) + \frac{z_1}{2\pi i} V(z_1)$ has $\partial_{z_0} f$ independent of
   $z_0$ ($\alpha = 0$), violating $\alpha^k \neq 0$ in Theorem `\ref{t3}`(i)–(ii).
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2311_00011

/-- Predicate stating that $(f, g)$ solves the quadratic trinomial partial differential-difference
system `\eqref{e1.6}` of `arXiv:2311.00011` on $\mathbb{C}^2$ with order $k$, shift $c$, and
coupling parameter $w$. -/
def SolvesTrinomialPDDDiffSystem (k : ℕ) (c : Fin 2 → ℂ) (w : ℂ)
    (f g : (Fin 2 → ℂ) → ℂ) : Prop :=
  (∀ z : Fin 2 → ℂ,
    ((TauCeti.partialDeriv 0)^[k] f z) ^ 2 +
      2 * w * ((TauCeti.partialDeriv 0)^[k] f z) * (g (z + c) - g z) +
      (g (z + c) - g z) ^ 2 = 1) ∧
  (∀ z : Fin 2 → ℂ,
    ((TauCeti.partialDeriv 0)^[k] g z) ^ 2 +
      2 * w * ((TauCeti.partialDeriv 0)^[k] g z) * (f (z + c) - f z) +
      (f (z + c) - f z) ^ 2 = 1)

/-- Definitional unfolding of `SolvesTrinomialPDDDiffSystem`. -/
@[simp]
theorem solvesTrinomialPDDDiffSystem_def (k : ℕ) (c : Fin 2 → ℂ) (w : ℂ)
    (f g : (Fin 2 → ℂ) → ℂ) :
    SolvesTrinomialPDDDiffSystem k c w f g ↔
      (∀ z : Fin 2 → ℂ,
        ((TauCeti.partialDeriv 0)^[k] f z) ^ 2 +
          2 * w * ((TauCeti.partialDeriv 0)^[k] f z) * (g (z + c) - g z) +
          (g (z + c) - g z) ^ 2 = 1) ∧
      (∀ z : Fin 2 → ℂ,
        ((TauCeti.partialDeriv 0)^[k] g z) ^ 2 +
          2 * w * ((TauCeti.partialDeriv 0)^[k] g z) * (f (z + c) - f z) +
          (f (z + c) - f z) ^ 2 = 1) :=
  Iff.rfl

/-- Principal square root evaluation $\sqrt{-1} = i$. -/
theorem complex_sqrt_neg_one_errata : Complex.sqrt (-1) = Complex.I := by
  have hsq : Complex.sqrt (-1) ^ 2 = Complex.I ^ 2 := by
    rw [Complex.sq_sqrt (-1), Complex.I_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have him := Complex.sqrt_im_nonneg (by norm_num : (0 : ℝ) ≤ (-1 : ℂ).im)
    rw [h] at him
    norm_num at him

/-- Closed-form evaluation $A_1(2) = \frac{\sqrt{3} - 3}{6}$. -/
theorem trinomialA1_two_errata : trinomialA1 2 = (Complex.sqrt 3 - 3) / 6 := by
  rw [trinomialA1_def]
  have h1 : (1 : ℂ) + 2 = 3 := by norm_num
  have h2 : (1 : ℂ) - 2 = -1 := by norm_num
  rw [h1, h2, complex_sqrt_neg_one_errata]
  have hs3 : Complex.sqrt 3 ≠ 0 := by
    intro h0; have := Complex.sq_sqrt 3; rw [h0] at this; norm_num at this
  have hsq3 : Complex.sqrt 3 ^ 2 = 3 := Complex.sq_sqrt 3
  field_simp [hs3, Complex.I_ne_zero]
  rw [Complex.I_sq]; ring_nf; rw [hsq3]; ring

/-- Closed-form evaluation $A_2(2) = \frac{\sqrt{3} + 3}{6}$. -/
theorem trinomialA2_two_errata : trinomialA2 2 = (Complex.sqrt 3 + 3) / 6 := by
  rw [trinomialA2_def]
  have h1 : (1 : ℂ) + 2 = 3 := by norm_num
  have h2 : (1 : ℂ) - 2 = -1 := by norm_num
  rw [h1, h2, complex_sqrt_neg_one_errata]
  have hs3 : Complex.sqrt 3 ≠ 0 := by
    intro h0; have := Complex.sq_sqrt 3; rw [h0] at this; norm_num at this
  have hsq3 : Complex.sqrt 3 ^ 2 = 3 := Complex.sq_sqrt 3
  field_simp [hs3, Complex.I_ne_zero]
  rw [Complex.I_sq]; ring_nf; rw [hsq3]; ring

/-- Principal square root identification $\sqrt{3}_{\mathbb{C}} = \sqrt{3}_{\mathbb{R}}$. -/
theorem complex_sqrt_three_eq : Complex.sqrt 3 = ((Real.sqrt 3 : ℝ) : ℂ) := by
  have hsq : Complex.sqrt 3 ^ 2 = ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 := by
    rw [Complex.sq_sqrt 3, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    have hnonneg := Complex.sqrt_re_nonneg 3
    rw [hre] at hnonneg
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

private lemma sq_div_eq_neg_one_absurd {α α₀ : ℂ} (hα_ne : α ≠ 0) (hα₀_sq : α₀ ^ 2 = α ^ 2)
    (hprod1 : (1 : ℂ) = -((α₀ / α) ^ 2)) : False := by
  rw [div_pow, eq_neg_iff_add_eq_zero, add_div' _ _ _ (pow_ne_zero 2 hα_ne),
    div_eq_zero_iff] at hprod1
  have hsum0 := hprod1.resolve_right (pow_ne_zero 2 hα_ne)
  have hα₀_sq_neg : α₀ ^ 2 = -(α ^ 2) := by linear_combination hsum0
  have hα2_zero : α ^ 2 * 2 = 0 := by linear_combination -(hα₀_sq - hα₀_sq_neg)
  have hα2 : α ^ 2 = 0 := (mul_eq_zero.mp hα2_zero).resolve_right two_ne_zero
  exact pow_ne_zero 2 hα_ne hα2

/-- **Counterexample 1 (missing $(-1)^k$ phase factor for odd $k$)**:
for $k = 1$, $w = 2$, $\alpha = -2\sqrt{3}$, and $c = (\frac{\log(7 + 4\sqrt{3})}{\alpha}, 0)$,
the functions $f(z) = g(z) = \frac{A_1 e^{\alpha z_0} - A_2 e^{-\alpha z_0}}{\sqrt{2}\alpha}$
satisfy every hypothesis of Theorem `\ref{t3}` (`IsTranscendentalEntireOn`, `IsFiniteOrderOn`,
non-$c$-periodicity, and system `\eqref{e1.6}`), yet cannot be represented by the un-repaired
formula in Theorem `\ref{t3}`(i) (which has $+A_2$ instead of $(-1)^1 A_2 = -A_2$) or by
Theorem `\ref{t3}`(ii) (since `¬ Even 1`). -/
theorem counterexample_theorem3_odd_k_sign :
    let w : ℂ := 2
    let α : ℂ := -2 * Complex.sqrt 3
    let c : Fin 2 → ℂ := ![((Real.log (7 + 4 * Real.sqrt 3) : ℝ) : ℂ) / α, 0]
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦
      (trinomialA1 w * Complex.exp (α * z 0) +
        (-1 : ℂ) ^ 1 * trinomialA2 w * Complex.exp (-(α * z 0))) /
        (Complex.sqrt 2 * α ^ 1)
    let g : (Fin 2 → ℂ) → ℂ := f
    Complex.IsTranscendentalEntireOn f ∧
    Complex.IsTranscendentalEntireOn g ∧
    Complex.IsFiniteOrderOn f ∧
    Complex.IsFiniteOrderOn g ∧
    (¬ ∀ z : Fin 2 → ℂ, f (z + c) = f z) ∧
    (¬ ∀ z : Fin 2 → ℂ, g (z + c) = g z) ∧
    SolvesTrinomialPDDDiffSystem 1 c w f g ∧
    (¬ ∃ (α₀ β₀ γ₀ η₀ : ℂ) (Φ₁ : Polynomial ℂ),
      α₀ ≠ 0 ∧
      Complex.exp (2 * η₀) = 1 ∧
      α₀ ^ 1 = -(((-1 : ℂ) ^ 1 * trinomialA1 w ^ 2 + trinomialA2 w ^ 2) /
        ((-1 : ℂ) ^ 1 * trinomialA1 w * trinomialA2 w * Complex.exp η₀)) ∧
      ∀ z : Fin 2 → ℂ, f z =
        (trinomialA1 w * Complex.exp (α₀ * z 0 + β₀ * z 1 + Φ₁.eval (z 1) + γ₀) +
          trinomialA2 w * Complex.exp (-(α₀ * z 0 + β₀ * z 1 + Φ₁.eval (z 1) + γ₀))) /
          (Complex.sqrt 2 * α₀ ^ 1)) ∧
    ¬ Even (1 : ℕ) := by
  classical
  intro w α c f g
  have hw2 : w ^ 2 ≠ 1 := by norm_num [w]
  have hA1 : trinomialA1 w ≠ 0 := trinomialA1_ne_zero hw2
  have hA2 : trinomialA2 w ≠ 0 := trinomialA2_ne_zero hw2
  have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
  have h2ne : Complex.sqrt 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq2; norm_num at hsq2
  have hsq3 : Complex.sqrt 3 ^ 2 = 3 := Complex.sq_sqrt 3
  have hs3_ne : Complex.sqrt 3 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq3; norm_num at hsq3
  have hα_ne : α ≠ 0 := mul_ne_zero (by norm_num) hs3_ne
  have hden_ne : Complex.sqrt 2 * α ^ 1 ≠ 0 := mul_ne_zero h2ne (pow_ne_zero 1 hα_ne)
  have hα_rel : α = -(((-1 : ℂ) ^ 1 * trinomialA1 w ^ 2 + trinomialA2 w ^ 2) /
      ((-1 : ℂ) ^ 1 * trinomialA1 w * trinomialA2 w * Complex.exp 0)) := by
    dsimp only [w, α]
    rw [trinomialA1_two_errata, trinomialA2_two_errata, Complex.exp_zero]
    have hden0 : (-9 : ℂ) + Complex.sqrt 3 ^ 2 ≠ 0 := by rw [hsq3]; norm_num
    field_simp [hs3_ne, hden0]
    ring_nf; rw [hsq3]; ring
  have hpos_real : (0 : ℝ) < 7 + 4 * Real.sqrt 3 := by
    have : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    linarith
  have hexp_αc : Complex.exp (α * c 0) = 7 + 4 * Complex.sqrt 3 := by
    have hmul : α * c 0 = ((Real.log (7 + 4 * Real.sqrt 3) : ℝ) : ℂ) := by
      simp only [c, Matrix.cons_val_zero]
      exact mul_div_cancel₀ _ hα_ne
    rw [hmul, ← Complex.ofReal_exp, Real.exp_log hpos_real]
    push_cast
    rw [← complex_sqrt_three_eq]
  have hexp_c_eq : Complex.exp (α * c 0) =
      (trinomialA2 w * Complex.exp 0) /
        ((-1 : ℂ) ^ 1 * trinomialA1 w * α ^ 1 + trinomialA2 w * Complex.exp 0) := by
    rw [hexp_αc]
    dsimp only [w, α]
    rw [trinomialA1_two_errata, trinomialA2_two_errata, Complex.exp_zero]
    have hden' : (3 : ℂ) + Complex.sqrt 3 - ((Complex.sqrt 3 - 3) * (-2 * Complex.sqrt 3)) ≠ 0 := by
      intro h0
      have hsq_eq : 2 * Complex.sqrt 3 ^ 2 - 5 * Complex.sqrt 3 + 3 = 0 := by linear_combination h0
      rw [hsq3] at hsq_eq
      have : Complex.sqrt 3 = 9 / 5 := by linear_combination -(1 / 5 : ℂ) * hsq_eq
      rw [this] at hsq3; norm_num at hsq3
    have hden2 : (-1 : ℂ) ^ 1 * ((Complex.sqrt 3 - 3) / 6) * (-2 * Complex.sqrt 3) ^ 1 +
        (Complex.sqrt 3 + 3) / 6 * 1 ≠ 0 := by
      intro h0; apply hden'; linear_combination 6 * h0
    rw [eq_div_iff hden2]
    calc (7 + 4 * Complex.sqrt 3) *
          ((-1 : ℂ) ^ 1 * ((Complex.sqrt 3 - 3) / 6) * (-2 * Complex.sqrt 3) ^ 1 +
            (Complex.sqrt 3 + 3) / 6 * 1)
        = (Complex.sqrt 3 + 3) / 6 * 1 +
            ((4 * Complex.sqrt 3 - 3) / 3) * (Complex.sqrt 3 ^ 2 - 3) := by ring
      _ = (Complex.sqrt 3 + 3) / 6 * 1 := by rw [hsq3, sub_self, mul_zero, add_zero]
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.C α * MvPolynomial.X 0
  have hP_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P = α * z 0 := fun z ↦ by simp [P]
  have hP_nc : ∀ a : ℂ, P ≠ MvPolynomial.C a := by
    intro a ha
    have hz1 := congrArg (MvPolynomial.eval ![1, 0]) ha
    have hz0 := congrArg (MvPolynomial.eval ![0, 0]) ha
    simp only [hP_eval, Matrix.cons_val_zero, mul_one, mul_zero, MvPolynomial.eval_C] at hz1 hz0
    exact hα_ne (by linear_combination hz1 - hz0)
  have h2P_nc : ∀ a : ℂ, P - (-P) ≠ MvPolynomial.C a := by
    intro a ha
    apply hP_nc (a / 2)
    refine MvPolynomial.funext fun z ↦ ?_
    have hz := congrArg (MvPolynomial.eval z) ha
    simp only [map_sub, map_neg, MvPolynomial.eval_C] at hz
    rw [MvPolynomial.eval_C]; linear_combination (1 / 2 : ℂ) * hz
  have hf_trans : Complex.IsTranscendentalEntireOn f := by
    have hfn : f = fun z : Fin 2 → ℂ ↦
        (trinomialA1 w / (Complex.sqrt 2 * α ^ 1)) * Complex.exp (MvPolynomial.eval z P) +
        ((-1 : ℂ) ^ 1 * trinomialA2 w / (Complex.sqrt 2 * α ^ 1)) *
          Complex.exp (MvPolynomial.eval z (-P)) := by
      ext z; simp only [f, hP_eval, map_neg]; ring
    rw [hfn]
    exact MvPolynomial.isTranscendentalEntireOn_two_cexp
      (div_ne_zero hA1 hden_ne) hP_nc h2P_nc
  have hf_ord : Complex.IsFiniteOrderOn f := by
    have h1 := (Complex.cexp_mvPolynomial_isFiniteOrderOn P).const_mul
      (trinomialA1 w / (Complex.sqrt 2 * α ^ 1))
    have h2 := (Complex.cexp_mvPolynomial_isFiniteOrderOn (-P)).const_mul
      ((-1 : ℂ) ^ 1 * trinomialA2 w / (Complex.sqrt 2 * α ^ 1))
    rcases h1.add h2 with ⟨A, hA⟩
    refine ⟨A, ?_⟩
    convert hA using 1
    ext z; simp only [f, hP_eval, map_neg]; ring
  have hL_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ α * z 0) :=
    (differentiable_apply 0).const_mul α
  have hpdf : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[1] f z =
      (trinomialA1 w * Complex.exp (α * z 0) + trinomialA2 w * Complex.exp (-(α * z 0))) /
        Complex.sqrt 2 := by
    intro z
    let L : (Fin 2 → ℂ) → ℂ :=
      fun u ↦ α * u 0 + 0 * u 1 + (0 : Polynomial ℂ).eval (u 1) + 0
    have hL1 : Differentiable ℂ L := by
      have : L = fun u : Fin 2 → ℂ ↦ α * u 0 := by ext u; simp [L]
      rw [this]; exact hL_diff
    have hf_sum : f =
        (fun u ↦ (trinomialA1 w / (Complex.sqrt 2 * α ^ 1)) * Complex.exp (L u)) +
        (fun u ↦ ((-1 : ℂ) ^ 1 * trinomialA2 w / (Complex.sqrt 2 * α ^ 1)) *
          Complex.exp ((-L) u)) := by
      ext u; simp only [f, L, Pi.add_apply, Pi.neg_apply, Polynomial.eval_zero, pow_one,
        zero_mul, add_zero]; ring
    rw [hf_sum,
      TauCeti.iterate_partialDeriv_add (hL1.cexp.const_mul _) (hL1.neg.cexp.const_mul _) 0 1,
      Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 1,
      TauCeti.iterate_partialDeriv_const_mul _ 0 1]
    dsimp only [L, Pi.neg_apply]
    rw [iterate_partialDeriv_cexp_affine_finTwo α 0 0 0 1 z,
      iterate_partialDeriv_cexp_neg_affine_finTwo α 0 0 0 1 z]
    simp only [Polynomial.eval_zero, zero_mul, add_zero, pow_one]
    field_simp [hden_ne]
  have hshift : ∀ z : Fin 2 → ℂ, f (z + c) - f z =
      (trinomialA2 w * Complex.exp (α * z 0) + trinomialA1 w * Complex.exp (-(α * z 0))) /
        Complex.sqrt 2 := by
    intro z
    dsimp only [f]
    simp only [Pi.add_apply, pow_one]
    have harg : α * (z 0 + c 0) = α * z 0 + α * c 0 := by ring
    have henexp_αc : Complex.exp (-(α * c 0)) = (7 + 4 * Complex.sqrt 3)⁻¹ := by
      rw [Complex.exp_neg, hexp_αc]
    rw [harg, Complex.exp_add, neg_add, Complex.exp_add, hexp_αc, henexp_αc]
    generalize Complex.exp (α * z 0) = E
    generalize Complex.exp (-(α * z 0)) = Einv
    have hs7 : (7 : ℂ) + Complex.sqrt 3 * 4 ≠ 0 := by
      intro h0
      have hsq : (Complex.sqrt 3 * 4) ^ 2 = (-7) ^ 2 := by
        have : Complex.sqrt 3 * 4 = -7 := by linear_combination h0
        rw [this]
      rw [mul_pow, hsq3] at hsq; norm_num at hsq
    dsimp only [w, α]
    rw [trinomialA1_two_errata, trinomialA2_two_errata]
    have hden' : Complex.sqrt 2 * (-2 * Complex.sqrt 3) ≠ 0 := mul_ne_zero h2ne hα_ne
    field_simp [hden', hs7, h2ne, hs3_ne]
    linear_combination
      ((-24 * Complex.sqrt 3 - 42) * E + (-8 * Complex.sqrt 3 + 6) * Einv) * hsq3
  have hf_not_per : ¬ ∀ z : Fin 2 → ℂ, f (z + c) = f z := by
    intro hper
    have h0 := hshift 0
    rw [hper 0, sub_self, eq_comm, div_eq_zero_iff] at h0
    have h0' := h0.resolve_right h2ne
    simp only [Pi.zero_apply, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0'
    dsimp only [w] at h0'
    rw [trinomialA1_two_errata, trinomialA2_two_errata] at h0'
    have : Complex.sqrt 3 = 0 := by linear_combination (3 : ℂ) * h0'
    exact hs3_ne this
  refine ⟨hf_trans, hf_trans, hf_ord, hf_ord, hf_not_per, hf_not_per,
    ⟨fun z ↦ ?_, fun z ↦ ?_⟩, ?_, by decide⟩
  · rw [hpdf z, hshift z]
    simpa [add_neg_cancel] using trinomial_reconstruction hw2 (α * z 0) (-(α * z 0))
  · rw [hpdf z, hshift z]
    simpa [add_neg_cancel] using trinomial_reconstruction hw2 (α * z 0) (-(α * z 0))
  · rintro ⟨α₀, β₀, γ₀, η₀, Φ₁, hα₀_ne, hexp_2η₀, hα₀_rel, hform⟩
    have hα₀_sq : α₀ ^ 2 = α ^ 2 := by
      have hsqη₀ : Complex.exp η₀ ^ 2 = 1 := by
        rw [sq, ← Complex.exp_add, ← two_mul, hexp_2η₀]
      have hrel₀ : α₀ = -(((-1 : ℂ) ^ 1 * trinomialA1 w ^ 2 + trinomialA2 w ^ 2) /
          ((-1 : ℂ) ^ 1 * trinomialA1 w * trinomialA2 w * Complex.exp η₀)) := by
        simpa using hα₀_rel
      rw [hrel₀, hα_rel, Complex.exp_zero, mul_one]
      have hden_ne' : (-1 : ℂ) ^ 1 * trinomialA1 w * trinomialA2 w ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hA1) hA2
      have hden_ne'' : (-1 : ℂ) ^ 1 * trinomialA1 w * trinomialA2 w * Complex.exp η₀ ≠ 0 :=
        mul_ne_zero hden_ne' (Complex.exp_ne_zero η₀)
      field_simp [hden_ne', hden_ne'']
      rw [hsqη₀]; ring
    let Q : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C α₀ * MvPolynomial.X 0 + MvPolynomial.C β₀ * MvPolynomial.X 1 +
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) Φ₁ + MvPolynomial.C γ₀
    have hQ_eval : ∀ z : Fin 2 → ℂ,
        MvPolynomial.eval z Q = α₀ * z 0 + β₀ * z 1 + Φ₁.eval (z 1) + γ₀ := by
      intro z
      clear hform
      simp only [Q, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      congr 1; congr 1
      induction Φ₁ using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial m r => simp
    have hden₀_ne : Complex.sqrt 2 * α₀ ^ 1 ≠ 0 := mul_ne_zero h2ne (pow_ne_zero 1 hα₀_ne)
    let coeff : Fin 4 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.C (trinomialA1 w / (Complex.sqrt 2 * α ^ 1)),
        MvPolynomial.C ((-1 : ℂ) ^ 1 * trinomialA2 w / (Complex.sqrt 2 * α ^ 1)),
        MvPolynomial.C (-(trinomialA1 w / (Complex.sqrt 2 * α₀ ^ 1))),
        MvPolynomial.C (-(trinomialA2 w / (Complex.sqrt 2 * α₀ ^ 1)))]
    let expn : Fin 4 → MvPolynomial (Fin 2) ℂ := ![P, -P, Q, -Q]
    have hsum : ∀ z : Fin 2 → ℂ,
        ∑ i : Fin 4, MvPolynomial.eval z (coeff i) *
          Complex.exp (MvPolynomial.eval z (expn i)) = 0 := by
      intro z
      have hz := hform z
      dsimp only [f] at hz
      rw [← hP_eval z, ← hQ_eval z] at hz
      simp [Fin.sum_univ_four, coeff, expn]
      linear_combination hz
    -- In `hsum`, index `0` (`P`) cannot be isolated since `A₁ / (√2 α) ≠ 0`,
    -- so either `Q - P = C d` or `-Q - P = C d` for some `d : ℂ`.
    have hmatch : (∃ d : ℂ, Q - P = MvPolynomial.C d) ∨ (∃ d : ℂ, -Q - P = MvPolynomial.C d) := by
      by_contra hnone
      push Not at hnone
      have hiso0 : ∀ j ∈ (Finset.univ : Finset (Fin 4)), j ≠ 0 →
          ∀ d : ℂ, expn j - expn 0 ≠ MvPolynomial.C d := by
        intro j _ hj d hd
        fin_cases j
        · exact hj rfl
        · have hd' : -P - P = MvPolynomial.C d := by simpa [expn] using hd
          exact h2P_nc (-d) (by
            have : P - -P = -(-P - P) := by ring
            rw [this, hd', map_neg])
        · exact hnone.1 d hd
        · exact hnone.2 d hd
      have hc0 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
        Finset.univ coeff expn hsum (Finset.mem_univ 0) hiso0
      have h00 := congrArg (MvPolynomial.eval 0) hc0
      have h00' : trinomialA1 w = 0 ∨ Complex.sqrt 2 = 0 ∨ α = 0 := by
        simpa [coeff] using h00
      rcases h00' with h | h | h
      · exact hA1 h
      · exact h2ne h
      · exact hα_ne h
    rcases hmatch with ⟨d, hd⟩ | ⟨d, hd⟩
    · have hQ_eq : Q = P + MvPolynomial.C d := by linear_combination hd
      have hQ_nc : ∀ a : ℂ, Q ≠ MvPolynomial.C a := fun a ha ↦
        hP_nc (a - d) (by
          have hsub : P = Q - MvPolynomial.C d := by linear_combination -hd
          rw [hsub, ha, map_sub])
      have hfilt0 : (Finset.univ : Finset (Fin 4)).filter
          (fun i ↦ ∃ a : ℂ, expn i - expn 0 = MvPolynomial.C a) = {0, 2} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨a, ha⟩
          fin_cases j
          · exact Or.inl rfl
          · have ha' : -P - P = MvPolynomial.C a := by simpa [expn] using ha
            exact absurd ha' (fun h ↦ h2P_nc (-a) (by
              have : P - -P = -(-P - P) := by ring
              rw [this, h, map_neg]))
          · exact Or.inr rfl
          · exfalso; apply hP_nc ((-a - d) / 2)
            have ha' : -Q - P = MvPolynomial.C a := ha
            refine MvPolynomial.funext fun z ↦ ?_
            have hz := congrArg (MvPolynomial.eval z) ha'
            simp only [hQ_eq, map_sub, map_neg, map_add, MvPolynomial.eval_C] at hz
            rw [MvPolynomial.eval_C]; linear_combination -(1 / 2 : ℂ) * hz
        · rintro (rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨d, hd⟩
      have hfilt1 : (Finset.univ : Finset (Fin 4)).filter
          (fun i ↦ ∃ a : ℂ, expn i - expn 1 = MvPolynomial.C a) = {1, 3} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨a, ha⟩
          fin_cases j
          · exact absurd ha (h2P_nc a)
          · exact Or.inl rfl
          · exfalso; apply hP_nc ((a - d) / 2)
            have ha' : Q - -P = MvPolynomial.C a := ha
            refine MvPolynomial.funext fun z ↦ ?_
            have hz := congrArg (MvPolynomial.eval z) ha'
            simp only [hQ_eq, map_sub, map_neg, map_add, MvPolynomial.eval_C] at hz
            rw [MvPolynomial.eval_C]; linear_combination (1 / 2 : ℂ) * hz
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨-d, by
              have : expn 3 - expn 1 = -(Q - P) := by
                simp [expn]; ring
              rw [this, hd, map_neg]⟩
      have hgrp0 := MvPolynomial.sum_mul_cexp_const_diff_eq_zero
        Finset.univ coeff expn hsum (Finset.mem_univ 0) 0
      have hgrp1 := MvPolynomial.sum_mul_cexp_const_diff_eq_zero
        Finset.univ coeff expn hsum (Finset.mem_univ 1) 0
      rw [hfilt0, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)] at hgrp0
      rw [hfilt1, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)] at hgrp1
      have hgrp0' : trinomialA1 w / (Complex.sqrt 2 * α) +
          -(trinomialA1 w / (Complex.sqrt 2 * α₀) * Complex.exp d) = 0 := by
        simpa [coeff, expn, hQ_eq] using hgrp0
      have hgrp1' : -trinomialA2 w / (Complex.sqrt 2 * α) +
          -(trinomialA2 w / (Complex.sqrt 2 * α₀) * Complex.exp (-d)) = 0 := by
        simpa [coeff, expn, hQ_eq] using hgrp1
      have he_pos : Complex.exp d = α₀ / α := by
        have hmul : (trinomialA1 w / Complex.sqrt 2) * (1 / α - Complex.exp d / α₀) = 0 := by
          linear_combination hgrp0'
        have hsub := (mul_eq_zero.mp hmul).resolve_left (div_ne_zero hA1 h2ne)
        rw [eq_div_iff hα_ne]
        have hmul' := congrArg (· * α * α₀) hsub
        field_simp [hα_ne, hα₀_ne] at hmul'
        linear_combination -hmul'
      have he_neg : Complex.exp (-d) = -(α₀ / α) := by
        have hmul : (trinomialA2 w / Complex.sqrt 2) * (-1 / α - Complex.exp (-d) / α₀) = 0 := by
          linear_combination hgrp1'
        have hsub := (mul_eq_zero.mp hmul).resolve_left (div_ne_zero hA2 h2ne)
        rw [← neg_div, eq_div_iff hα_ne]
        have hmul' := congrArg (· * α * α₀) hsub
        field_simp [hα_ne, hα₀_ne] at hmul'
        linear_combination -hmul'
      have hprod1 : (1 : ℂ) = -((α₀ / α) ^ 2) := by
        calc (1 : ℂ) = Complex.exp d * Complex.exp (-d) := by
              rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          _ = (α₀ / α) * (-(α₀ / α)) := by rw [he_pos, he_neg]
          _ = -((α₀ / α) ^ 2) := by ring
      exact sq_div_eq_neg_one_absurd hα_ne hα₀_sq hprod1
    · have hQ_eq : Q = -P - MvPolynomial.C d := by linear_combination -hd
      have hfilt0 : (Finset.univ : Finset (Fin 4)).filter
          (fun i ↦ ∃ a : ℂ, expn i - expn 0 = MvPolynomial.C a) = {0, 3} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨a, ha⟩
          fin_cases j
          · exact Or.inl rfl
          · have ha' : -P - P = MvPolynomial.C a := by simpa [expn] using ha
            exact absurd ha' (fun h ↦ h2P_nc (-a) (by
              have : P - -P = -(-P - P) := by ring
              rw [this, h, map_neg]))
          · exfalso; apply hP_nc ((-a - d) / 2)
            have ha' : Q - P = MvPolynomial.C a := ha
            refine MvPolynomial.funext fun z ↦ ?_
            have hz := congrArg (MvPolynomial.eval z) ha'
            simp only [hQ_eq, map_sub, map_neg, MvPolynomial.eval_C] at hz
            rw [MvPolynomial.eval_C]; linear_combination -(1 / 2 : ℂ) * hz
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨d, hd⟩
      have hfilt1 : (Finset.univ : Finset (Fin 4)).filter
          (fun i ↦ ∃ a : ℂ, expn i - expn 1 = MvPolynomial.C a) = {1, 2} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨a, ha⟩
          fin_cases j
          · exact absurd ha (h2P_nc a)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; apply hP_nc ((a - d) / 2)
            have ha' : -Q - -P = MvPolynomial.C a := ha
            refine MvPolynomial.funext fun z ↦ ?_
            have hz := congrArg (MvPolynomial.eval z) ha'
            simp only [hQ_eq, map_sub, map_neg, MvPolynomial.eval_C] at hz
            rw [MvPolynomial.eval_C]; linear_combination (1 / 2 : ℂ) * hz
        · rintro (rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨-d, by
              have : expn 2 - expn 1 = -(-Q - P) := by
                simp [expn]; ring
              rw [this, hd, map_neg]⟩
      have hgrp0 := MvPolynomial.sum_mul_cexp_const_diff_eq_zero
        Finset.univ coeff expn hsum (Finset.mem_univ 0) 0
      have hgrp1 := MvPolynomial.sum_mul_cexp_const_diff_eq_zero
        Finset.univ coeff expn hsum (Finset.mem_univ 1) 0
      rw [hfilt0, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3)] at hgrp0
      rw [hfilt1, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] at hgrp1
      have hgrp0' : trinomialA1 w / (Complex.sqrt 2 * α) +
          -(trinomialA2 w / (Complex.sqrt 2 * α₀) * Complex.exp d) = 0 := by
        simpa [coeff, expn, hQ_eq] using hgrp0
      have hgrp1' : -trinomialA2 w / (Complex.sqrt 2 * α) +
          -(trinomialA1 w / (Complex.sqrt 2 * α₀) * Complex.exp (-d)) = 0 := by
        have hraw : -trinomialA2 w / (Complex.sqrt 2 * α) +
            -(trinomialA1 w / (Complex.sqrt 2 * α₀) *
              Complex.exp (-MvPolynomial.constantCoeff P - d + MvPolynomial.constantCoeff P)) =
            0 := by
          simpa [coeff, expn, hQ_eq] using hgrp1
        have hd2 : -MvPolynomial.constantCoeff P - d + MvPolynomial.constantCoeff P = -d := by ring
        rwa [hd2] at hraw
      have he_pos : Complex.exp d = (trinomialA1 w * α₀) / (trinomialA2 w * α) := by
        rw [eq_div_iff (mul_ne_zero hA2 hα_ne)]
        have hmul := congrArg (· * Complex.sqrt 2 * α * α₀) hgrp0'
        field_simp [h2ne, hα_ne, hα₀_ne] at hmul
        linear_combination -hmul
      have he_neg : Complex.exp (-d) = -(trinomialA2 w * α₀) / (trinomialA1 w * α) := by
        rw [eq_div_iff (mul_ne_zero hA1 hα_ne)]
        have hmul := congrArg (· * Complex.sqrt 2 * α * α₀) hgrp1'
        field_simp [h2ne, hα_ne, hα₀_ne] at hmul
        linear_combination -hmul
      have hprod1 : (1 : ℂ) = -((α₀ / α) ^ 2) := by
        calc (1 : ℂ) = Complex.exp d * Complex.exp (-d) := by
              rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          _ = ((trinomialA1 w * α₀) / (trinomialA2 w * α)) *
                (-(trinomialA2 w * α₀) / (trinomialA1 w * α)) := by rw [he_pos, he_neg]
          _ = -((α₀ / α) ^ 2) := by field_simp [hA1, hA2, hα_ne]
      exact sq_div_eq_neg_one_absurd hα_ne hα₀_sq hprod1

end Papers.arxiv_2311_00011
