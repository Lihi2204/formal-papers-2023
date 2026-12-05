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
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_00011.Basic
public import Papers.arxiv_2311_00011.Theorem3Case1
public import Papers.arxiv_2311_00011.Theorem3Case2
public import TauCeti.Analysis.Complex.PartialDeriv
public import TauCeti.Analysis.Complex.Sqrt

import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Borel
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Complex.Basic
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Characterization of Finite-Order Entire Solutions of System (1.6) (Theorem 3 & Example 3.5)

This module formalizes Theorem `\ref{t3}` and Example 3.5 of `arXiv:2311.00011` (`main.tex`
lines 158–169 and 302–347) for systems of quadratic trinomial partial differential-difference
equations on $\mathbb{C}^2$ under standard Lean axioms:
$$\begin{cases}
  (\partial_{z_0}^k f(z))^2 + 2w (\partial_{z_0}^k f(z))(g(z+c) - g(z))
    + (g(z+c) - g(z))^2 = 1, \\
  (\partial_{z_0}^k g(z))^2 + 2w (\partial_{z_0}^k g(z))(f(z+c) - f(z))
    + (f(z+c) - f(z))^2 = 1.
\end{cases}$$

## Main declarations

* `Papers.arxiv_2311_00011.characterization_trinomial_pdd_difference_system`:
  complete repaired classification of finite-order transcendental entire non-$c$-periodic
  solutions $(f, g)$ on $\mathbb{C}^2$, incorporating the $(-1)^k$ phase sign in branch (i),
  the parity condition `Even k` in branch (ii), the additive kernel terms $P_f, P_g$ annihilated
  by both $\partial_{z_0}^k$ and $\Delta_c$, and the degenerate $\alpha = 0$ branch (iii).
* `Papers.arxiv_2311_00011.characterization_trinomial_pdd_difference_system_zero_kernel`:
  sharp specialization when $(f, g)$ satisfies the non-degenerate eigen-condition
  $\partial_{z_0}^{2k} f = \mu f$, $\partial_{z_0}^{2k} g = \mu g$ ($\mu \neq 0$), forcing
  $\alpha \neq 0$ and $P_f = P_g = 0$.
* `Papers.arxiv_2311_00011.example_trinomial_pdd_difference_case2` and
  `Papers.arxiv_2311_00011.example_trinomial_pdd_difference_case2_concrete`:
  explicit verification of Example 3.5 ($k = 2$, $w = 2$, $\alpha^2 = -2$).
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2311_00011

/-! ### Section 2: Repaired Theorem 3 and Zero-Kernel Specialization -/

private lemma eval_add_eq_eval₂_X1 (Q : Polynomial ℂ) (c1 : ℂ) (z : Fin 2 → ℂ) :
    Polynomial.eval (z 1 + c1) Q =
      MvPolynomial.eval z
        (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1 + MvPolynomial.C c1) Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval_add, Polynomial.eval₂_add, map_add, hp, hq]
  | monomial m r => simp

private lemma pderiv0_eval₂_X1_add_C (Q : Polynomial ℂ) (c1 : ℂ) :
    MvPolynomial.pderiv (0 : Fin 2)
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1 + MvPolynomial.C c1) Q) = 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, add_zero]
  | monomial m r => simp [MvPolynomial.pderiv_X]

private lemma pderiv0_sub_eq_C_absurd {P Q : MvPolynomial (Fin 2) ℂ} {a : ℂ}
    (hP : MvPolynomial.pderiv (0 : Fin 2) P = 0) (hQ : MvPolynomial.pderiv (0 : Fin 2) Q ≠ 0)
    (h : P - Q = MvPolynomial.C a) : False := by
  have hpd := congrArg (MvPolynomial.pderiv (0 : Fin 2)) h
  simp only [map_sub, hP, MvPolynomial.pderiv_C] at hpd
  exact hQ (by linear_combination -hpd)

private lemma pderiv0_translate_eq_zero (P : MvPolynomial (Fin 2) ℂ) (c : Fin 2 → ℂ)
    (hP : MvPolynomial.pderiv (0 : Fin 2) P = 0) :
    MvPolynomial.pderiv (0 : Fin 2) (translateMvPolynomial P c) = 0 := by
  obtain ⟨Q, hQ⟩ := exists_univariate_of_pderiv0_eq_zero P hP
  have h_eq : translateMvPolynomial P c =
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1 + MvPolynomial.C (c 1)) Q := by
    apply MvPolynomial.funext; intro z
    simp only [eval_translateMvPolynomial, hQ, Pi.add_apply, eval_add_eq_eval₂_X1]
  rw [h_eq]; exact pderiv0_eval₂_X1_add_C Q (c 1)

/-- **Theorem 3 of `arXiv:2311.00011` (repaired)**:
complete classification of finite-order transcendental entire non-$c$-periodic solutions
$(f, g)$ of the quadratic trinomial partial differential-difference system `\eqref{e1.6}` on
$\mathbb{C}^2$. -/
theorem characterization_trinomial_pdd_difference_system {k : ℕ} (hk : 1 ≤ k) (c : Fin 2 → ℂ)
    {w : ℂ} (hw : w ^ 2 ≠ 0 ∧ w ^ 2 ≠ 1) {f g : (Fin 2 → ℂ) → ℂ}
    (hf_trans : Complex.IsTranscendentalEntireOn f)
    (hg_trans : Complex.IsTranscendentalEntireOn g)
    (hf_ord : Complex.IsFiniteOrderOn f)
    (hg_ord : Complex.IsFiniteOrderOn g)
    (hf_not_per : ¬ ∀ z : Fin 2 → ℂ, f (z + c) = f z)
    (hg_not_per : ¬ ∀ z : Fin 2 → ℂ, g (z + c) = g z)
    (heq₁ : ∀ z : Fin 2 → ℂ,
      ((TauCeti.partialDeriv 0)^[k] f z) ^ 2 +
        2 * w * ((TauCeti.partialDeriv 0)^[k] f z) * (g (z + c) - g z) +
        (g (z + c) - g z) ^ 2 = 1)
    (heq₂ : ∀ z : Fin 2 → ℂ,
      ((TauCeti.partialDeriv 0)^[k] g z) ^ 2 +
        2 * w * ((TauCeti.partialDeriv 0)^[k] g z) * (f (z + c) - f z) +
        (f (z + c) - f z) ^ 2 = 1) :
    (∃ (α β γ η : ℂ) (Φ₁ : Polynomial ℂ) (P_f P_g : (Fin 2 → ℂ) → ℂ),
      α ≠ 0 ∧
      (∀ z₂, Φ₁.eval (z₂ + c 1) = Φ₁.eval z₂) ∧
      (c 1 ≠ 0 → Φ₁.natDegree ≤ 1) ∧
      Differentiable ℂ P_f ∧
      Differentiable ℂ P_g ∧
      (∀ z, (TauCeti.partialDeriv 0)^[k] P_f z = 0) ∧
      (∀ z, (TauCeti.partialDeriv 0)^[k] P_g z = 0) ∧
      (∀ z, P_f (z + c) = P_f z) ∧
      (∀ z, P_g (z + c) = P_g z) ∧
      Complex.exp (α * c 0 + β * c 1) =
        (trinomialA2 w * Complex.exp η) /
          ((-1 : ℂ) ^ k * trinomialA1 w * α ^ k + trinomialA2 w * Complex.exp η) ∧
      Complex.exp (2 * η) = 1 ∧
      α ^ k = -(((-1 : ℂ) ^ k * trinomialA1 w ^ 2 + trinomialA2 w ^ 2) /
        ((-1 : ℂ) ^ k * trinomialA1 w * trinomialA2 w * Complex.exp η)) ∧
      (∀ z, f z = (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) +
        (-1 : ℂ) ^ k * trinomialA2 w *
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ))) /
        (Complex.sqrt 2 * α ^ k) + P_f z) ∧
      (∀ z, g z = (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ + η) +
        (-1 : ℂ) ^ k * trinomialA2 w *
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ + η))) /
        (Complex.sqrt 2 * α ^ k) + P_g z)) ∨
    (Even k ∧
      ∃ (α β γ η : ℂ) (Φ₁ : Polynomial ℂ) (P_f P_g : (Fin 2 → ℂ) → ℂ),
        α ≠ 0 ∧
        (∀ z₂, Φ₁.eval (z₂ + c 1) = Φ₁.eval z₂) ∧
        (c 1 ≠ 0 → Φ₁.natDegree ≤ 1) ∧
        Differentiable ℂ P_f ∧
        Differentiable ℂ P_g ∧
        (∀ z, (TauCeti.partialDeriv 0)^[k] P_f z = 0) ∧
        (∀ z, (TauCeti.partialDeriv 0)^[k] P_g z = 0) ∧
        (∀ z, P_f (z + c) = P_f z) ∧
        (∀ z, P_g (z + c) = P_g z) ∧
        Complex.exp (α * c 0 + β * c 1) = 1 + Complex.exp (-η) * α ^ k ∧
        Complex.exp (2 * η) = 1 ∧
        α ^ k = -2 * Complex.exp η ∧
        (∀ z, f z = (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) +
          trinomialA2 w * Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ))) /
          (Complex.sqrt 2 * α ^ k) + P_f z) ∧
        (∀ z, g z = (trinomialA1 w * Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) + η) +
          trinomialA2 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ - η)) /
          (Complex.sqrt 2 * α ^ k) + P_g z)) ∨
    (∃ (β₁ β₂ γ₁ γ₂ : ℂ) (Φ₁ Φ₂ : Polynomial ℂ),
      (∀ z₂, Φ₁.eval (z₂ + c 1) = Φ₁.eval z₂) ∧
      (∀ z₂, Φ₂.eval (z₂ + c 1) = Φ₂.eval z₂) ∧
      Complex.exp (β₁ * c 1) = 1 ∧
      Complex.exp (β₂ * c 1) = 1 ∧
      (∃ z, f (z + c) - f z ≠ 0) ∧
      (∃ z, g (z + c) - g z ≠ 0) ∧
      (∀ z, (TauCeti.partialDeriv 0)^[k] f z =
        (trinomialA1 w * Complex.exp (β₁ * z 1 + Φ₁.eval (z 1) + γ₁) +
          trinomialA2 w * Complex.exp (-(β₁ * z 1 + Φ₁.eval (z 1) + γ₁))) / Complex.sqrt 2) ∧
      (∀ z, g (z + c) - g z =
        (trinomialA2 w * Complex.exp (β₁ * z 1 + Φ₁.eval (z 1) + γ₁) +
          trinomialA1 w * Complex.exp (-(β₁ * z 1 + Φ₁.eval (z 1) + γ₁))) / Complex.sqrt 2) ∧
      (∀ z, (TauCeti.partialDeriv 0)^[k] g z =
        (trinomialA1 w * Complex.exp (β₂ * z 1 + Φ₂.eval (z 1) + γ₂) +
          trinomialA2 w * Complex.exp (-(β₂ * z 1 + Φ₂.eval (z 1) + γ₂))) / Complex.sqrt 2) ∧
      (∀ z, f (z + c) - f z =
        (trinomialA2 w * Complex.exp (β₂ * z 1 + Φ₂.eval (z 1) + γ₂) +
          trinomialA1 w * Complex.exp (-(β₂ * z 1 + Φ₂.eval (z 1) + γ₂))) / Complex.sqrt 2)) := by
  have hw1 : w ^ 2 ≠ 1 := hw.2
  have hf_diff := hf_trans.differentiable
  have hg_diff := hg_trans.differentiable
  have hpdf_diff : Differentiable ℂ ((TauCeti.partialDeriv 0)^[k] f) :=
    TauCeti.differentiable_iterate_partialDeriv hf_diff 0 k
  have hpdg_diff : Differentiable ℂ ((TauCeti.partialDeriv 0)^[k] g) :=
    TauCeti.differentiable_iterate_partialDeriv hg_diff 0 k
  have hdg_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ g (z + c) - g z) :=
    (hg_diff.comp (differentiable_id.add_const c)).sub hg_diff
  have hdf_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ f (z + c) - f z) :=
    (hf_diff.comp (differentiable_id.add_const c)).sub hf_diff
  have hpdf_ord : Complex.IsFiniteOrderOn ((TauCeti.partialDeriv 0)^[k] f) :=
    hf_ord.iterate_partialDeriv hf_diff 0 k
  have hpdg_ord : Complex.IsFiniteOrderOn ((TauCeti.partialDeriv 0)^[k] g) :=
    hg_ord.iterate_partialDeriv hg_diff 0 k
  have hdg_ord : Complex.IsFiniteOrderOn (fun z : Fin 2 → ℂ ↦ g (z + c) - g z) :=
    (hg_ord.comp_add c).sub hg_ord
  have hdf_ord : Complex.IsFiniteOrderOn (fun z : Fin 2 → ℂ ↦ f (z + c) - f z) :=
    (hf_ord.comp_add c).sub hf_ord
  have heq₁' : ∀ z : Fin 2 → ℂ,
      ((TauCeti.partialDeriv 0)^[k] f z) ^ 2 +
        2 * w * ((TauCeti.partialDeriv 0)^[k] f z) * (g (z + c) - g z) +
        (g (z + c) - g z) ^ 2 = Complex.exp (MvPolynomial.eval z 0) := by
    intro z; simp [heq₁ z]
  have heq₂' : ∀ z : Fin 2 → ℂ,
      ((TauCeti.partialDeriv 0)^[k] g z) ^ 2 +
        2 * w * ((TauCeti.partialDeriv 0)^[k] g z) * (f (z + c) - f z) +
        (f (z + c) - f z) ^ 2 = Complex.exp (MvPolynomial.eval z 0) := by
    intro z; simp [heq₂ z]
  obtain ⟨p₁, hp₁⟩ :=
    trinomial_factorization_mvPolynomial hw1 hpdf_diff hdg_diff hpdf_ord hdg_ord 0 heq₁'
  obtain ⟨p₂, hp₂⟩ :=
    trinomial_factorization_mvPolynomial hw1 hpdg_diff hdf_diff hpdg_ord hdf_ord 0 heq₂'
  have h1 : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[k] f z =
      (trinomialA1 w * Complex.exp (MvPolynomial.eval z p₁) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z p₁)) / Complex.sqrt 2 := fun z ↦ by
    have := (hp₁ z).1; simpa using this
  have h2 : ∀ z : Fin 2 → ℂ, g (z + c) - g z =
      (trinomialA2 w * Complex.exp (MvPolynomial.eval z p₁) +
        trinomialA1 w * Complex.exp (-MvPolynomial.eval z p₁)) / Complex.sqrt 2 := fun z ↦ by
    have := (hp₁ z).2; simpa using this
  have h3 : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[k] g z =
      (trinomialA1 w * Complex.exp (MvPolynomial.eval z p₂) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z p₂)) / Complex.sqrt 2 := fun z ↦ by
    have := (hp₂ z).1; simpa using this
  have h4 : ∀ z : Fin 2 → ℂ, f (z + c) - f z =
      (trinomialA2 w * Complex.exp (MvPolynomial.eval z p₂) +
        trinomialA1 w * Complex.exp (-MvPolynomial.eval z p₂)) / Complex.sqrt 2 := fun z ↦ by
    have := (hp₂ z).2; simpa using this
  have hA1 := trinomialA1_ne_zero hw1
  have hA2 := trinomialA2_ne_zero hw1
  have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
  have h2ne : Complex.sqrt 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq2; norm_num at hsq2
  let H₁ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep p₂)^[k] 1
  let H₂ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep (-p₂))^[k] 1
  let H₃ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep p₁)^[k] 1
  let H₄ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep (-p₁))^[k] 1
  have hE1 : ∀ z : Fin 2 → ℂ,
      trinomialA1 w * Complex.exp (MvPolynomial.eval (z + c) p₁) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval (z + c) p₁) -
        trinomialA1 w * Complex.exp (MvPolynomial.eval z p₁) -
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z p₁) -
        trinomialA2 w * MvPolynomial.eval z H₁ * Complex.exp (MvPolynomial.eval z p₂) -
        trinomialA1 w * MvPolynomial.eval z H₂ * Complex.exp (-MvPolynomial.eval z p₂) = 0 := by
    intro z
    have hlhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ f (u + c) - f u) z =
        (TauCeti.partialDeriv 0)^[k] f (z + c) - (TauCeti.partialDeriv 0)^[k] f z := by
      have hf_shift_diff : Differentiable ℂ (fun u : Fin 2 → ℂ ↦ f (u + c)) :=
        hf_diff.comp (differentiable_id.add_const c)
      rw [iterate_partialDeriv0_sub hf_shift_diff hf_diff k z,
        iterate_partialDeriv0_comp_add hf_diff c k z]
    have hrhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ f (u + c) - f u) z =
        (trinomialA2 w * MvPolynomial.eval z H₁ * Complex.exp (MvPolynomial.eval z p₂) +
          trinomialA1 w * MvPolynomial.eval z H₂ * Complex.exp (-MvPolynomial.eval z p₂)) /
          Complex.sqrt 2 := by
      have hfn : (fun u ↦ f (u + c) - f u) =
          (fun u ↦ (trinomialA2 w / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval u p₂)) +
          (fun u ↦ (trinomialA1 w / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval u (-p₂))) := by
        ext u; simp only [h4, Pi.add_apply, map_neg]; ring
      rw [hfn,
        TauCeti.iterate_partialDeriv_add
          ((MvPolynomial.differentiable_eval p₂).cexp.const_mul _)
          ((MvPolynomial.differentiable_eval (-p₂)).cexp.const_mul _) 0 k,
        Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 k,
        TauCeti.iterate_partialDeriv_const_mul _ 0 k]
      dsimp only
      rw [iterate_partialDeriv_cexp_eval_finTwo p₂ k z,
        iterate_partialDeriv_cexp_eval_finTwo (-p₂) k z]
      simp only [H₁, H₂, map_neg]; ring
    rw [h1 (z + c), h1 z] at hlhs
    have hmul := congrArg (· * Complex.sqrt 2) (hlhs.symm.trans hrhs)
    field_simp [h2ne] at hmul; linear_combination hmul
  have hE2 : ∀ z : Fin 2 → ℂ,
      trinomialA1 w * Complex.exp (MvPolynomial.eval (z + c) p₂) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval (z + c) p₂) -
        trinomialA1 w * Complex.exp (MvPolynomial.eval z p₂) -
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z p₂) -
        trinomialA2 w * MvPolynomial.eval z H₃ * Complex.exp (MvPolynomial.eval z p₁) -
        trinomialA1 w * MvPolynomial.eval z H₄ * Complex.exp (-MvPolynomial.eval z p₁) = 0 := by
    intro z
    have hlhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ g (u + c) - g u) z =
        (TauCeti.partialDeriv 0)^[k] g (z + c) - (TauCeti.partialDeriv 0)^[k] g z := by
      have hg_shift_diff : Differentiable ℂ (fun u : Fin 2 → ℂ ↦ g (u + c)) :=
        hg_diff.comp (differentiable_id.add_const c)
      rw [iterate_partialDeriv0_sub hg_shift_diff hg_diff k z,
        iterate_partialDeriv0_comp_add hg_diff c k z]
    have hrhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ g (u + c) - g u) z =
        (trinomialA2 w * MvPolynomial.eval z H₃ * Complex.exp (MvPolynomial.eval z p₁) +
          trinomialA1 w * MvPolynomial.eval z H₄ * Complex.exp (-MvPolynomial.eval z p₁)) /
          Complex.sqrt 2 := by
      have hfn : (fun u ↦ g (u + c) - g u) =
          (fun u ↦ (trinomialA2 w / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval u p₁)) +
          (fun u ↦ (trinomialA1 w / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval u (-p₁))) := by
        ext u; simp only [h2, Pi.add_apply, map_neg]; ring
      rw [hfn,
        TauCeti.iterate_partialDeriv_add
          ((MvPolynomial.differentiable_eval p₁).cexp.const_mul _)
          ((MvPolynomial.differentiable_eval (-p₁)).cexp.const_mul _) 0 k,
        Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 k,
        TauCeti.iterate_partialDeriv_const_mul _ 0 k]
      dsimp only
      rw [iterate_partialDeriv_cexp_eval_finTwo p₁ k z,
        iterate_partialDeriv_cexp_eval_finTwo (-p₁) k z]
      simp only [H₃, H₄, map_neg]; ring
    rw [h3 (z + c), h3 z] at hlhs
    have hmul := congrArg (· * Complex.sqrt 2) (hlhs.symm.trans hrhs)
    field_simp [h2ne] at hmul; linear_combination hmul
  by_cases hp₁0 : MvPolynomial.pderiv 0 p₁ = 0 <;> by_cases hp₂0 : MvPolynomial.pderiv 0 p₂ = 0
  · -- Both `pderiv 0 p₁ = 0` and `pderiv 0 p₂ = 0`: degenerate `α = 0` branch (iii)
    have hH₁0 : H₁ = 0 := iterate_mvExpPolyDerivStep_eq_zero_of_pderiv0_eq_zero p₂ hp₂0 hk
    have hH₂0 : H₂ = 0 := iterate_mvExpPolyDerivStep_eq_zero_of_pderiv0_eq_zero (-p₂)
      (by simp [hp₂0]) hk
    have hH₃0 : H₃ = 0 := iterate_mvExpPolyDerivStep_eq_zero_of_pderiv0_eq_zero p₁ hp₁0 hk
    have hH₄0 : H₄ = 0 := iterate_mvExpPolyDerivStep_eq_zero_of_pderiv0_eq_zero (-p₁)
      (by simp [hp₁0]) hk
    obtain ⟨β₁, γ₁, Φ₁, hΦ₁_per, hβ₁, hp₁_form⟩ :=
      solve_four_term_shift_cexp hw1 c p₁ hp₁0 fun z ↦ by
        have hz := hE1 z; rw [hH₁0, hH₂0] at hz; simpa using hz
    obtain ⟨β₂, γ₂, Φ₂, hΦ₂_per, hβ₂, hp₂_form⟩ :=
      solve_four_term_shift_cexp hw1 c p₂ hp₂0 fun z ↦ by
        have hz := hE2 z; rw [hH₃0, hH₄0] at hz; simpa using hz
    have hfd_ne : ∃ z, f (z + c) - f z ≠ 0 := by
      by_contra h0; push Not at h0; exact hf_not_per fun z ↦ sub_eq_zero.mp (h0 z)
    have hgd_ne : ∃ z, g (z + c) - g z ≠ 0 := by
      by_contra h0; push Not at h0; exact hg_not_per fun z ↦ sub_eq_zero.mp (h0 z)
    right; right
    refine ⟨β₁, β₂, γ₁, γ₂, Φ₁, Φ₂, hΦ₁_per, hΦ₂_per, hβ₁, hβ₂, hfd_ne, hgd_ne,
      fun z ↦ by rw [h1 z, hp₁_form z], fun z ↦ by rw [h2 z, hp₁_form z],
      fun z ↦ by rw [h3 z, hp₂_form z], fun z ↦ by rw [h4 z, hp₂_form z]⟩
  · -- `pderiv 0 p₁ = 0` and `pderiv 0 p₂ ≠ 0`: impossible (`p₂` is isolated in `hE1`)
    exfalso
    have hH₁_ne : H₁ ≠ 0 := fun h0 ↦
      hp₂0 (pderiv0_eq_zero_of_iterate_mvExpPolyDerivStep_eq_zero p₂ hk h0)
    have hp₂_nc : ∀ a : ℂ, p₂ ≠ MvPolynomial.C a := by
      rintro a rfl; exact hp₂0 MvPolynomial.pderiv_C
    let p₁c : MvPolynomial (Fin 2) ℂ := translateMvPolynomial p₁ c
    let coeff1 : Fin 6 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.C (trinomialA1 w), MvPolynomial.C (trinomialA2 w),
        MvPolynomial.C (-trinomialA1 w), MvPolynomial.C (-trinomialA2 w),
        MvPolynomial.C (-trinomialA2 w) * H₁, MvPolynomial.C (-trinomialA1 w) * H₂]
    let expn1 : Fin 6 → MvPolynomial (Fin 2) ℂ := ![p₁c, -p₁c, p₁, -p₁, p₂, -p₂]
    have hsum1 : ∀ z : Fin 2 → ℂ,
        ∑ i : Fin 6, MvPolynomial.eval z (coeff1 i) *
          Complex.exp (MvPolynomial.eval z (expn1 i)) = 0 := by
      intro z
      rw [Fin.sum_univ_six]
      change MvPolynomial.eval z (MvPolynomial.C (trinomialA1 w)) *
          Complex.exp (MvPolynomial.eval z p₁c) +
        MvPolynomial.eval z (MvPolynomial.C (trinomialA2 w)) *
          Complex.exp (MvPolynomial.eval z (-p₁c)) +
        MvPolynomial.eval z (MvPolynomial.C (-trinomialA1 w)) *
          Complex.exp (MvPolynomial.eval z p₁) +
        MvPolynomial.eval z (MvPolynomial.C (-trinomialA2 w)) *
          Complex.exp (MvPolynomial.eval z (-p₁)) +
        MvPolynomial.eval z (MvPolynomial.C (-trinomialA2 w) * H₁) *
          Complex.exp (MvPolynomial.eval z p₂) +
        MvPolynomial.eval z (MvPolynomial.C (-trinomialA1 w) * H₂) *
          Complex.exp (MvPolynomial.eval z (-p₂)) = 0
      simp only [p₁c, MvPolynomial.eval_C, map_mul, map_neg, eval_translateMvPolynomial]
      linear_combination hE1 z
    have hp₁c0 : MvPolynomial.pderiv (0 : Fin 2) p₁c = 0 := pderiv0_translate_eq_zero p₁ c hp₁0
    have hneg_p₁c0 : MvPolynomial.pderiv (0 : Fin 2) (-p₁c) = 0 := by
      rw [map_neg, hp₁c0, neg_zero]
    have hneg_p₁0 : MvPolynomial.pderiv (0 : Fin 2) (-p₁) = 0 := by
      rw [map_neg, hp₁0, neg_zero]
    have hiso4 : ∀ j ∈ (Finset.univ : Finset (Fin 6)), j ≠ 4 →
        ∀ a : ℂ, expn1 j - expn1 4 ≠ MvPolynomial.C a := by
      intro j _ hj a ha
      fin_cases j
      · exact pderiv0_sub_eq_C_absurd hp₁c0 hp₂0 ha
      · exact pderiv0_sub_eq_C_absurd hneg_p₁c0 hp₂0 ha
      · exact pderiv0_sub_eq_C_absurd hp₁0 hp₂0 ha
      · exact pderiv0_sub_eq_C_absurd hneg_p₁0 hp₂0 ha
      · exact hj rfl
      · apply hp₂_nc (-a / 2)
        have ha' : -p₂ - p₂ = MvPolynomial.C a := ha
        refine MvPolynomial.funext fun z ↦ ?_
        have hz := congrArg (MvPolynomial.eval z) ha'
        simp only [map_sub, map_neg, MvPolynomial.eval_C] at hz
        rw [MvPolynomial.eval_C]; linear_combination -(1 / 2 : ℂ) * hz
    have hc4 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      Finset.univ coeff1 expn1 hsum1 (Finset.mem_univ 4) hiso4
    have hcoeff4 : coeff1 4 = MvPolynomial.C (-trinomialA2 w) * H₁ := rfl
    rw [hcoeff4] at hc4
    apply hH₁_ne; apply MvPolynomial.funext; intro z
    have hz := congrArg (MvPolynomial.eval z) hc4
    simp only [map_mul, MvPolynomial.eval_C, map_zero] at hz
    rcases mul_eq_zero.mp hz with hnegA2 | hH1z
    · exact absurd (neg_eq_zero.mp hnegA2) hA2
    · exact hH1z
  · -- `pderiv 0 p₁ ≠ 0` and `pderiv 0 p₂ = 0`: symmetric contradiction (`p₁` is isolated in `hE2`)
    exfalso
    have hH₃_ne : H₃ ≠ 0 := fun h0 ↦
      hp₁0 (pderiv0_eq_zero_of_iterate_mvExpPolyDerivStep_eq_zero p₁ hk h0)
    have hp₁_nc : ∀ a : ℂ, p₁ ≠ MvPolynomial.C a := by
      rintro a rfl; exact hp₁0 MvPolynomial.pderiv_C
    let p₂c : MvPolynomial (Fin 2) ℂ := translateMvPolynomial p₂ c
    let coeff2 : Fin 6 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.C (trinomialA1 w), MvPolynomial.C (trinomialA2 w),
        MvPolynomial.C (-trinomialA1 w), MvPolynomial.C (-trinomialA2 w),
        MvPolynomial.C (-trinomialA2 w) * H₃, MvPolynomial.C (-trinomialA1 w) * H₄]
    let expn2 : Fin 6 → MvPolynomial (Fin 2) ℂ := ![p₂c, -p₂c, p₂, -p₂, p₁, -p₁]
    have hsum2 : ∀ z : Fin 2 → ℂ,
        ∑ i : Fin 6, MvPolynomial.eval z (coeff2 i) *
          Complex.exp (MvPolynomial.eval z (expn2 i)) = 0 := by
      intro z
      rw [Fin.sum_univ_six]
      change MvPolynomial.eval z (MvPolynomial.C (trinomialA1 w)) *
          Complex.exp (MvPolynomial.eval z p₂c) +
        MvPolynomial.eval z (MvPolynomial.C (trinomialA2 w)) *
          Complex.exp (MvPolynomial.eval z (-p₂c)) +
        MvPolynomial.eval z (MvPolynomial.C (-trinomialA1 w)) *
          Complex.exp (MvPolynomial.eval z p₂) +
        MvPolynomial.eval z (MvPolynomial.C (-trinomialA2 w)) *
          Complex.exp (MvPolynomial.eval z (-p₂)) +
        MvPolynomial.eval z (MvPolynomial.C (-trinomialA2 w) * H₃) *
          Complex.exp (MvPolynomial.eval z p₁) +
        MvPolynomial.eval z (MvPolynomial.C (-trinomialA1 w) * H₄) *
          Complex.exp (MvPolynomial.eval z (-p₁)) = 0
      simp only [p₂c, MvPolynomial.eval_C, map_mul, map_neg, eval_translateMvPolynomial]
      linear_combination hE2 z
    have hp₂c0 : MvPolynomial.pderiv (0 : Fin 2) p₂c = 0 := pderiv0_translate_eq_zero p₂ c hp₂0
    have hneg_p₂c0 : MvPolynomial.pderiv (0 : Fin 2) (-p₂c) = 0 := by
      rw [map_neg, hp₂c0, neg_zero]
    have hneg_p₂0 : MvPolynomial.pderiv (0 : Fin 2) (-p₂) = 0 := by
      rw [map_neg, hp₂0, neg_zero]
    have hiso4 : ∀ j ∈ (Finset.univ : Finset (Fin 6)), j ≠ 4 →
        ∀ a : ℂ, expn2 j - expn2 4 ≠ MvPolynomial.C a := by
      intro j _ hj a ha
      fin_cases j
      · exact pderiv0_sub_eq_C_absurd hp₂c0 hp₁0 ha
      · exact pderiv0_sub_eq_C_absurd hneg_p₂c0 hp₁0 ha
      · exact pderiv0_sub_eq_C_absurd hp₂0 hp₁0 ha
      · exact pderiv0_sub_eq_C_absurd hneg_p₂0 hp₁0 ha
      · exact hj rfl
      · apply hp₁_nc (-a / 2)
        have ha' : -p₁ - p₁ = MvPolynomial.C a := ha
        refine MvPolynomial.funext fun z ↦ ?_
        have hz := congrArg (MvPolynomial.eval z) ha'
        simp only [map_sub, map_neg, MvPolynomial.eval_C] at hz
        rw [MvPolynomial.eval_C]; linear_combination -(1 / 2 : ℂ) * hz
    have hc4 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      Finset.univ coeff2 expn2 hsum2 (Finset.mem_univ 4) hiso4
    have hcoeff4 : coeff2 4 = MvPolynomial.C (-trinomialA2 w) * H₃ := rfl
    rw [hcoeff4] at hc4
    apply hH₃_ne; apply MvPolynomial.funext; intro z
    have hz := congrArg (MvPolynomial.eval z) hc4
    simp only [map_mul, MvPolynomial.eval_C, map_zero] at hz
    rcases mul_eq_zero.mp hz with hnegA2 | hH3z
    · exact absurd (neg_eq_zero.mp hnegA2) hA2
    · exact hH3z
  · -- Both `pderiv 0 p₁ ≠ 0` and `pderiv 0 p₂ ≠ 0`: branches (i) and (ii)
    by_cases hsub : ∃ η : ℂ, p₂ - p₁ = MvPolynomial.C η
    · exact Or.inl (pderiv0_nonzero_case1 hk c hw1 hf_diff hg_diff p₁ p₂ hp₁0 hp₂0 h1 h2 h3 h4 hsub)
    · rcases pderiv0_nonzero_case2 hk c hw1 hf_diff hg_diff p₁ p₂ hp₁0 hp₂0 h1 h2 h3 h4 hsub with
        hb1 | hb2
      · exact Or.inl hb1
      · exact Or.inr (Or.inl hb2)

/-- **Zero-kernel specialization of Theorem 3**: when $(f, g)$ additionally satisfies the
non-degenerate eigen-condition $\partial_{z_0}^{2k} f = \mu f$, $\partial_{z_0}^{2k} g = \mu g$
for some $\mu \neq 0$, the degenerate $\alpha = 0$ branch is excluded and the kernel remainders
$P_f, P_g$ vanish identically. -/
theorem characterization_trinomial_pdd_difference_system_zero_kernel {k : ℕ} (hk : 1 ≤ k)
    (c : Fin 2 → ℂ) {w : ℂ} (hw : w ^ 2 ≠ 0 ∧ w ^ 2 ≠ 1) {f g : (Fin 2 → ℂ) → ℂ}
    (hf_trans : Complex.IsTranscendentalEntireOn f)
    (hg_trans : Complex.IsTranscendentalEntireOn g)
    (hf_ord : Complex.IsFiniteOrderOn f)
    (hg_ord : Complex.IsFiniteOrderOn g)
    (hf_not_per : ¬ ∀ z : Fin 2 → ℂ, f (z + c) = f z)
    (hg_not_per : ¬ ∀ z : Fin 2 → ℂ, g (z + c) = g z)
    (heq₁ : ∀ z : Fin 2 → ℂ,
      ((TauCeti.partialDeriv 0)^[k] f z) ^ 2 +
        2 * w * ((TauCeti.partialDeriv 0)^[k] f z) * (g (z + c) - g z) +
        (g (z + c) - g z) ^ 2 = 1)
    (heq₂ : ∀ z : Fin 2 → ℂ,
      ((TauCeti.partialDeriv 0)^[k] g z) ^ 2 +
        2 * w * ((TauCeti.partialDeriv 0)^[k] g z) * (f (z + c) - f z) +
        (f (z + c) - f z) ^ 2 = 1)
    (heig : ∃ μ : ℂ, μ ≠ 0 ∧
      (∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[2 * k] f z = μ * f z) ∧
      (∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[2 * k] g z = μ * g z)) :
    (∃ (α β γ η : ℂ) (Φ₁ : Polynomial ℂ),
      α ≠ 0 ∧
      (∀ z₂, Φ₁.eval (z₂ + c 1) = Φ₁.eval z₂) ∧
      (c 1 ≠ 0 → Φ₁.natDegree ≤ 1) ∧
      Complex.exp (α * c 0 + β * c 1) =
        (trinomialA2 w * Complex.exp η) /
          ((-1 : ℂ) ^ k * trinomialA1 w * α ^ k + trinomialA2 w * Complex.exp η) ∧
      Complex.exp (2 * η) = 1 ∧
      α ^ k = -(((-1 : ℂ) ^ k * trinomialA1 w ^ 2 + trinomialA2 w ^ 2) /
        ((-1 : ℂ) ^ k * trinomialA1 w * trinomialA2 w * Complex.exp η)) ∧
      (∀ z, f z = (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) +
        (-1 : ℂ) ^ k * trinomialA2 w *
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ))) /
        (Complex.sqrt 2 * α ^ k)) ∧
      (∀ z, g z = (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ + η) +
        (-1 : ℂ) ^ k * trinomialA2 w *
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ + η))) /
        (Complex.sqrt 2 * α ^ k))) ∨
    (Even k ∧
      ∃ (α β γ η : ℂ) (Φ₁ : Polynomial ℂ),
        α ≠ 0 ∧
        (∀ z₂, Φ₁.eval (z₂ + c 1) = Φ₁.eval z₂) ∧
        (c 1 ≠ 0 → Φ₁.natDegree ≤ 1) ∧
        Complex.exp (α * c 0 + β * c 1) = 1 + Complex.exp (-η) * α ^ k ∧
        Complex.exp (2 * η) = 1 ∧
        α ^ k = -2 * Complex.exp η ∧
        (∀ z, f z = (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) +
          trinomialA2 w * Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ))) /
          (Complex.sqrt 2 * α ^ k)) ∧
        (∀ z, g z = (trinomialA1 w * Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) + η) +
          trinomialA2 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ - η)) /
          (Complex.sqrt 2 * α ^ k))) := by
  have hw1 : w ^ 2 ≠ 1 := hw.2
  obtain ⟨μ, hμ_ne, heig_f, heig_g⟩ := heig
  have hA1 := trinomialA1_ne_zero hw1
  have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
  have h2ne : Complex.sqrt 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq2; norm_num at hsq2
  have hkill_P : ∀ (α β γ : ℂ) (Φ₁ : Polynomial ℂ) (P : (Fin 2 → ℂ) → ℂ)
      (h : (Fin 2 → ℂ) → ℂ),
      α ≠ 0 →
      Differentiable ℂ P →
      (∀ z, (TauCeti.partialDeriv 0)^[k] P z = 0) →
      (∀ z, (TauCeti.partialDeriv 0)^[2 * k] h z = μ * h z) →
      (∀ z, h z = (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) +
        (-1 : ℂ) ^ k * trinomialA2 w *
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ))) /
        (Complex.sqrt 2 * α ^ k) + P z) →
      ∀ z, P z = 0 := by
    intro α β γ Φ₁ P h hα hP_diff hP_pd hh_eig hh_eq
    have hL_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
        α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) := by
      have hz0 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 0) := differentiable_apply 0
      have hz1 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 1) := differentiable_apply 1
      exact (((hz0.const_mul α).add (hz1.const_mul β)).add
        (Φ₁.differentiable.comp hz1)).add (differentiable_const γ)
    have hL_neg_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
        -(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ)) := hL_diff.neg
    let h₀ : (Fin 2 → ℂ) → ℂ := fun z ↦
      (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) +
        (-1 : ℂ) ^ k * trinomialA2 w *
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ))) /
        (Complex.sqrt 2 * α ^ k)
    have hh_fun : h = h₀ + P := funext hh_eq
    have hneg_pow : (-α) ^ k = (-1 : ℂ) ^ k * α ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
    have hneg_pow2 : (-α) ^ (2 * k) = α ^ (2 * k) := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_mul, neg_one_sq, one_pow, one_mul]
    have hsign_sq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hden_k : Complex.sqrt 2 * α ^ k ≠ 0 := mul_ne_zero h2ne (pow_ne_zero k hα)
    have hpd_k_h₀ : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[k] h₀ z =
        (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) +
          trinomialA2 w * Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ))) /
          Complex.sqrt 2 := by
      intro z
      have hh₀_sum : h₀ =
          (fun u ↦ (trinomialA1 w / (Complex.sqrt 2 * α ^ k)) *
            Complex.exp (α * u 0 + β * u 1 + Φ₁.eval (u 1) + γ)) +
          (fun u ↦ ((-1 : ℂ) ^ k * trinomialA2 w / (Complex.sqrt 2 * α ^ k)) *
            Complex.exp (-(α * u 0 + β * u 1 + Φ₁.eval (u 1) + γ))) := by
        ext u; simp only [h₀, Pi.add_apply]; ring
      rw [hh₀_sum,
        TauCeti.iterate_partialDeriv_add (hL_diff.cexp.const_mul _)
          (hL_neg_diff.cexp.const_mul _) 0 k,
        Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 k,
        TauCeti.iterate_partialDeriv_const_mul _ 0 k]
      dsimp only
      rw [iterate_partialDeriv_cexp_affine_finTwo α β γ Φ₁ k z,
        iterate_partialDeriv_cexp_neg_affine_finTwo α β γ Φ₁ k z, hneg_pow]
      field_simp [hden_k]
      linear_combination trinomialA2 w *
        Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ)) * hsign_sq
    have hpd_2k_h₀ :
        ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[2 * k] h₀ z = α ^ (2 * k) * h₀ z := by
      intro z
      have hh₀_sum : h₀ =
          (fun u ↦ (trinomialA1 w / (Complex.sqrt 2 * α ^ k)) *
            Complex.exp (α * u 0 + β * u 1 + Φ₁.eval (u 1) + γ)) +
          (fun u ↦ ((-1 : ℂ) ^ k * trinomialA2 w / (Complex.sqrt 2 * α ^ k)) *
            Complex.exp (-(α * u 0 + β * u 1 + Φ₁.eval (u 1) + γ))) := by
        ext u; simp only [h₀, Pi.add_apply]; ring
      rw [hh₀_sum,
        TauCeti.iterate_partialDeriv_add (hL_diff.cexp.const_mul _)
          (hL_neg_diff.cexp.const_mul _) 0 (2 * k),
        Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 (2 * k),
        TauCeti.iterate_partialDeriv_const_mul _ 0 (2 * k)]
      dsimp only
      rw [iterate_partialDeriv_cexp_affine_finTwo α β γ Φ₁ (2 * k) z,
        iterate_partialDeriv_cexp_neg_affine_finTwo α β γ Φ₁ (2 * k) z, hneg_pow2]
      simp only [Pi.add_apply]; ring
    have hpd_2k_P : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[2 * k] P z = 0 := by
      have h0_iter : ∀ m : ℕ, (TauCeti.partialDeriv 0)^[m] 0 = (0 : (Fin 2 → ℂ) → ℂ) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [iterate_succ_apply', ih, TauCeti.partialDeriv_zero_fun]
      intro z
      have h2k : (TauCeti.partialDeriv 0)^[2 * k] P =
          (TauCeti.partialDeriv 0)^[k] ((TauCeti.partialDeriv 0)^[k] P) := by
        rw [two_mul, Function.iterate_add_apply]
      have h0_eq : (TauCeti.partialDeriv 0)^[k] P = 0 := funext hP_pd
      rw [h2k, h0_eq, h0_iter k, Pi.zero_apply]
    have hh₀_diff : Differentiable ℂ h₀ := by
      have hh₀_eq : h₀ = fun z : Fin 2 → ℂ ↦
          (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) +
            (-1 : ℂ) ^ k * trinomialA2 w *
              Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ))) *
            (Complex.sqrt 2 * α ^ k)⁻¹ := by
        ext z; simp only [h₀, div_eq_mul_inv]
      rw [hh₀_eq]
      exact ((hL_diff.cexp.const_mul _).add (hL_neg_diff.cexp.const_mul _)).mul_const _
    have hpd_2k_h : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[2 * k] h z = α ^ (2 * k) * h₀ z := by
      intro z
      rw [hh_fun, TauCeti.iterate_partialDeriv_add hh₀_diff hP_diff 0 (2 * k),
        Pi.add_apply, hpd_2k_h₀ z, hpd_2k_P z, add_zero]
    have hpd_k_h : ∀ z : Fin 2 → ℂ,
        (TauCeti.partialDeriv 0)^[k] h z = (TauCeti.partialDeriv 0)^[k] h₀ z := by
      intro z
      rw [hh_fun, TauCeti.iterate_partialDeriv_add hh₀_diff hP_diff 0 k,
        Pi.add_apply, hP_pd z, add_zero]
    have heig_pd : ∀ z : Fin 2 → ℂ,
        α ^ (2 * k) * ((TauCeti.partialDeriv 0)^[k] h₀ z) =
          μ * ((TauCeti.partialDeriv 0)^[k] h₀ z) := by
      intro z
      have hlhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ (TauCeti.partialDeriv 0)^[2 * k] h u) z =
          α ^ (2 * k) * ((TauCeti.partialDeriv 0)^[k] h₀ z) := by
        have hfn : (fun u ↦ (TauCeti.partialDeriv 0)^[2 * k] h u) =
            fun u ↦ α ^ (2 * k) * h₀ u := funext hpd_2k_h
        rw [hfn, TauCeti.iterate_partialDeriv_const_mul _ 0 k]
      have hrhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ μ * h u) z =
          μ * ((TauCeti.partialDeriv 0)^[k] h₀ z) := by
        rw [TauCeti.iterate_partialDeriv_const_mul μ 0 k]
        dsimp only
        rw [hpd_k_h z]
      have hfn2 : (fun u ↦ (TauCeti.partialDeriv 0)^[2 * k] h u) = fun u ↦ μ * h u :=
        funext hh_eig
      rw [hfn2] at hlhs
      exact hlhs.symm.trans hrhs
    have hμ_eq : μ = α ^ (2 * k) := by
      by_contra hne_μ
      have hzero_k : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[k] h₀ z = 0 := by
        intro z
        have hmul : (α ^ (2 * k) - μ) * ((TauCeti.partialDeriv 0)^[k] h₀ z) = 0 := by
          linear_combination heig_pd z
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hne_μ))
      have h0 := hzero_k 0
      have h1 := hzero_k ![1 / α, 0]
      rw [hpd_k_h₀ 0, div_eq_zero_iff] at h0
      rw [hpd_k_h₀ ![1 / α, 0], div_eq_zero_iff] at h1
      have h0' := h0.resolve_right h2ne
      have h1' := h1.resolve_right h2ne
      simp only [Pi.zero_apply, mul_zero, zero_add] at h0'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h1'
      have ha1 : α * (1 / α) = 1 := mul_one_div_cancel hα
      rw [ha1, show 1 + Φ₁.eval 0 + γ = (Φ₁.eval 0 + γ) + 1 by ring,
        show -((Φ₁.eval 0 + γ) + 1) = -(Φ₁.eval 0 + γ) + -1 by ring,
        Complex.exp_add (Φ₁.eval 0 + γ) 1,
        Complex.exp_add (-(Φ₁.eval 0 + γ)) (-1)] at h1'
      have hcomb : trinomialA1 w * Complex.exp (Φ₁.eval 0 + γ) *
          (Complex.exp 1 - Complex.exp (-1)) = 0 := by
        calc trinomialA1 w * Complex.exp (Φ₁.eval 0 + γ) * (Complex.exp 1 - Complex.exp (-1))
            = (trinomialA1 w * (Complex.exp (Φ₁.eval 0 + γ) * Complex.exp 1) +
                trinomialA2 w * (Complex.exp (-(Φ₁.eval 0 + γ)) * Complex.exp (-1))) -
              (trinomialA1 w * Complex.exp (Φ₁.eval 0 + γ) +
                trinomialA2 w * Complex.exp (-(Φ₁.eval 0 + γ))) * Complex.exp (-1) := by ring
          _ = 0 - 0 * Complex.exp (-1) := by rw [h1', h0']
          _ = 0 := by ring
      rcases mul_eq_zero.mp hcomb with hC | hdiff_e
      · exact hA1 ((mul_eq_zero.mp hC).resolve_right (Complex.exp_ne_zero _))
      · have he12 : Complex.exp (2 : ℂ) = 1 := by
          have h1m1 : Complex.exp (1 : ℂ) = Complex.exp (-1 : ℂ) := by linear_combination hdiff_e
          calc Complex.exp (2 : ℂ) = Complex.exp (1 + 1 : ℂ) := by norm_num
            _ = Complex.exp (1 : ℂ) * Complex.exp (1 : ℂ) := Complex.exp_add 1 1
            _ = Complex.exp (1 : ℂ) * Complex.exp (-1 : ℂ) := by rw [← h1m1]
            _ = Complex.exp (1 + -1 : ℂ) := (Complex.exp_add 1 (-1)).symm
            _ = 1 := by norm_num
        have hreal : Real.exp 2 = 1 := by
          have hre := congrArg Complex.re he12
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp,
            Complex.ofReal_re, Complex.one_re] at hre
          exact hre
        have hgt : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
        linarith
    intro z
    have h5 := hh_eig z
    rw [hpd_2k_h z, hh_eq z, hμ_eq] at h5
    have hmulP : α ^ (2 * k) * P z = 0 := by linear_combination -h5
    exact (mul_eq_zero.mp hmulP).resolve_left (pow_ne_zero (2 * k) hα)
  rcases characterization_trinomial_pdd_difference_system hk c hw hf_trans hg_trans hf_ord
    hg_ord hf_not_per hg_not_per heq₁ heq₂ with hb1 | ⟨hk_even, hb2⟩ | hb3
  · obtain ⟨α, β, γ, η, Φ₁, P_f, P_g, hα, hΦ_per, hΦ_deg, hPf_diff, hPg_diff, hPf_pd, hPg_pd,
      _, _, hexp_c, hexp_2η, hαk, hf_eq, hg_eq⟩ := hb1
    have hPf0 := hkill_P α β γ Φ₁ P_f f hα hPf_diff hPf_pd heig_f hf_eq
    have hPg0 := hkill_P α β (γ + η) Φ₁ P_g g hα hPg_diff hPg_pd heig_g fun z ↦ by
      rw [hg_eq z]; congr 1; congr 1; congr 1
      · congr 1; congr 1; ring
      · congr 1; congr 1; ring
    left
    refine ⟨α, β, γ, η, Φ₁, hα, hΦ_per, hΦ_deg, hexp_c, hexp_2η, hαk,
      fun z ↦ by simpa [hPf0 z] using hf_eq z, fun z ↦ by simpa [hPg0 z] using hg_eq z⟩
  · obtain ⟨α, β, γ, η, Φ₁, P_f, P_g, hα, hΦ_per, hΦ_deg, hPf_diff, hPg_diff, hPf_pd, hPg_pd,
      _, _, hexp_c, hexp_2η, hαk, hf_eq, hg_eq⟩ := hb2
    have hPf0 := hkill_P α β γ Φ₁ P_f f hα hPf_diff hPf_pd heig_f fun z ↦ by
      rw [hf_eq z, hk_even.neg_one_pow, one_mul]
    have hPg0 : ∀ z, P_g z = 0 := by
      have hneg_α : -α ≠ 0 := neg_ne_zero.mpr hα
      have hneg_αk : (-α) ^ k = α ^ k := by
        rw [neg_eq_neg_one_mul, mul_pow, hk_even.neg_one_pow, one_mul]
      refine hkill_P (-α) (-β) (η - γ) (-Φ₁) P_g g hneg_α hPg_diff hPg_pd heig_g fun z ↦ ?_
      rw [hg_eq z, hk_even.neg_one_pow, one_mul, hneg_αk]
      have he1 : -α * z 0 + -β * z 1 + (-Φ₁).eval (z 1) + (η - γ) =
          -(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) + η := by
        simp only [Polynomial.eval_neg]; ring
      have he2 : -(-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) + η) =
          α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ - η := by ring
      rw [he1, he2]
    right
    refine ⟨hk_even, α, β, γ, η, Φ₁, hα, hΦ_per, hΦ_deg, hexp_c, hexp_2η, hαk,
      fun z ↦ by simpa [hPf0 z] using hf_eq z, fun z ↦ by simpa [hPg0 z] using hg_eq z⟩
  · exfalso
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hf_pd, _, _, _⟩ := hb3
    have h2k : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[2 * k] f z = 0 := by
      have hstep : ∀ m : ℕ, 1 ≤ m → ∀ u : Fin 2 → ℂ,
          (TauCeti.partialDeriv 0)^[m] ((TauCeti.partialDeriv 0)^[k] f) u = 0 := by
        intro m hm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        induction d with
        | zero =>
          intro u
          rw [iterate_one, TauCeti.partialDeriv_eq_deriv_update
            ((TauCeti.differentiable_iterate_partialDeriv hf_trans.differentiable 0 k) u) 0]
          have hfn : (fun s ↦ (TauCeti.partialDeriv 0)^[k] f (Function.update u 0 s)) =
              fun _ ↦ (TauCeti.partialDeriv 0)^[k] f u := funext fun s ↦ by
            rw [hf_pd, hf_pd]; simp
          rw [hfn, deriv_const]
        | succ d ih =>
          intro u
          have ih_fun : (TauCeti.partialDeriv 0)^[d.succ] ((TauCeti.partialDeriv 0)^[k] f) = 0 :=
            funext (ih (by omega))
          rw [iterate_succ_apply', ih_fun, TauCeti.partialDeriv_zero_fun, Pi.zero_apply]
      intro z
      rw [show (TauCeti.partialDeriv 0)^[2 * k] f =
        (TauCeti.partialDeriv 0)^[k] ((TauCeti.partialDeriv 0)^[k] f) by
        rw [two_mul, Function.iterate_add_apply]]
      exact hstep k hk z
    have hf0 : f = 0 := funext fun z ↦ by
      have h1 := heig_f z; rw [h2k z] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hμ_ne
    exact hf_trans.ne_mvPolynomial_eval 0 hf0

/-! ### Section 3: Example 3.5 (`w = 2`, `k = 2`, `α^2 = -2`) -/

private lemma complex_sqrt_neg_one : Complex.sqrt (-1) = Complex.I := by
  have hsq : Complex.sqrt (-1) ^ 2 = Complex.I ^ 2 := by rw [Complex.sq_sqrt (-1), Complex.I_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have him := Complex.sqrt_im_nonneg (by norm_num : (0 : ℝ) ≤ (-1 : ℂ).im)
    rw [h] at him; norm_num at him

private lemma trinomialA1_two : trinomialA1 2 = (Complex.sqrt 3 - 3) / 6 := by
  rw [trinomialA1_def, show (1 : ℂ) + 2 = 3 by norm_num, show (1 : ℂ) - 2 = -1 by norm_num,
    complex_sqrt_neg_one]
  have hsq3 : Complex.sqrt 3 ^ 2 = 3 := Complex.sq_sqrt 3
  have hs3 : Complex.sqrt 3 ≠ 0 := fun h0 ↦ by rw [h0] at hsq3; norm_num at hsq3
  field_simp [hs3, Complex.I_ne_zero]; rw [Complex.I_sq]; linear_combination 2 * hsq3

private lemma trinomialA2_two : trinomialA2 2 = (Complex.sqrt 3 + 3) / 6 := by
  rw [trinomialA2_def, show (1 : ℂ) + 2 = 3 by norm_num, show (1 : ℂ) - 2 = -1 by norm_num,
    complex_sqrt_neg_one]
  have hsq3 : Complex.sqrt 3 ^ 2 = 3 := Complex.sq_sqrt 3
  have hs3 : Complex.sqrt 3 ≠ 0 := fun h0 ↦ by rw [h0] at hsq3; norm_num at hsq3
  field_simp [hs3, Complex.I_ne_zero]; rw [Complex.I_sq]; linear_combination 2 * hsq3

/-- **Example 3.5 of `arXiv:2311.00011`**: for $k = 2$, $w = 2$, $\alpha^2 = -2$, and
$\alpha c_0 + c_1 = (2m + 1)\pi i$ ($m \in \mathbb{Z}$), the pair
$$f(z_0, z_1) = \frac{1}{12\sqrt{2}}\bigl[(3 - \sqrt{3}) e^{\alpha z_0 + z_1 + 1} -
  (3 + \sqrt{3}) e^{-(\alpha z_0 + z_1 + 1)}\bigr],$$
$$g(z_0, z_1) = \frac{1}{12\sqrt{2}}\bigl[(3 - \sqrt{3}) e^{-(\alpha z_0 + z_1 + 1)} -
  (3 + \sqrt{3}) e^{\alpha z_0 + z_1 + 1}\bigr]$$
consists of finite-order transcendental entire non-$c$-periodic functions solving `\eqref{e1.6}`. -/
theorem example_trinomial_pdd_difference_case2 {α : ℂ} (hα2 : α ^ 2 = -2) (m : ℤ)
    (c : Fin 2 → ℂ) (hc : α * c 0 + c 1 = (2 * (m : ℂ) + 1) * Complex.I * Real.pi) :
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦
      (1 / (12 * Complex.sqrt 2)) *
        ((3 - Complex.sqrt 3) * Complex.exp (α * z 0 + z 1 + 1) -
          (3 + Complex.sqrt 3) * Complex.exp (-(α * z 0 + z 1 + 1)))
    let g : (Fin 2 → ℂ) → ℂ := fun z ↦
      (1 / (12 * Complex.sqrt 2)) *
        ((3 - Complex.sqrt 3) * Complex.exp (-(α * z 0 + z 1 + 1)) -
          (3 + Complex.sqrt 3) * Complex.exp (α * z 0 + z 1 + 1))
    Complex.IsTranscendentalEntireOn f ∧
    Complex.IsTranscendentalEntireOn g ∧
    Complex.IsFiniteOrderOn f ∧
    Complex.IsFiniteOrderOn g ∧
    (¬ ∀ z : Fin 2 → ℂ, f (z + c) = f z) ∧
    (¬ ∀ z : Fin 2 → ℂ, g (z + c) = g z) ∧
    (∀ z : Fin 2 → ℂ,
      ((TauCeti.partialDeriv 0)^[2] f z) ^ 2 +
        2 * 2 * ((TauCeti.partialDeriv 0)^[2] f z) * (g (z + c) - g z) +
        (g (z + c) - g z) ^ 2 = 1) ∧
    (∀ z : Fin 2 → ℂ,
      ((TauCeti.partialDeriv 0)^[2] g z) ^ 2 +
        2 * 2 * ((TauCeti.partialDeriv 0)^[2] g z) * (f (z + c) - f z) +
        (f (z + c) - f z) ^ 2 = 1) := by
  intro f g
  have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0] at hα2; norm_num at hα2
  have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
  have h2ne : Complex.sqrt 2 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq2; norm_num at hsq2
  have hsq3 : Complex.sqrt 3 ^ 2 = 3 := Complex.sq_sqrt 3
  have hs3_ne : Complex.sqrt 3 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq3; norm_num at hsq3
  have h3m_ne : (3 : ℂ) - Complex.sqrt 3 ≠ 0 := fun h0 ↦ by
    have : Complex.sqrt 3 = 3 := by linear_combination -h0
    rw [this] at hsq3; norm_num at hsq3
  let P : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.X 1 + 1
  have hP_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P = α * z 0 + z 1 + 1 := fun z ↦ by
    simp [P]
  have hP_nc : ∀ a : ℂ, P ≠ MvPolynomial.C a := by
    intro a ha
    have hz := congrArg (MvPolynomial.eval ![1, 0]) ha
    have hz0 := congrArg (MvPolynomial.eval ![0, 0]) ha
    simp only [hP_eval, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      zero_add, MvPolynomial.eval_C] at hz hz0
    exact hα_ne (by linear_combination hz - hz0)
  have h2P_nc : ∀ a : ℂ, P - (-P) ≠ MvPolynomial.C a := by
    intro a ha
    apply hP_nc (a / 2)
    refine MvPolynomial.funext fun z ↦ ?_
    have hz := congrArg (MvPolynomial.eval z) ha
    simp only [map_sub, map_neg, MvPolynomial.eval_C] at hz
    rw [MvPolynomial.eval_C]; linear_combination (1 / 2 : ℂ) * hz
  have hf_trans : Complex.IsTranscendentalEntireOn f := by
    have hfn : f = fun z : Fin 2 → ℂ ↦
        ((1 / (12 * Complex.sqrt 2)) * (3 - Complex.sqrt 3)) *
          Complex.exp (MvPolynomial.eval z P) +
        (-(1 / (12 * Complex.sqrt 2)) * (3 + Complex.sqrt 3)) *
          Complex.exp (MvPolynomial.eval z (-P)) := by
      ext z; simp only [f, hP_eval, map_neg]; ring
    rw [hfn]
    refine MvPolynomial.isTranscendentalEntireOn_two_cexp ?_ hP_nc h2P_nc
    exact mul_ne_zero (one_div_ne_zero (mul_ne_zero (by norm_num) h2ne)) h3m_ne
  have hg_trans : Complex.IsTranscendentalEntireOn g := by
    have hfn : g = fun z : Fin 2 → ℂ ↦
        ((1 / (12 * Complex.sqrt 2)) * (3 - Complex.sqrt 3)) *
          Complex.exp (MvPolynomial.eval z (-P)) +
        (-(1 / (12 * Complex.sqrt 2)) * (3 + Complex.sqrt 3)) *
          Complex.exp (MvPolynomial.eval z P) := by
      ext z; simp only [g, hP_eval, map_neg]; ring
    rw [hfn]
    refine MvPolynomial.isTranscendentalEntireOn_two_cexp ?_
      (fun a ha ↦ hP_nc (-a) (by rw [← neg_neg P, ha, map_neg]))
      (fun a ha ↦ h2P_nc (-a) (by
        have : P - -P = -(-P - P) := by ring
        rw [this, ha, map_neg]))
    exact mul_ne_zero (one_div_ne_zero (mul_ne_zero (by norm_num) h2ne)) h3m_ne
  have hf_ord : Complex.IsFiniteOrderOn f := by
    have h1 := (Complex.cexp_mvPolynomial_isFiniteOrderOn P).const_mul
      ((1 / (12 * Complex.sqrt 2)) * (3 - Complex.sqrt 3))
    have h2 := (Complex.cexp_mvPolynomial_isFiniteOrderOn (-P)).const_mul
      ((1 / (12 * Complex.sqrt 2)) * (3 + Complex.sqrt 3))
    have hf_eq : f =
        (fun z : Fin 2 → ℂ ↦ ((1 / (12 * Complex.sqrt 2)) * (3 - Complex.sqrt 3)) *
          Complex.exp (MvPolynomial.eval z P)) -
        (fun z : Fin 2 → ℂ ↦ ((1 / (12 * Complex.sqrt 2)) * (3 + Complex.sqrt 3)) *
          Complex.exp (MvPolynomial.eval z (-P))) := by
      ext z; simp only [f, Pi.sub_apply, hP_eval, map_neg]; ring
    rw [hf_eq]; exact h1.sub h2
  have hg_ord : Complex.IsFiniteOrderOn g := by
    have h1 := (Complex.cexp_mvPolynomial_isFiniteOrderOn (-P)).const_mul
      ((1 / (12 * Complex.sqrt 2)) * (3 - Complex.sqrt 3))
    have h2 := (Complex.cexp_mvPolynomial_isFiniteOrderOn P).const_mul
      ((1 / (12 * Complex.sqrt 2)) * (3 + Complex.sqrt 3))
    have hg_eq : g =
        (fun z : Fin 2 → ℂ ↦ ((1 / (12 * Complex.sqrt 2)) * (3 - Complex.sqrt 3)) *
          Complex.exp (MvPolynomial.eval z (-P))) -
        (fun z : Fin 2 → ℂ ↦ ((1 / (12 * Complex.sqrt 2)) * (3 + Complex.sqrt 3)) *
          Complex.exp (MvPolynomial.eval z P)) := by
      ext z; simp only [g, Pi.sub_apply, hP_eval, map_neg]; ring
    rw [hg_eq]; exact h1.sub h2
  have hexp_Lc : Complex.exp (α * c 0 + c 1) = -1 := by
    rw [hc, show (2 * (m : ℂ) + 1) * Complex.I * Real.pi =
      (Real.pi * Complex.I) + (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have henexp_Lc : Complex.exp (-(α * c 0 + c 1)) = -1 := by
    rw [Complex.exp_neg, hexp_Lc]; norm_num
  have hf_shift : ∀ z : Fin 2 → ℂ, f (z + c) = -f z := by
    intro z; dsimp only [f]; simp only [Pi.add_apply]
    have harg : α * (z 0 + c 0) + (z 1 + c 1) + 1 = (α * z 0 + z 1 + 1) + (α * c 0 + c 1) := by
      ring
    rw [harg, Complex.exp_add (α * z 0 + z 1 + 1) (α * c 0 + c 1), neg_add,
      Complex.exp_add (-(α * z 0 + z 1 + 1)) (-(α * c 0 + c 1)), hexp_Lc, henexp_Lc]
    ring
  have hg_shift : ∀ z : Fin 2 → ℂ, g (z + c) = -g z := by
    intro z; dsimp only [g]; simp only [Pi.add_apply]
    have harg : α * (z 0 + c 0) + (z 1 + c 1) + 1 = (α * z 0 + z 1 + 1) + (α * c 0 + c 1) := by
      ring
    rw [harg, neg_add, Complex.exp_add (-(α * z 0 + z 1 + 1)) (-(α * c 0 + c 1)),
      Complex.exp_add (α * z 0 + z 1 + 1) (α * c 0 + c 1), hexp_Lc, henexp_Lc]
    ring
  have hs3c : (Complex.sqrt 3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by
    have hsq : (Complex.sqrt 3 : ℂ) ^ 2 = (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 := by
      rw [Complex.sq_sqrt 3, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      have hre := congrArg Complex.re h
      rw [Complex.neg_re, Complex.ofReal_re] at hre
      have h0 : 0 ≤ (Complex.sqrt 3).re := Complex.sqrt_re_nonneg 3
      have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  have hre_exp2 : (Complex.exp (2 : ℂ)).re = Real.exp 2 := by
    have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2c, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hsqrt3_lt : Real.sqrt 3 < 1.75 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hexp2_gt : (4 : ℝ) < Real.exp 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hf0_ne : f 0 ≠ 0 := by
    intro h0; dsimp only [f] at h0; simp only [Pi.zero_apply, mul_zero, zero_add] at h0
    have hmul :
        (3 - Complex.sqrt 3) * Complex.exp 1 - (3 + Complex.sqrt 3) * Complex.exp (-1) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (mul_ne_zero (by norm_num) h2ne))
    rw [Complex.exp_neg] at hmul
    have hmul' := congrArg (· * Complex.exp 1) hmul
    simp only [sub_mul, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero 1),
      mul_one, zero_mul] at hmul'
    have hexp2 : Complex.exp (2 : ℂ) = (3 + Complex.sqrt 3) / (3 - Complex.sqrt 3) := by
      rw [eq_div_iff h3m_ne, show (2 : ℂ) = 1 + 1 by norm_num, Complex.exp_add 1 1]
      linear_combination hmul'
    have hre := congrArg Complex.re hexp2
    have hre_rhs : (((3 : ℂ) + Complex.sqrt 3) / (3 - Complex.sqrt 3)).re =
        (3 + Real.sqrt 3) / (3 - Real.sqrt 3) := by
      have hdiv : ((3 : ℂ) + Complex.sqrt 3) / (3 - Complex.sqrt 3) =
          (((3 + Real.sqrt 3) / (3 - Real.sqrt 3) : ℝ) : ℂ) := by rw [hs3c]; push_cast; rfl
      rw [hdiv, Complex.ofReal_re]
    rw [hre_exp2, hre_rhs] at hre
    have hlt_rhs : (3 + Real.sqrt 3) / (3 - Real.sqrt 3) < 4 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hg0_ne : g 0 ≠ 0 := by
    intro h0; dsimp only [g] at h0; simp only [Pi.zero_apply, mul_zero, zero_add] at h0
    have hmul :
        (3 - Complex.sqrt 3) * Complex.exp (-1) - (3 + Complex.sqrt 3) * Complex.exp 1 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (mul_ne_zero (by norm_num) h2ne))
    rw [Complex.exp_neg] at hmul
    have hmul' := congrArg (· * Complex.exp 1) hmul
    simp only [sub_mul, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero 1),
      mul_one, zero_mul] at hmul'
    have h3p_ne : (3 : ℂ) + Complex.sqrt 3 ≠ 0 := fun h0 ↦ by
      have : Complex.sqrt 3 = -3 := by linear_combination h0
      rw [this] at hsq3; norm_num at hsq3
    have hexp2 : Complex.exp (2 : ℂ) = (3 - Complex.sqrt 3) / (3 + Complex.sqrt 3) := by
      rw [eq_div_iff h3p_ne, show (2 : ℂ) = 1 + 1 by norm_num, Complex.exp_add 1 1]
      linear_combination -hmul'
    have hre := congrArg Complex.re hexp2
    have hre_rhs : (((3 : ℂ) - Complex.sqrt 3) / (3 + Complex.sqrt 3)).re =
        (3 - Real.sqrt 3) / (3 + Real.sqrt 3) := by
      have hdiv : ((3 : ℂ) - Complex.sqrt 3) / (3 + Complex.sqrt 3) =
          (((3 - Real.sqrt 3) / (3 + Real.sqrt 3) : ℝ) : ℂ) := by rw [hs3c]; push_cast; rfl
      rw [hdiv, Complex.ofReal_re]
    rw [hre_exp2, hre_rhs] at hre
    have hlt_rhs : (3 - Real.sqrt 3) / (3 + Real.sqrt 3) < 4 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hzero_of_neg_eq : ∀ x : ℂ, -x = x → x = 0 := fun x hx ↦ by
    linear_combination -(1 / 2 : ℂ) * hx
  have hf_not_per : ¬ ∀ z : Fin 2 → ℂ, f (z + c) = f z := by
    intro hper
    have h0 := hper 0; rw [hf_shift 0] at h0
    exact hf0_ne (hzero_of_neg_eq (f 0) h0)
  have hg_not_per : ¬ ∀ z : Fin 2 → ℂ, g (z + c) = g z := by
    intro hper
    have h0 := hper 0; rw [hg_shift 0] at h0
    exact hg0_ne (hzero_of_neg_eq (g 0) h0)
  have hL_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ α * z 0 + z 1 + 1) :=
    (((differentiable_apply 0).const_mul α).add (differentiable_apply 1)).add
      (differentiable_const 1)
  have hL1 : Differentiable ℂ (fun u : Fin 2 → ℂ ↦
      α * u 0 + 1 * u 1 + (0 : Polynomial ℂ).eval (u 1) + 1) := by simpa using hL_diff
  have hL1_neg : Differentiable ℂ (fun u : Fin 2 → ℂ ↦
      -(α * u 0 + 1 * u 1 + (0 : Polynomial ℂ).eval (u 1) + 1)) := hL1.neg
  have hpdf : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[2] f z =
      (trinomialA1 2 * Complex.exp (α * z 0 + z 1 + 1) +
        trinomialA2 2 * Complex.exp (-(α * z 0 + z 1 + 1))) / Complex.sqrt 2 := by
    intro z
    have hf_sum : f =
        (fun u ↦ ((1 / (12 * Complex.sqrt 2)) * (3 - Complex.sqrt 3)) *
          Complex.exp (α * u 0 + 1 * u 1 + (0 : Polynomial ℂ).eval (u 1) + 1)) +
        (fun u ↦ (-(1 / (12 * Complex.sqrt 2)) * (3 + Complex.sqrt 3)) *
          Complex.exp (-(α * u 0 + 1 * u 1 + (0 : Polynomial ℂ).eval (u 1) + 1))) := by
      ext u; simp only [f, Pi.add_apply, Polynomial.eval_zero, one_mul, add_zero]
      field_simp [h2ne]; ring
    have h1 := iterate_partialDeriv_cexp_affine_finTwo α 1 1 0 2 z
    have h2 := iterate_partialDeriv_cexp_neg_affine_finTwo α 1 1 0 2 z
    rw [hf_sum,
      TauCeti.iterate_partialDeriv_add (hL1.cexp.const_mul _) (hL1_neg.cexp.const_mul _) 0 2,
      Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 2,
      TauCeti.iterate_partialDeriv_const_mul _ 0 2]
    dsimp only
    rw [h1, h2, trinomialA1_two, trinomialA2_two]
    simp only [Polynomial.eval_zero, one_mul, add_zero, neg_sq, hα2]
    field_simp [h2ne]; ring
  have hpdg : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[2] g z =
      (trinomialA1 2 * Complex.exp (-(α * z 0 + z 1 + 1)) +
        trinomialA2 2 * Complex.exp (α * z 0 + z 1 + 1)) / Complex.sqrt 2 := by
    intro z
    have hg_sum : g =
        (fun u ↦ ((1 / (12 * Complex.sqrt 2)) * (3 - Complex.sqrt 3)) *
          Complex.exp (-(α * u 0 + 1 * u 1 + (0 : Polynomial ℂ).eval (u 1) + 1))) +
        (fun u ↦ (-(1 / (12 * Complex.sqrt 2)) * (3 + Complex.sqrt 3)) *
          Complex.exp (α * u 0 + 1 * u 1 + (0 : Polynomial ℂ).eval (u 1) + 1)) := by
      ext u; simp only [g, Pi.add_apply, Polynomial.eval_zero, one_mul, add_zero]
      field_simp [h2ne]; ring
    have h1 := iterate_partialDeriv_cexp_neg_affine_finTwo α 1 1 0 2 z
    have h2 := iterate_partialDeriv_cexp_affine_finTwo α 1 1 0 2 z
    rw [hg_sum,
      TauCeti.iterate_partialDeriv_add (hL1_neg.cexp.const_mul _) (hL1.cexp.const_mul _) 0 2,
      Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 2,
      TauCeti.iterate_partialDeriv_const_mul _ 0 2]
    dsimp only
    rw [h1, h2, trinomialA1_two, trinomialA2_two]
    simp only [Polynomial.eval_zero, one_mul, add_zero, neg_sq, hα2]
    field_simp [h2ne]; ring
  have hdg : ∀ z : Fin 2 → ℂ, g (z + c) - g z =
      (trinomialA2 2 * Complex.exp (α * z 0 + z 1 + 1) +
        trinomialA1 2 * Complex.exp (-(α * z 0 + z 1 + 1))) / Complex.sqrt 2 := by
    intro z; rw [hg_shift z, trinomialA1_two, trinomialA2_two]; dsimp only [g]
    field_simp [h2ne]; ring
  have hdf : ∀ z : Fin 2 → ℂ, f (z + c) - f z =
      (trinomialA2 2 * Complex.exp (-(α * z 0 + z 1 + 1)) +
        trinomialA1 2 * Complex.exp (α * z 0 + z 1 + 1)) / Complex.sqrt 2 := by
    intro z; rw [hf_shift z, trinomialA1_two, trinomialA2_two]; dsimp only [f]
    field_simp [h2ne]; ring
  have hw2 : (2 : ℂ) ^ 2 ≠ 1 := by norm_num
  refine ⟨hf_trans, hg_trans, hf_ord, hg_ord, hf_not_per, hg_not_per, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hpdf z, hdg z]
    simpa [add_neg_cancel] using
      trinomial_reconstruction hw2 (α * z 0 + z 1 + 1) (-(α * z 0 + z 1 + 1))
  · rw [hpdg z, hdf z]
    have hrec := trinomial_reconstruction hw2 (-(α * z 0 + z 1 + 1)) (α * z 0 + z 1 + 1)
    rw [show -(α * z 0 + z 1 + 1) + (α * z 0 + z 1 + 1) = 0 from neg_add_cancel _,
      Complex.exp_zero] at hrec
    exact hrec

/-- Concrete instantiation of Example 3.5 with $c = (0, (2m + 1)\pi i)$, where both
$c_0 + c_1 = (2m + 1)\pi i$ and $\alpha c_0 + c_1 = (2m + 1)\pi i$ hold simultaneously. -/
theorem example_trinomial_pdd_difference_case2_concrete (m : ℤ) :
    let α : ℂ := Complex.I * Complex.sqrt 2
    let c : Fin 2 → ℂ := ![0, (2 * (m : ℂ) + 1) * Complex.I * Real.pi]
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦ (1 / (12 * Complex.sqrt 2)) *
      ((3 - Complex.sqrt 3) * Complex.exp (α * z 0 + z 1 + 1) -
        (3 + Complex.sqrt 3) * Complex.exp (-(α * z 0 + z 1 + 1)))
    let g : (Fin 2 → ℂ) → ℂ := fun z ↦ (1 / (12 * Complex.sqrt 2)) *
      ((3 - Complex.sqrt 3) * Complex.exp (-(α * z 0 + z 1 + 1)) -
        (3 + Complex.sqrt 3) * Complex.exp (α * z 0 + z 1 + 1))
    α ^ 2 = -2 ∧ c 0 + c 1 = (2 * (m : ℂ) + 1) * Complex.I * Real.pi ∧
    α * c 0 + c 1 = (2 * (m : ℂ) + 1) * Complex.I * Real.pi ∧
    Complex.IsTranscendentalEntireOn f ∧ Complex.IsTranscendentalEntireOn g ∧
    Complex.IsFiniteOrderOn f ∧ Complex.IsFiniteOrderOn g ∧
    (¬ ∀ z : Fin 2 → ℂ, f (z + c) = f z) ∧ (¬ ∀ z : Fin 2 → ℂ, g (z + c) = g z) ∧
    (∀ z : Fin 2 → ℂ, ((TauCeti.partialDeriv 0)^[2] f z) ^ 2 +
      2 * 2 * ((TauCeti.partialDeriv 0)^[2] f z) * (g (z + c) - g z) +
      (g (z + c) - g z) ^ 2 = 1) ∧
    (∀ z : Fin 2 → ℂ, ((TauCeti.partialDeriv 0)^[2] g z) ^ 2 +
      2 * 2 * ((TauCeti.partialDeriv 0)^[2] g z) * (f (z + c) - f z) +
      (f (z + c) - f z) ^ 2 = 1) := by
  intro α c f g
  have hα2 : α ^ 2 = -2 := by
    dsimp only [α]; rw [mul_pow, Complex.I_sq, Complex.sq_sqrt 2]; norm_num
  have hαc : α * c 0 + c 1 = (2 * (m : ℂ) + 1) * Complex.I * Real.pi := by simp [c]
  exact ⟨hα2, by simp [c], hαc, example_trinomial_pdd_difference_case2 hα2 m c hαc⟩

end Papers.arxiv_2311_00011
