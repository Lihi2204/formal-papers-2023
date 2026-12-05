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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Characterization of Finite-Order Entire Solutions of Quadratic Trinomial Difference Systems

This module formalizes Theorem `\ref{t1}` and Examples 3.1–3.2 of `arXiv:2311.00011` for the
system of quadratic trinomial difference equations in $\mathbb{C}^n$:
$$
\begin{cases}
f(z)^2 + 2w f(z) g(z + c) + g(z + c)^2 = e^{g_1(z)}, \\
g(z)^2 + 2w g(z) f(z + c) + f(z + c)^2 = e^{g_2(z)}.
\end{cases}
$$

## Main declarations

* `Papers.arxiv_2311_00011.characterization_trinomial_difference_system`:
  complete three-branch classification (Theorem `\ref{t1}`) of finite-order transcendental entire
  solutions $(f, g)$ on $\mathbb{C}^n$ for $w^2 \neq 0, 1$ and arbitrary $c \in \mathbb{C}^n$.
* `Papers.arxiv_2311_00011.example_trinomial_difference_case1`:
  verification of Example 3.1 ($n = 2$, $w = 3$, Case (i)).
* `Papers.arxiv_2311_00011.trinomialA1_two`, `Papers.arxiv_2311_00011.trinomialA2_two`,
  `Papers.arxiv_2311_00011.example_trinomial_difference_case2`,
  `Papers.arxiv_2311_00011.example_trinomial_difference_case2_concrete`,
  `Papers.arxiv_2311_00011.example_trinomial_difference_case2_literal_counterexample`:
  closed-form evaluation of $A_1, A_2$ at $w = 2$, verification of Example 3.2 ($n = 3$, $w = 2$,
  Case (ii)(a)) for $c$-periodic $\Phi, \Psi$, and a concrete counterexample at $z = 0$ for the
  unshifted polynomials in the source statement of Example 3.2.

## Source correspondence

In `main.tex` (`arXiv:2311.00011`):

* Section 3, Theorem `\ref{t1}` (`\eqref{e2.1}`):
  `characterization_trinomial_difference_system`.
* Section 3, Example 3.1: `example_trinomial_difference_case1`.
* Section 3, Example 3.2: `example_trinomial_difference_case2`,
  `example_trinomial_difference_case2_concrete`,
  `example_trinomial_difference_case2_literal_counterexample`.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2311_00011

/-! ### Section 1: Auxiliary Polynomial and Exponential-Sum Lemmas -/

private def IsConstPoly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : Prop := ∃ a : ℂ, P = MvPolynomial.C a

private lemma isConstPoly_neg {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (h : IsConstPoly P) :
    IsConstPoly (-P) := by obtain ⟨a, rfl⟩ := h; exact ⟨-a, by simp⟩

private lemma isConstPoly_add {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ}
    (hP : IsConstPoly P) (hQ : IsConstPoly Q) : IsConstPoly (P + Q) := by
  obtain ⟨a, rfl⟩ := hP; obtain ⟨b, rfl⟩ := hQ; exact ⟨a + b, by simp⟩

private lemma isConstPoly_sub {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ}
    (hP : IsConstPoly P) (hQ : IsConstPoly Q) : IsConstPoly (P - Q) := by
  rw [sub_eq_add_neg]; exact isConstPoly_add hP (isConstPoly_neg hQ)

private lemma not_isConstPoly_symm {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ}
    (h : ¬ IsConstPoly (P - Q)) : ¬ IsConstPoly (Q - P) :=
  fun hQP ↦ h (by simpa using isConstPoly_neg hQP)

private lemma isConstPoly_translate_sub_iff {n : ℕ}
    (P Q : MvPolynomial (Fin n) ℂ) (c : Fin n → ℂ) :
    IsConstPoly (translateMvPolynomial P c - translateMvPolynomial Q c) ↔
      IsConstPoly (P - Q) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, MvPolynomial.funext fun z ↦ ?_⟩
    have hz := congrArg (MvPolynomial.eval (z - c)) ha
    simp only [map_sub, eval_translateMvPolynomial, sub_add_cancel, MvPolynomial.eval_C] at hz ⊢
    exact hz
  · rintro ⟨a, ha⟩
    refine ⟨a, MvPolynomial.funext fun z ↦ ?_⟩
    have hz := congrArg (MvPolynomial.eval (z + c)) ha
    simp only [map_sub, eval_translateMvPolynomial, MvPolynomial.eval_C] at hz ⊢
    exact hz

private lemma isConstPoly_two_mul_iff {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    IsConstPoly (MvPolynomial.C 2 * P) ↔ IsConstPoly P := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a / 2, MvPolynomial.funext fun z ↦ ?_⟩
    have hz := congrArg (MvPolynomial.eval z) ha
    simp only [map_mul, MvPolynomial.eval_C] at hz ⊢
    linear_combination hz / 2
  · rintro ⟨a, rfl⟩
    exact ⟨2 * a, by simp⟩

private def FourTermExpEq {n : ℕ} (α₁ α₂ β₁ β₂ : ℂ)
    (E₁ E₂ E₃ E₄ : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ z : Fin n → ℂ,
    α₁ * Complex.exp (MvPolynomial.eval z E₁) +
      α₂ * Complex.exp (MvPolynomial.eval z E₂) -
      β₁ * Complex.exp (MvPolynomial.eval z E₃) -
      β₂ * Complex.exp (MvPolynomial.eval z E₄) = 0

private lemma fourTermExpEq_swap_rhs {n : ℕ} {α₁ α₂ β₁ β₂ : ℂ}
    {E₁ E₂ E₃ E₄ : MvPolynomial (Fin n) ℂ}
    (heq : FourTermExpEq α₁ α₂ β₁ β₂ E₁ E₂ E₃ E₄) :
    FourTermExpEq α₁ α₂ β₂ β₁ E₁ E₂ E₄ E₃ := fun z ↦ by
  have hz := heq z
  linear_combination hz

private lemma fourTermExpEq_sum_finFour {n : ℕ} {α₁ α₂ β₁ β₂ : ℂ}
    {E₁ E₂ E₃ E₄ : MvPolynomial (Fin n) ℂ}
    (heq : FourTermExpEq α₁ α₂ β₁ β₂ E₁ E₂ E₃ E₄) :
    ∀ z : Fin n → ℂ,
      ∑ i ∈ (Finset.univ : Finset (Fin 4)),
        MvPolynomial.eval z
          (![MvPolynomial.C α₁, MvPolynomial.C α₂,
            MvPolynomial.C (-β₁), MvPolynomial.C (-β₂)] i) *
        Complex.exp (MvPolynomial.eval z (![E₁, E₂, E₃, E₄] i)) = 0 := by
  intro z
  rw [Fin.sum_univ_four]
  change MvPolynomial.eval z (MvPolynomial.C α₁) * Complex.exp (MvPolynomial.eval z E₁) +
      MvPolynomial.eval z (MvPolynomial.C α₂) * Complex.exp (MvPolynomial.eval z E₂) +
      MvPolynomial.eval z (MvPolynomial.C (-β₁)) * Complex.exp (MvPolynomial.eval z E₃) +
      MvPolynomial.eval z (MvPolynomial.C (-β₂)) * Complex.exp (MvPolynomial.eval z E₄) = 0
  simp only [MvPolynomial.eval_C]
  have hz := heq z
  linear_combination hz

private lemma fourTermExpEq_not_mixed_const {n : ℕ} {α₁ α₂ β₁ β₂ : ℂ}
    {E₁ E₂ E₃ E₄ : MvPolynomial (Fin n) ℂ}
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (heq : FourTermExpEq α₁ α₂ β₁ β₂ E₁ E₂ E₃ E₄)
    (h12 : IsConstPoly (E₁ - E₂)) (h34 : ¬ IsConstPoly (E₃ - E₄)) : False := by
  let coeff : Fin 4 → MvPolynomial (Fin n) ℂ :=
    ![MvPolynomial.C α₁, MvPolynomial.C α₂, MvPolynomial.C (-β₁), MvPolynomial.C (-β₂)]
  let expo : Fin 4 → MvPolynomial (Fin n) ℂ := ![E₁, E₂, E₃, E₄]
  have hsum := fourTermExpEq_sum_finFour heq
  have h13_or_23 : IsConstPoly (E₁ - E₃) ∨ IsConstPoly (E₂ - E₃) := by
    by_contra hneither
    push Not at hneither
    have hc2 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      Finset.univ coeff expo hsum (Finset.mem_univ (2 : Fin 4)) ?_
    · change MvPolynomial.C (-β₁) = 0 at hc2
      simp only [MvPolynomial.C_eq_zero, neg_eq_zero] at hc2
      exact hβ₁ hc2
    · intro j _ hj a ha
      fin_cases j
      · exact hneither.1 ⟨a, ha⟩
      · exact hneither.2 ⟨a, ha⟩
      · exact hj rfl
      · exact not_isConstPoly_symm h34 ⟨a, ha⟩
  have h13 : IsConstPoly (E₁ - E₃) := by
    rcases h13_or_23 with h | h
    · exact h
    · simpa [sub_add_sub_cancel] using isConstPoly_add h12 h
  have h23 : IsConstPoly (E₂ - E₃) := by
    rcases h13_or_23 with h | h
    · simpa [sub_add_sub_cancel] using isConstPoly_sub h h12
    · exact h
  have hc3 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
    Finset.univ coeff expo hsum (Finset.mem_univ (3 : Fin 4)) ?_
  · change MvPolynomial.C (-β₂) = 0 at hc3
    simp only [MvPolynomial.C_eq_zero, neg_eq_zero] at hc3
    exact hβ₂ hc3
  · intro j _ hj a ha
    fin_cases j
    · apply h34
      have hsub : E₃ - E₄ = (E₁ - E₄) - (E₁ - E₃) := by ring
      rw [hsub]
      exact isConstPoly_sub ⟨a, ha⟩ h13
    · apply h34
      have hsub : E₃ - E₄ = (E₂ - E₄) - (E₂ - E₃) := by ring
      rw [hsub]
      exact isConstPoly_sub ⟨a, ha⟩ h23
    · exact h34 ⟨a, ha⟩
    · exact hj rfl

private lemma fourTermExpEq_of_first_pair {n : ℕ} {α₁ α₂ β₁ β₂ : ℂ}
    {E₁ E₂ E₃ E₄ : MvPolynomial (Fin n) ℂ}
    (hβ₁ : β₁ ≠ 0)
    (heq : FourTermExpEq α₁ α₂ β₁ β₂ E₁ E₂ E₃ E₄)
    (h34 : ¬ IsConstPoly (E₃ - E₄))
    {ζ₁ : ℂ} (h14 : E₁ - E₄ = MvPolynomial.C ζ₁) :
    ∃ ζ₂ : ℂ,
      α₁ * Complex.exp ζ₁ = β₂ ∧
      E₂ - E₃ = MvPolynomial.C ζ₂ ∧ α₂ * Complex.exp ζ₂ = β₁ := by
  classical
  let coeff : Fin 4 → MvPolynomial (Fin n) ℂ :=
    ![MvPolynomial.C α₁, MvPolynomial.C α₂, MvPolynomial.C (-β₁), MvPolynomial.C (-β₂)]
  let expo : Fin 4 → MvPolynomial (Fin n) ℂ := ![E₁, E₂, E₃, E₄]
  have hsum := fourTermExpEq_sum_finFour heq
  have h13_nc : ¬ IsConstPoly (E₁ - E₃) := by
    intro h13c
    apply h34
    have hsub : E₃ - E₄ = (E₁ - E₄) - (E₁ - E₃) := by ring
    rw [hsub]
    exact isConstPoly_sub ⟨ζ₁, h14⟩ h13c
  have h23_ex : IsConstPoly (E₂ - E₃) := by
    by_contra h23_nc
    have hc2 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      Finset.univ coeff expo hsum (Finset.mem_univ (2 : Fin 4)) ?_
    · change MvPolynomial.C (-β₁) = 0 at hc2
      simp only [MvPolynomial.C_eq_zero, neg_eq_zero] at hc2
      exact hβ₁ hc2
    · intro j _ hj a ha
      fin_cases j
      · exact h13_nc ⟨a, ha⟩
      · exact h23_nc ⟨a, ha⟩
      · exact hj rfl
      · exact not_isConstPoly_symm h34 ⟨a, ha⟩
  obtain ⟨ζ₂, h23⟩ := h23_ex
  have h24_nc : ¬ IsConstPoly (E₂ - E₄) := by
    intro h24c
    apply h34
    have hsub : E₃ - E₄ = (E₂ - E₄) - (E₂ - E₃) := by ring
    rw [hsub]
    exact isConstPoly_sub h24c ⟨ζ₂, h23⟩
  have hgrp3 := MvPolynomial.sum_mul_cexp_const_diff_eq_zero
    Finset.univ coeff expo hsum (Finset.mem_univ (3 : Fin 4)) 0
  have hfilt3 :
      Finset.univ.filter (fun i : Fin 4 ↦ ∃ a : ℂ, expo i - expo 3 = MvPolynomial.C a) =
        ({0, 3} : Finset (Fin 4)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨ζ₁, h14⟩⟩
    · exact ⟨fun h ↦ absurd h h24_nc, fun h ↦ by rcases h with h | h <;> cases h⟩
    · exact ⟨fun h ↦ absurd h h34, fun h ↦ by rcases h with h | h <;> cases h⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨0, by simp [expo]⟩⟩
  rw [hfilt3, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3)] at hgrp3
  change MvPolynomial.eval 0 (MvPolynomial.C α₁) *
      Complex.exp (MvPolynomial.eval 0 E₁ - MvPolynomial.eval 0 E₄) +
      MvPolynomial.eval 0 (MvPolynomial.C (-β₂)) *
      Complex.exp (MvPolynomial.eval 0 E₄ - MvPolynomial.eval 0 E₄) = 0 at hgrp3
  simp only [MvPolynomial.eval_C, sub_self, Complex.exp_zero, mul_one] at hgrp3
  have h14_0 : MvPolynomial.eval 0 E₁ - MvPolynomial.eval 0 E₄ = ζ₁ := by
    simpa using congrArg (MvPolynomial.eval 0) h14
  rw [h14_0] at hgrp3
  have hgrp2 := MvPolynomial.sum_mul_cexp_const_diff_eq_zero
    Finset.univ coeff expo hsum (Finset.mem_univ (2 : Fin 4)) 0
  have hfilt2 :
      Finset.univ.filter (fun i : Fin 4 ↦ ∃ a : ℂ, expo i - expo 2 = MvPolynomial.C a) =
        ({1, 2} : Finset (Fin 4)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i
    · exact ⟨fun h ↦ absurd h h13_nc, fun h ↦ by rcases h with h | h <;> cases h⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨ζ₂, h23⟩⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨0, by simp [expo]⟩⟩
    · exact ⟨fun h ↦ absurd h (not_isConstPoly_symm h34),
        fun h ↦ by rcases h with h | h <;> cases h⟩
  rw [hfilt2, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] at hgrp2
  change MvPolynomial.eval 0 (MvPolynomial.C α₂) *
      Complex.exp (MvPolynomial.eval 0 E₂ - MvPolynomial.eval 0 E₃) +
      MvPolynomial.eval 0 (MvPolynomial.C (-β₁)) *
      Complex.exp (MvPolynomial.eval 0 E₃ - MvPolynomial.eval 0 E₃) = 0 at hgrp2
  simp only [MvPolynomial.eval_C, sub_self, Complex.exp_zero, mul_one] at hgrp2
  have h23_0 : MvPolynomial.eval 0 E₂ - MvPolynomial.eval 0 E₃ = ζ₂ := by
    simpa using congrArg (MvPolynomial.eval 0) h23
  rw [h23_0] at hgrp2
  exact ⟨ζ₂, by linear_combination hgrp3, h23, by linear_combination hgrp2⟩

private lemma fourTermExpEq_pair_cases {n : ℕ} {α₁ α₂ β₁ β₂ : ℂ}
    {E₁ E₂ E₃ E₄ : MvPolynomial (Fin n) ℂ}
    (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (heq : FourTermExpEq α₁ α₂ β₁ β₂ E₁ E₂ E₃ E₄)
    (h12 : ¬ IsConstPoly (E₁ - E₂)) (h34 : ¬ IsConstPoly (E₃ - E₄)) :
    (∃ ζ₁ ζ₂ : ℂ,
      E₁ - E₄ = MvPolynomial.C ζ₁ ∧ α₁ * Complex.exp ζ₁ = β₂ ∧
      E₂ - E₃ = MvPolynomial.C ζ₂ ∧ α₂ * Complex.exp ζ₂ = β₁) ∨
    (∃ ζ₁ ζ₂ : ℂ,
      E₁ - E₃ = MvPolynomial.C ζ₁ ∧ α₁ * Complex.exp ζ₁ = β₁ ∧
      E₂ - E₄ = MvPolynomial.C ζ₂ ∧ α₂ * Complex.exp ζ₂ = β₂) := by
  let coeff : Fin 4 → MvPolynomial (Fin n) ℂ :=
    ![MvPolynomial.C α₁, MvPolynomial.C α₂, MvPolynomial.C (-β₁), MvPolynomial.C (-β₂)]
  let expo : Fin 4 → MvPolynomial (Fin n) ℂ := ![E₁, E₂, E₃, E₄]
  have hsum := fourTermExpEq_sum_finFour heq
  have h14_or_13 : IsConstPoly (E₁ - E₄) ∨ IsConstPoly (E₁ - E₃) := by
    by_contra hneither
    push Not at hneither
    have hc0 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      Finset.univ coeff expo hsum (Finset.mem_univ (0 : Fin 4)) ?_
    · simp only [coeff, Matrix.cons_val_zero, MvPolynomial.C_eq_zero] at hc0
      exact hα₁ hc0
    · intro j _ hj a ha
      fin_cases j
      · exact hj rfl
      · exact not_isConstPoly_symm h12 ⟨a, ha⟩
      · exact not_isConstPoly_symm hneither.2 ⟨a, ha⟩
      · exact not_isConstPoly_symm hneither.1 ⟨a, ha⟩
  rcases h14_or_13 with ⟨ζ₁, h14⟩ | ⟨ζ₁, h13⟩
  · obtain ⟨ζ₂, he14, h23, he23⟩ := fourTermExpEq_of_first_pair hβ₁ heq h34 h14
    exact Or.inl ⟨ζ₁, ζ₂, h14, he14, h23, he23⟩
  · obtain ⟨ζ₂, he13, h24, he24⟩ := fourTermExpEq_of_first_pair hβ₂
      (fourTermExpEq_swap_rhs heq) (not_isConstPoly_symm h34) h13
    exact Or.inr ⟨ζ₁, ζ₂, h13, he13, h24, he24⟩

private lemma exists_linear_periodic_pair_of_two_step {n : ℕ}
    (γ₁ γ₂ : MvPolynomial (Fin n) ℂ) (c : Fin n → ℂ) {ζ₁ ζ₂ : ℂ}
    (h12 : translateMvPolynomial γ₁ c - γ₂ = MvPolynomial.C ζ₁)
    (h21 : translateMvPolynomial γ₂ c - γ₁ = MvPolynomial.C ζ₂) :
    ∃ (a : Fin n → ℂ) (Φ : MvPolynomial (Fin n) ℂ) (d₁ d₂ : ℂ),
      IsShiftPeriodicPoly c Φ ∧
      (∀ z : Fin n → ℂ,
        MvPolynomial.eval z γ₁ = (∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ + d₁) ∧
      (∀ z : Fin n → ℂ,
        MvPolynomial.eval z γ₂ = (∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ + d₂) ∧
      ζ₁ = (∑ j : Fin n, a j * c j) + d₁ - d₂ ∧
      ζ₂ = (∑ j : Fin n, a j * c j) + d₂ - d₁ := by
  have hshift : ∀ z : Fin n → ℂ,
      MvPolynomial.eval (z + ((2 : ℕ) : ℂ) • c) γ₁ - MvPolynomial.eval z γ₁ = ζ₁ + ζ₂ := by
    intro z
    have h1 := congrArg (MvPolynomial.eval (z + c)) h12
    have h2 := congrArg (MvPolynomial.eval z) h21
    simp only [map_sub, eval_translateMvPolynomial, MvPolynomial.eval_C] at h1 h2
    have h2c : z + ((2 : ℕ) : ℂ) • c = z + c + c := by ext i; simp [two_mul, add_assoc]
    rw [h2c]
    linear_combination h1 + h2
  obtain ⟨a, Φ, hΦ_per, hγ₁⟩ :=
    exists_linear_add_periodic_of_shift_sub_eq_const_any γ₁ c (by omega : 1 ≤ 2) hshift
  let d₁ : ℂ := 0
  let d₂ : ℂ := (∑ j : Fin n, a j * c j) - ζ₁
  have hγ₂ : ∀ z : Fin n → ℂ,
      MvPolynomial.eval z γ₂ = (∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ + d₂ := by
    intro z
    have h1 := congrArg (MvPolynomial.eval z) h12
    simp only [map_sub, eval_translateMvPolynomial, MvPolynomial.eval_C, hγ₁ (z + c),
      Pi.add_apply, mul_add, Finset.sum_add_distrib, hΦ_per z] at h1
    dsimp only [d₂]
    linear_combination -h1
  have hζ₂ : ζ₂ = (∑ j : Fin n, a j * c j) + d₂ - d₁ := by
    have h2 := congrArg (MvPolynomial.eval 0) h21
    simp only [map_sub, eval_translateMvPolynomial, zero_add, MvPolynomial.eval_C, hγ₂ c,
      hγ₁ 0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h2
    rw [show MvPolynomial.eval c Φ = MvPolynomial.eval 0 Φ from by
      simpa [zero_add] using hΦ_per 0] at h2
    dsimp only [d₁, d₂] at h2 ⊢
    linear_combination -h2
  refine ⟨a, Φ, d₁, d₂, hΦ_per, fun z ↦ by simp [d₁, hγ₁ z], hγ₂, ?_, hζ₂⟩
  dsimp only [d₁, d₂]
  ring

private lemma exp_sum_and_diff_cases {S D r : ℂ} (hr : r ≠ 0)
    (he1 : Complex.exp S * Complex.exp D = r)
    (he2 : Complex.exp S * Complex.exp (-D) = r) :
    (Complex.exp S = r ∧ Complex.exp D = 1) ∨
      (Complex.exp S = -r ∧ Complex.exp D = -1) := by
  have hsq : Complex.exp S ^ 2 = r ^ 2 := by
    have hmul := congrArg₂ (· * ·) he1 he2
    have hD : Complex.exp D * Complex.exp (-D) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc Complex.exp S ^ 2
        = (Complex.exp S * Complex.exp S) * (Complex.exp D * Complex.exp (-D)) := by
          rw [hD, mul_one]; ring
      _ = (Complex.exp S * Complex.exp D) * (Complex.exp S * Complex.exp (-D)) := by ring
      _ = r * r := hmul
      _ = r ^ 2 := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · left
    refine ⟨hpos, ?_⟩
    rw [hpos] at he1
    exact mul_left_cancel₀ hr (he1.trans (mul_one _).symm)
  · right
    refine ⟨hneg, ?_⟩
    rw [hneg] at he1
    have hneg' : (-r) * Complex.exp D = (-r) * (-1) := by linear_combination he1
    exact mul_left_cancel₀ (neg_ne_zero.mpr hr) hneg'

/-! ### Section 2: Main Characterization Theorem (Theorem `\ref{t1}`) -/

/-- **Characterization of finite-order transcendental entire solutions of the quadratic trinomial
difference system** (Theorem `\ref{t1}` of `arXiv:2311.00011`): for $c \in \mathbb{C}^n$,
$w \in \mathbb{C}$ with $w^2 \neq 0, 1$, and polynomials $g_1, g_2 \in \mathbb{C}[z_1, \dots, z_n]$,
every pair $(f, g)$ of finite-order transcendental entire solutions of
$$f(z)^2 + 2w f(z) g(z + c) + g(z + c)^2 = e^{g_1(z)}, \qquad
g(z)^2 + 2w g(z) f(z + c) + f(z + c)^2 = e^{g_2(z)}$$
belongs to one of the three families (i), (ii)(a)–(d), or (iii)(a)–(d). -/
theorem characterization_trinomial_difference_system
    {n : ℕ} (c : Fin n → ℂ) {w : ℂ} (hw : w ^ 2 ≠ 0 ∧ w ^ 2 ≠ 1)
    (g₁ g₂ : MvPolynomial (Fin n) ℂ) {f g : (Fin n → ℂ) → ℂ}
    (hf_trans : Complex.IsTranscendentalEntireOn f)
    (hg_trans : Complex.IsTranscendentalEntireOn g)
    (hf_ord : Complex.IsFiniteOrderOn f)
    (hg_ord : Complex.IsFiniteOrderOn g)
    (heq₁ : ∀ z : Fin n → ℂ,
      f z ^ 2 + 2 * w * f z * g (z + c) + g (z + c) ^ 2 =
        Complex.exp (MvPolynomial.eval z g₁))
    (heq₂ : ∀ z : Fin n → ℂ,
      g z ^ 2 + 2 * w * g z * f (z + c) + f (z + c) ^ 2 =
        Complex.exp (MvPolynomial.eval z g₂)) :
    (∃ (a : Fin n → ℂ) (Φ : MvPolynomial (Fin n) ℂ) (d₁ d₂ ξ₁ ξ₂ : ℂ),
      IsShiftPeriodicPoly c Φ ∧ ξ₁ ≠ 0 ∧ ξ₂ ≠ 0 ∧
      (∀ z : Fin n → ℂ,
        MvPolynomial.eval z g₁ = (∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ + d₁) ∧
      (∀ z : Fin n → ℂ,
        MvPolynomial.eval z g₂ = (∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ + d₂) ∧
      (∀ z : Fin n → ℂ,
        f z = (trinomialA1 w * ξ₁ + trinomialA2 w * ξ₁⁻¹) / Complex.sqrt 2 *
          Complex.exp (((∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ + d₁) / 2)) ∧
      (∀ z : Fin n → ℂ,
        g z = (trinomialA1 w * ξ₂ + trinomialA2 w * ξ₂⁻¹) / Complex.sqrt 2 *
          Complex.exp (((∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ + d₂) / 2)) ∧
      Complex.exp (∑ j : Fin n, a j * c j) =
        ((trinomialA2 w * ξ₂ + trinomialA1 w * ξ₂⁻¹) *
          (trinomialA2 w * ξ₁ + trinomialA1 w * ξ₁⁻¹)) /
        ((trinomialA1 w * ξ₁ + trinomialA2 w * ξ₁⁻¹) *
          (trinomialA1 w * ξ₂ + trinomialA2 w * ξ₂⁻¹)) ∧
      Complex.exp (d₁ - d₂) =
        ((trinomialA2 w * ξ₂ + trinomialA1 w * ξ₂⁻¹) *
          (trinomialA1 w * ξ₂ + trinomialA2 w * ξ₂⁻¹)) /
        ((trinomialA1 w * ξ₁ + trinomialA2 w * ξ₁⁻¹) *
          (trinomialA2 w * ξ₁ + trinomialA1 w * ξ₁⁻¹))) ∨
    (∃ (a b : Fin n → ℂ) (Φ Ψ : MvPolynomial (Fin n) ℂ) (d₁ d₂ d₃ d₄ : ℂ),
      IsShiftPeriodicPoly c Φ ∧ IsShiftPeriodicPoly c Ψ ∧
      (∃ z : Fin n → ℂ,
        (∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ ≠
          (∑ j : Fin n, b j * z j) + MvPolynomial.eval z Ψ) ∧
      (∀ z : Fin n → ℂ,
        MvPolynomial.eval z g₁ =
          (∑ j : Fin n, a j * z j) + (∑ j : Fin n, b j * z j) +
            MvPolynomial.eval z Φ + MvPolynomial.eval z Ψ + d₁ + d₃) ∧
      (∀ z : Fin n → ℂ,
        MvPolynomial.eval z g₂ =
          (∑ j : Fin n, a j * z j) + (∑ j : Fin n, b j * z j) +
            MvPolynomial.eval z Φ + MvPolynomial.eval z Ψ + d₂ + d₄) ∧
      (∀ z : Fin n → ℂ,
        f z = (trinomialA1 w *
            Complex.exp ((∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ + d₁) +
          trinomialA2 w *
            Complex.exp ((∑ j : Fin n, b j * z j) + MvPolynomial.eval z Ψ + d₃)) /
          Complex.sqrt 2) ∧
      (∀ z : Fin n → ℂ,
        g z = (trinomialA1 w *
            Complex.exp ((∑ j : Fin n, b j * z j) + MvPolynomial.eval z Ψ + d₄) +
          trinomialA2 w *
            Complex.exp ((∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ + d₂)) /
          Complex.sqrt 2) ∧
      ((Complex.exp (∑ j : Fin n, a j * c j) = 1 ∧
          Complex.exp (∑ j : Fin n, b j * c j) = 1 ∧
          Complex.exp (d₁ - d₂) = 1 ∧ Complex.exp (d₃ - d₄) = 1) ∨
        (Complex.exp (∑ j : Fin n, a j * c j) = 1 ∧
          Complex.exp (∑ j : Fin n, b j * c j) = -1 ∧
          Complex.exp (d₁ - d₂) = 1 ∧ Complex.exp (d₃ - d₄) = -1) ∨
        (Complex.exp (∑ j : Fin n, a j * c j) = -1 ∧
          Complex.exp (∑ j : Fin n, b j * c j) = 1 ∧
          Complex.exp (d₁ - d₂) = -1 ∧ Complex.exp (d₃ - d₄) = 1) ∨
        (Complex.exp (∑ j : Fin n, a j * c j) = -1 ∧
          Complex.exp (∑ j : Fin n, b j * c j) = -1 ∧
          Complex.exp (d₁ - d₂) = -1 ∧ Complex.exp (d₃ - d₄) = -1))) ∨
    (∃ (a b : Fin n → ℂ) (Φ Ψ : MvPolynomial (Fin n) ℂ) (d₁ d₂ d₃ d₄ : ℂ),
      IsShiftPeriodicPoly c Φ ∧ IsShiftPeriodicPoly c Ψ ∧
      (∃ z : Fin n → ℂ,
        (∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ ≠
          (∑ j : Fin n, b j * z j) + MvPolynomial.eval z Ψ) ∧
      (∀ z : Fin n → ℂ,
        MvPolynomial.eval z g₁ =
          (∑ j : Fin n, a j * z j) + (∑ j : Fin n, b j * z j) +
            MvPolynomial.eval z Φ + MvPolynomial.eval z Ψ + d₁ + d₃) ∧
      (∀ z : Fin n → ℂ,
        MvPolynomial.eval z g₂ =
          (∑ j : Fin n, a j * z j) + (∑ j : Fin n, b j * z j) +
            MvPolynomial.eval z Φ + MvPolynomial.eval z Ψ + d₂ + d₄) ∧
      (∀ z : Fin n → ℂ,
        f z = (trinomialA1 w *
            Complex.exp ((∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ + d₁) +
          trinomialA2 w *
            Complex.exp ((∑ j : Fin n, b j * z j) + MvPolynomial.eval z Ψ + d₃)) /
          Complex.sqrt 2) ∧
      (∀ z : Fin n → ℂ,
        g z = (trinomialA1 w *
            Complex.exp ((∑ j : Fin n, a j * z j) + MvPolynomial.eval z Φ + d₂) +
          trinomialA2 w *
            Complex.exp ((∑ j : Fin n, b j * z j) + MvPolynomial.eval z Ψ + d₄)) /
          Complex.sqrt 2) ∧
      ((Complex.exp (∑ j : Fin n, a j * c j) = trinomialA2 w / trinomialA1 w ∧
          Complex.exp (∑ j : Fin n, b j * c j) = trinomialA1 w / trinomialA2 w ∧
          Complex.exp (d₁ - d₂) = 1 ∧ Complex.exp (d₃ - d₄) = 1) ∨
        (Complex.exp (∑ j : Fin n, a j * c j) = trinomialA2 w / trinomialA1 w ∧
          Complex.exp (∑ j : Fin n, b j * c j) = -(trinomialA1 w / trinomialA2 w) ∧
          Complex.exp (d₁ - d₂) = 1 ∧ Complex.exp (d₃ - d₄) = -1) ∨
        (Complex.exp (∑ j : Fin n, a j * c j) = -(trinomialA2 w / trinomialA1 w) ∧
          Complex.exp (∑ j : Fin n, b j * c j) = trinomialA1 w / trinomialA2 w ∧
          Complex.exp (d₁ - d₂) = -1 ∧ Complex.exp (d₃ - d₄) = 1) ∨
        (Complex.exp (∑ j : Fin n, a j * c j) = -(trinomialA2 w / trinomialA1 w) ∧
          Complex.exp (∑ j : Fin n, b j * c j) = -(trinomialA1 w / trinomialA2 w) ∧
          Complex.exp (d₁ - d₂) = -1 ∧ Complex.exp (d₃ - d₄) = -1))) := by
  have hw1 : w ^ 2 ≠ 1 := hw.2
  have hA₁ : trinomialA1 w ≠ 0 := trinomialA1_ne_zero hw1
  have hA₂ : trinomialA2 w ≠ 0 := trinomialA2_ne_zero hw1
  have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
  have h2ne : Complex.sqrt 2 ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq2
    norm_num at hsq2
  obtain ⟨p₁, hp₁⟩ := trinomial_factorization_mvPolynomial hw1
    hf_trans.differentiable (hg_trans.differentiable.comp (differentiable_id.add_const c))
    hf_ord (hg_ord.comp_add c) g₁ heq₁
  obtain ⟨p₂, hp₂⟩ := trinomial_factorization_mvPolynomial hw1
    hg_trans.differentiable (hf_trans.differentiable.comp (differentiable_id.add_const c))
    hg_ord (hf_ord.comp_add c) g₂ heq₂
  let halfG₁ : MvPolynomial (Fin n) ℂ := MvPolynomial.C (1 / 2 : ℂ) * g₁
  let halfG₂ : MvPolynomial (Fin n) ℂ := MvPolynomial.C (1 / 2 : ℂ) * g₂
  let γ₁ : MvPolynomial (Fin n) ℂ := p₁ + halfG₁
  let γ₂ : MvPolynomial (Fin n) ℂ := -p₁ + halfG₁
  let γ₃ : MvPolynomial (Fin n) ℂ := p₂ + halfG₂
  let γ₄ : MvPolynomial (Fin n) ℂ := -p₂ + halfG₂
  have hγ₁_eval : ∀ z,
      MvPolynomial.eval z γ₁ = MvPolynomial.eval z p₁ + MvPolynomial.eval z g₁ / 2 :=
    fun z ↦ by simp [γ₁, halfG₁, div_eq_mul_inv, mul_comm]
  have hγ₂_eval : ∀ z,
      MvPolynomial.eval z γ₂ = -MvPolynomial.eval z p₁ + MvPolynomial.eval z g₁ / 2 :=
    fun z ↦ by simp [γ₂, halfG₁, div_eq_mul_inv, mul_comm]
  have hγ₃_eval : ∀ z,
      MvPolynomial.eval z γ₃ = MvPolynomial.eval z p₂ + MvPolynomial.eval z g₂ / 2 :=
    fun z ↦ by simp [γ₃, halfG₂, div_eq_mul_inv, mul_comm]
  have hγ₄_eval : ∀ z,
      MvPolynomial.eval z γ₄ = -MvPolynomial.eval z p₂ + MvPolynomial.eval z g₂ / 2 :=
    fun z ↦ by simp [γ₄, halfG₂, div_eq_mul_inv, mul_comm]
  have hγ₁₂_sum : γ₁ + γ₂ = g₁ := MvPolynomial.funext fun z ↦ by
    simp only [map_add, hγ₁_eval z, hγ₂_eval z]; ring
  have hγ₃₄_sum : γ₃ + γ₄ = g₂ := MvPolynomial.funext fun z ↦ by
    simp only [map_add, hγ₃_eval z, hγ₄_eval z]; ring
  have hγ₁₂_diff : γ₁ - γ₂ = MvPolynomial.C 2 * p₁ := MvPolynomial.funext fun z ↦ by
    simp only [map_sub, map_mul, MvPolynomial.eval_C, hγ₁_eval z, hγ₂_eval z]; ring
  have hγ₃₄_diff : γ₃ - γ₄ = MvPolynomial.C 2 * p₂ := MvPolynomial.funext fun z ↦ by
    simp only [map_sub, map_mul, MvPolynomial.eval_C, hγ₃_eval z, hγ₄_eval z]; ring
  have hf_rep : ∀ z : Fin n → ℂ,
      f z = (trinomialA1 w * Complex.exp (MvPolynomial.eval z γ₁) +
        trinomialA2 w * Complex.exp (MvPolynomial.eval z γ₂)) / Complex.sqrt 2 := fun z ↦ by
    rw [(hp₁ z).1, hγ₁_eval z, hγ₂_eval z]
  have hgc_rep : ∀ z : Fin n → ℂ,
      g (z + c) = (trinomialA2 w * Complex.exp (MvPolynomial.eval z γ₁) +
        trinomialA1 w * Complex.exp (MvPolynomial.eval z γ₂)) / Complex.sqrt 2 := fun z ↦
    (hp₁ z).2.trans (by rw [hγ₁_eval z, hγ₂_eval z])
  have hg_rep : ∀ z : Fin n → ℂ,
      g z = (trinomialA1 w * Complex.exp (MvPolynomial.eval z γ₃) +
        trinomialA2 w * Complex.exp (MvPolynomial.eval z γ₄)) / Complex.sqrt 2 := fun z ↦ by
    rw [(hp₂ z).1, hγ₃_eval z, hγ₄_eval z]
  have hfc_rep : ∀ z : Fin n → ℂ,
      f (z + c) = (trinomialA2 w * Complex.exp (MvPolynomial.eval z γ₃) +
        trinomialA1 w * Complex.exp (MvPolynomial.eval z γ₄)) / Complex.sqrt 2 := fun z ↦
    (hp₂ z).2.trans (by rw [hγ₃_eval z, hγ₄_eval z])
  have heqA : FourTermExpEq (trinomialA1 w) (trinomialA2 w) (trinomialA2 w) (trinomialA1 w)
      (translateMvPolynomial γ₁ c) (translateMvPolynomial γ₂ c) γ₃ γ₄ := by
    intro z
    have h := (hf_rep (z + c)).symm.trans (hfc_rep z)
    have hmul := congrArg (· * Complex.sqrt 2) h
    rw [div_mul_cancel₀ _ h2ne, div_mul_cancel₀ _ h2ne] at hmul
    simp only [eval_translateMvPolynomial]
    linear_combination hmul
  have heqB : FourTermExpEq (trinomialA1 w) (trinomialA2 w) (trinomialA2 w) (trinomialA1 w)
      (translateMvPolynomial γ₃ c) (translateMvPolynomial γ₄ c) γ₁ γ₂ := by
    intro z
    have h := (hg_rep (z + c)).symm.trans (hgc_rep z)
    have hmul := congrArg (· * Complex.sqrt 2) h
    rw [div_mul_cancel₀ _ h2ne, div_mul_cancel₀ _ h2ne] at hmul
    simp only [eval_translateMvPolynomial]
    linear_combination hmul
  by_cases h12_const : IsConstPoly (γ₁ - γ₂)
  · by_cases h34_const : IsConstPoly (γ₃ - γ₄)
    · -- Case 1: both γ₁ - γ₂ and γ₃ - γ₄ are constants
      left
      rw [hγ₁₂_diff, isConstPoly_two_mul_iff] at h12_const
      rw [hγ₃₄_diff, isConstPoly_two_mul_iff] at h34_const
      obtain ⟨α₁, rfl⟩ := h12_const
      obtain ⟨α₂, rfl⟩ := h34_const
      let ξ₁ : ℂ := Complex.exp α₁
      let ξ₂ : ℂ := Complex.exp α₂
      have hξ₁ : ξ₁ ≠ 0 := Complex.exp_ne_zero α₁
      have hξ₂ : ξ₂ ≠ 0 := Complex.exp_ne_zero α₂
      let K₁ : ℂ := trinomialA1 w * ξ₁ + trinomialA2 w * ξ₁⁻¹
      let K₂ : ℂ := trinomialA2 w * ξ₁ + trinomialA1 w * ξ₁⁻¹
      let K₃ : ℂ := trinomialA1 w * ξ₂ + trinomialA2 w * ξ₂⁻¹
      let K₄ : ℂ := trinomialA2 w * ξ₂ + trinomialA1 w * ξ₂⁻¹
      have hf_form : ∀ z : Fin n → ℂ,
          f z = K₁ / Complex.sqrt 2 * Complex.exp (MvPolynomial.eval z g₁ / 2) := fun z ↦ by
        rw [(hp₁ z).1]
        simp only [MvPolynomial.eval_C, Complex.exp_add, Complex.exp_neg, ξ₁, K₁]
        ring
      have hgc_form : ∀ z : Fin n → ℂ,
          g (z + c) = K₂ / Complex.sqrt 2 * Complex.exp (MvPolynomial.eval z g₁ / 2) := fun z ↦
        (hp₁ z).2.trans (by
          simp only [MvPolynomial.eval_C, Complex.exp_add, Complex.exp_neg, ξ₁, K₂]; ring)
      have hg_form : ∀ z : Fin n → ℂ,
          g z = K₃ / Complex.sqrt 2 * Complex.exp (MvPolynomial.eval z g₂ / 2) := fun z ↦ by
        rw [(hp₂ z).1]
        simp only [MvPolynomial.eval_C, Complex.exp_add, Complex.exp_neg, ξ₂, K₃]
        ring
      have hfc_form : ∀ z : Fin n → ℂ,
          f (z + c) = K₄ / Complex.sqrt 2 * Complex.exp (MvPolynomial.eval z g₂ / 2) := fun z ↦
        (hp₂ z).2.trans (by
          simp only [MvPolynomial.eval_C, Complex.exp_add, Complex.exp_neg, ξ₂, K₄]; ring)
      have hK₁ : K₁ ≠ 0 := fun h0 ↦ hf_trans.ne_mvPolynomial_eval 0
        (funext fun z ↦ by simp [hf_form z, h0])
      have hK₂ : K₂ ≠ 0 := fun h0 ↦ hg_trans.ne_mvPolynomial_eval 0
        (funext fun z ↦ by simpa [h0] using hgc_form (z - c))
      have hK₃ : K₃ ≠ 0 := fun h0 ↦ hg_trans.ne_mvPolynomial_eval 0
        (funext fun z ↦ by simp [hg_form z, h0])
      have hK₄ : K₄ ≠ 0 := fun h0 ↦ hf_trans.ne_mvPolynomial_eval 0
        (funext fun z ↦ by simpa [h0] using hfc_form (z - c))
      have hratio1 : ∀ z : Fin n → ℂ,
          Complex.exp (MvPolynomial.eval z (translateMvPolynomial halfG₁ c - halfG₂)) =
            K₄ / K₁ := fun z ↦ by
        have h := (hf_form (z + c)).symm.trans (hfc_form z)
        have h1' : K₁ * Complex.exp (MvPolynomial.eval (z + c) g₁ / 2) =
            K₄ * Complex.exp (MvPolynomial.eval z g₂ / 2) := by
          have hmul := congrArg (· * Complex.sqrt 2) h
          calc K₁ * Complex.exp (MvPolynomial.eval (z + c) g₁ / 2)
              = K₁ / Complex.sqrt 2 * Complex.exp (MvPolynomial.eval (z + c) g₁ / 2) *
                  Complex.sqrt 2 := by field_simp [h2ne]
            _ = K₄ / Complex.sqrt 2 * Complex.exp (MvPolynomial.eval z g₂ / 2) *
                  Complex.sqrt 2 := hmul
            _ = K₄ * Complex.exp (MvPolynomial.eval z g₂ / 2) := by field_simp [h2ne]
        simp only [map_sub, eval_translateMvPolynomial, halfG₁, halfG₂, map_mul,
          MvPolynomial.eval_C, Complex.exp_sub]
        have hmul1 : (1 / 2 : ℂ) * MvPolynomial.eval (z + c) g₁ =
            MvPolynomial.eval (z + c) g₁ / 2 := by ring
        have hmul2 : (1 / 2 : ℂ) * MvPolynomial.eval z g₂ =
            MvPolynomial.eval z g₂ / 2 := by ring
        rw [hmul1, hmul2, div_eq_div_iff (Complex.exp_ne_zero _) hK₁]
        linear_combination h1'
      have hratio2 : ∀ z : Fin n → ℂ,
          Complex.exp (MvPolynomial.eval z (translateMvPolynomial halfG₂ c - halfG₁)) =
            K₂ / K₃ := fun z ↦ by
        have h := (hg_form (z + c)).symm.trans (hgc_form z)
        have h2' : K₃ * Complex.exp (MvPolynomial.eval (z + c) g₂ / 2) =
            K₂ * Complex.exp (MvPolynomial.eval z g₁ / 2) := by
          have hmul := congrArg (· * Complex.sqrt 2) h
          calc K₃ * Complex.exp (MvPolynomial.eval (z + c) g₂ / 2)
              = K₃ / Complex.sqrt 2 * Complex.exp (MvPolynomial.eval (z + c) g₂ / 2) *
                  Complex.sqrt 2 := by field_simp [h2ne]
            _ = K₂ / Complex.sqrt 2 * Complex.exp (MvPolynomial.eval z g₁ / 2) *
                  Complex.sqrt 2 := hmul
            _ = K₂ * Complex.exp (MvPolynomial.eval z g₁ / 2) := by field_simp [h2ne]
        simp only [map_sub, eval_translateMvPolynomial, halfG₁, halfG₂, map_mul,
          MvPolynomial.eval_C, Complex.exp_sub]
        have hmul1 : (1 / 2 : ℂ) * MvPolynomial.eval (z + c) g₂ =
            MvPolynomial.eval (z + c) g₂ / 2 := by ring
        have hmul2 : (1 / 2 : ℂ) * MvPolynomial.eval z g₁ =
            MvPolynomial.eval z g₁ / 2 := by ring
        rw [hmul1, hmul2, div_eq_div_iff (Complex.exp_ne_zero _) hK₃]
        linear_combination h2'
      obtain ⟨η₁, hη₁_eq, hη₁_exp⟩ := mvPolynomial_eq_C_of_cexp_eq_const
        (translateMvPolynomial halfG₁ c - halfG₂) (K₄ / K₁) hratio1
      obtain ⟨η₂, hη₂_eq, hη₂_exp⟩ := mvPolynomial_eq_C_of_cexp_eq_const
        (translateMvPolynomial halfG₂ c - halfG₁) (K₂ / K₃) hratio2
      obtain ⟨a, Φ, d₁, d₂, hΦ_per, hhalf₁, hhalf₂, hζ₁, hζ₂⟩ :=
        exists_linear_periodic_pair_of_two_step halfG₁ halfG₂ c hη₁_eq hη₂_eq
      have hg₁_z : ∀ z : Fin n → ℂ, MvPolynomial.eval z g₁ =
          2 * ∑ i : Fin n, a i * z i + 2 * MvPolynomial.eval z Φ + 2 * d₁ := fun z ↦ by
        have h := hhalf₁ z
        simp only [halfG₁, map_mul, MvPolynomial.eval_C] at h
        linear_combination 2 * h
      have hg₂_z : ∀ z : Fin n → ℂ, MvPolynomial.eval z g₂ =
          2 * ∑ i : Fin n, a i * z i + 2 * MvPolynomial.eval z Φ + 2 * d₂ := fun z ↦ by
        have h := hhalf₂ z
        simp only [halfG₂, map_mul, MvPolynomial.eval_C] at h
        linear_combination 2 * h
      refine ⟨fun j ↦ 2 * a j, MvPolynomial.C 2 * Φ, 2 * d₁, 2 * d₂, ξ₁, ξ₂,
        fun z ↦ by simp only [map_mul, MvPolynomial.eval_C, hΦ_per z], hξ₁, hξ₂,
        fun z ↦ by simp only [map_mul, MvPolynomial.eval_C, mul_assoc, ← Finset.mul_sum, hg₁_z z],
        fun z ↦ by simp only [map_mul, MvPolynomial.eval_C, mul_assoc, ← Finset.mul_sum, hg₂_z z],
        fun z ↦ by
          simp only [map_mul, MvPolynomial.eval_C, mul_assoc, ← Finset.mul_sum,
            ← hg₁_z z, hf_form z, K₁],
        fun z ↦ by
          simp only [map_mul, MvPolynomial.eval_C, mul_assoc, ← Finset.mul_sum,
            ← hg₂_z z, hg_form z, K₃],
        ?_, ?_⟩
      · have hsum_c : (∑ j : Fin n, 2 * a j * c j) = η₁ + η₂ := by
          simp only [mul_assoc, ← Finset.mul_sum]
          linear_combination -(hζ₁ + hζ₂)
        rw [hsum_c, Complex.exp_add, hη₁_exp, hη₂_exp]
        dsimp only [K₁, K₂, K₃, K₄]
        field_simp [hK₁, hK₃]
      · have hdiff_d : 2 * d₁ - 2 * d₂ = η₁ - η₂ := by linear_combination -hζ₁ + hζ₂
        rw [hdiff_d, Complex.exp_sub, hη₁_exp, hη₂_exp]
        dsimp only [K₁, K₂, K₃, K₄]
        field_simp [hK₁, hK₂, hK₃]
    · -- Case 4: γ₁ - γ₂ is constant, γ₃ - γ₄ is non-constant -> contradiction via EqA
      exfalso
      exact fourTermExpEq_not_mixed_const hA₂ hA₁ heqA
        ((isConstPoly_translate_sub_iff γ₁ γ₂ c).mpr h12_const) h34_const
  · by_cases h34_const : IsConstPoly (γ₃ - γ₄)
    · -- Case 3: γ₁ - γ₂ is non-constant, γ₃ - γ₄ is constant -> contradiction via EqB
      exfalso
      exact fourTermExpEq_not_mixed_const hA₂ hA₁ heqB
        ((isConstPoly_translate_sub_iff γ₃ γ₄ c).mpr h34_const) h12_const
    · -- Case 2: both γ₁ - γ₂ and γ₃ - γ₄ are non-constant
      have h12_tr_nc :
          ¬ IsConstPoly (translateMvPolynomial γ₁ c - translateMvPolynomial γ₂ c) :=
        fun h ↦ h12_const ((isConstPoly_translate_sub_iff γ₁ γ₂ c).mp h)
      have h34_tr_nc :
          ¬ IsConstPoly (translateMvPolynomial γ₃ c - translateMvPolynomial γ₄ c) :=
        fun h ↦ h34_const ((isConstPoly_translate_sub_iff γ₃ γ₄ c).mp h)
      have hcross_contra : ∀ {U V : MvPolynomial (Fin n) ℂ} {k₁ k₂ k₃ k₄ : ℂ},
          translateMvPolynomial γ₁ c - U = MvPolynomial.C k₁ →
          translateMvPolynomial U c - γ₂ = MvPolynomial.C k₂ →
          translateMvPolynomial γ₂ c - V = MvPolynomial.C k₃ →
          translateMvPolynomial V c - γ₁ = MvPolynomial.C k₄ → False := by
        intro U V k₁ k₂ k₃ k₄ e1 e2 e3 e4
        apply h12_const
        refine MvPolynomial.eq_C_of_shift_add_eq_const (γ₁ - γ₂) c (by omega : 1 ≤ 2)
          (η := (k₁ + k₂) - (k₃ + k₄)) fun z ↦ ?_
        have h1 := congrArg (MvPolynomial.eval (z + c)) e1
        have h2 := congrArg (MvPolynomial.eval z) e2
        have h3 := congrArg (MvPolynomial.eval (z + c)) e3
        have h4 := congrArg (MvPolynomial.eval z) e4
        simp only [map_sub, eval_translateMvPolynomial, MvPolynomial.eval_C] at h1 h2 h3 h4 ⊢
        have h2c : z + ((2 : ℕ) : ℂ) • c = z + c + c := by ext i; simp [two_mul, add_assoc]
        rw [h2c]
        linear_combination h1 + h2 - h3 - h4
      rcases fourTermExpEq_pair_cases hA₁ hA₂ hA₁ heqA h12_tr_nc h34_const with
        ⟨ζ₁, ζ₃, h14, he14, h23, he23⟩ | ⟨l₃, l₁, h13, he13, h24, he24⟩
      · rcases fourTermExpEq_pair_cases hA₁ hA₂ hA₁ heqB h34_tr_nc h12_const with
          ⟨ζ₂, ζ₄, h32, he32, h41, he41⟩ | ⟨ζ₄, ζ₂, h31, _, h42, _⟩
        · -- Subcase 2.1 -> Conclusion (ii)
          right; left
          obtain ⟨a, Φ, d₁, d₂, hΦ_per, hγ₁_a, hγ₄_a, hζ₁, hζ₄⟩ :=
            exists_linear_periodic_pair_of_two_step γ₁ γ₄ c h14 h41
          obtain ⟨b, Ψ, d₃, d₄, hΨ_per, hγ₂_b, hγ₃_b, hζ₃, hζ₂⟩ :=
            exists_linear_periodic_pair_of_two_step γ₂ γ₃ c h23 h32
          have hexp_ζ₁ : Complex.exp ζ₁ = 1 :=
            mul_left_cancel₀ hA₁ (he14.trans (mul_one _).symm)
          have hexp_ζ₃ : Complex.exp ζ₃ = 1 :=
            mul_left_cancel₀ hA₂ (he23.trans (mul_one _).symm)
          have hexp_ζ₂ : Complex.exp ζ₂ = 1 :=
            mul_left_cancel₀ hA₁ (he32.trans (mul_one _).symm)
          have hexp_ζ₄ : Complex.exp ζ₄ = 1 :=
            mul_left_cancel₀ hA₂ (he41.trans (mul_one _).symm)
          have hL₁_rel := exp_sum_and_diff_cases one_ne_zero
            (by rw [← Complex.exp_add, ← add_sub_assoc, ← hζ₁, hexp_ζ₁])
            (by rw [← Complex.exp_add, ← sub_eq_add_neg, sub_sub_eq_add_sub, ← hζ₄, hexp_ζ₄])
          have hL₂_rel := exp_sum_and_diff_cases one_ne_zero
            (by rw [← Complex.exp_add, ← add_sub_assoc, ← hζ₃, hexp_ζ₃])
            (by rw [← Complex.exp_add, ← sub_eq_add_neg, sub_sub_eq_add_sub, ← hζ₂, hexp_ζ₂])
          refine ⟨a, b, Φ, Ψ, d₁, d₂, d₃, d₄, hΦ_per, hΨ_per, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · by_contra hall
            push Not at hall
            apply h12_const
            refine ⟨d₁ - d₃, MvPolynomial.funext fun z ↦ ?_⟩
            simp only [map_sub, hγ₁_a z, hγ₂_b z, hall z, MvPolynomial.eval_C]
            ring
          · intro z
            have h := congrArg (MvPolynomial.eval z) hγ₁₂_sum
            simp only [map_add, hγ₁_a z, hγ₂_b z] at h
            rw [← h]; ring
          · intro z
            have h := congrArg (MvPolynomial.eval z) hγ₃₄_sum
            simp only [map_add, hγ₃_b z, hγ₄_a z] at h
            rw [← h]; ring
          · intro z; rw [hf_rep z, hγ₁_a z, hγ₂_b z]
          · intro z; rw [hg_rep z, hγ₃_b z, hγ₄_a z]
          · rcases hL₁_rel with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
              rcases hL₂_rel with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            · exact Or.inl ⟨h1a, h2a, h1b, h2b⟩
            · exact Or.inr (Or.inl ⟨h1a, h2a, h1b, h2b⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h1a, h2a, h1b, h2b⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨h1a, h2a, h1b, h2b⟩))
        · exact absurd (hcross_contra h14 h42 h23 h31) id
      · rcases fourTermExpEq_pair_cases hA₁ hA₂ hA₁ heqB h34_tr_nc h12_const with
          ⟨l₄, l₂, h32, _, h41, _⟩ | ⟨l₄, l₂, h31, he31, h42, he42⟩
        · exact absurd (hcross_contra h13 h32 h24 h41) id
        · -- Subcase 2.4 -> Conclusion (iii)
          right; right
          obtain ⟨a, Φ, d₁, d₂, hΦ_per, hγ₁_a, hγ₃_a, hl₃, hl₄⟩ :=
            exists_linear_periodic_pair_of_two_step γ₁ γ₃ c h13 h31
          obtain ⟨b, Ψ, d₃, d₄, hΨ_per, hγ₂_b, hγ₄_b, hl₁, hl₂⟩ :=
            exists_linear_periodic_pair_of_two_step γ₂ γ₄ c h24 h42
          have hexp_l₃ : Complex.exp l₃ = trinomialA2 w / trinomialA1 w := by
            rw [eq_div_iff hA₁]; linear_combination he13
          have hexp_l₄ : Complex.exp l₄ = trinomialA2 w / trinomialA1 w := by
            rw [eq_div_iff hA₁]; linear_combination he31
          have hexp_l₁ : Complex.exp l₁ = trinomialA1 w / trinomialA2 w := by
            rw [eq_div_iff hA₂]; linear_combination he24
          have hexp_l₂ : Complex.exp l₂ = trinomialA1 w / trinomialA2 w := by
            rw [eq_div_iff hA₂]; linear_combination he42
          have hL₁_rel := exp_sum_and_diff_cases (div_ne_zero hA₂ hA₁)
            (by rw [← Complex.exp_add, ← add_sub_assoc, ← hl₃, hexp_l₃])
            (by rw [← Complex.exp_add, ← sub_eq_add_neg, sub_sub_eq_add_sub, ← hl₄, hexp_l₄])
          have hL₂_rel := exp_sum_and_diff_cases (div_ne_zero hA₁ hA₂)
            (by rw [← Complex.exp_add, ← add_sub_assoc, ← hl₁, hexp_l₁])
            (by rw [← Complex.exp_add, ← sub_eq_add_neg, sub_sub_eq_add_sub, ← hl₂, hexp_l₂])
          refine ⟨a, b, Φ, Ψ, d₁, d₂, d₃, d₄, hΦ_per, hΨ_per, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · by_contra hall
            push Not at hall
            apply h12_const
            refine ⟨d₁ - d₃, MvPolynomial.funext fun z ↦ ?_⟩
            simp only [map_sub, hγ₁_a z, hγ₂_b z, hall z, MvPolynomial.eval_C]
            ring
          · intro z
            have h := congrArg (MvPolynomial.eval z) hγ₁₂_sum
            simp only [map_add, hγ₁_a z, hγ₂_b z] at h
            rw [← h]; ring
          · intro z
            have h := congrArg (MvPolynomial.eval z) hγ₃₄_sum
            simp only [map_add, hγ₃_a z, hγ₄_b z] at h
            rw [← h]; ring
          · intro z; rw [hf_rep z, hγ₁_a z, hγ₂_b z]
          · intro z; rw [hg_rep z, hγ₃_a z, hγ₄_b z]
          · rcases hL₁_rel with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
              rcases hL₂_rel with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            · exact Or.inl ⟨h1a, h2a, h1b, h2b⟩
            · exact Or.inr (Or.inl ⟨h1a, h2a, h1b, h2b⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h1a, h2a, h1b, h2b⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨h1a, h2a, h1b, h2b⟩))


end Papers.arxiv_2311_00011
