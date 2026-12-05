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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2311_00011.Basic

/-!
# Solution Branches of the Bivariate Quadratic Trinomial PDD System

This module defines the three explicit solution families `TrinomialPDDCase1`,
`TrinomialPDDCase2`, and `TrinomialPDDCase3` appearing in Theorem `\ref{t2}` of
`arXiv:2311.00011` (`main.tex`, lines 137–152) for the bivariate quadratic trinomial partial
differential-difference system `\eqref{e2.3}`.
-/

@[expose] public section

namespace Papers.arxiv_2311_00011

/-! ### Solution Branches of the Bivariate Quadratic Trinomial PDD System -/

/-- First solution family of the bivariate quadratic trinomial partial differential-difference
system: a single exponential with affine-plus-periodic phase $\mathcal{L}(z) + \chi(z_1)$, where
$\chi$ is a $c_1$-periodic univariate polynomial (constant, hence linear, whenever $c_1 \neq 0$). -/
def TrinomialPDDCase1 (k : ℕ) (c : Fin 2 → ℂ) (w : ℂ)
    (g₁ g₂ : MvPolynomial (Fin 2) ℂ) (f g : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∃ (a₁ a₂ d₁ d₂ ξ₁ ξ₂ : ℂ) (χ : Polynomial ℂ),
    ξ₁ ≠ 0 ∧ ξ₂ ≠ 0 ∧ a₁ ≠ 0 ∧
    (∀ t : ℂ, χ.eval (t + c 1) = χ.eval t) ∧
    (c 1 ≠ 0 → χ.natDegree ≤ 1) ∧
    (∀ z : Fin 2 → ℂ, MvPolynomial.eval z g₁ = a₁ * z 0 + a₂ * z 1 + χ.eval (z 1) + d₁) ∧
    (∀ z : Fin 2 → ℂ, MvPolynomial.eval z g₂ = a₁ * z 0 + a₂ * z 1 + χ.eval (z 1) + d₂) ∧
    (∀ z : Fin 2 → ℂ,
      f z = ((trinomialA2 w * ξ₂ + trinomialA1 w * ξ₂⁻¹) / Complex.sqrt 2) *
        Complex.exp ((a₁ * z 0 + a₂ * z 1 + χ.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₂) / 2)) ∧
    (∀ z : Fin 2 → ℂ,
      g z = ((trinomialA2 w * ξ₁ + trinomialA1 w * ξ₁⁻¹) / Complex.sqrt 2) *
        Complex.exp ((a₁ * z 0 + a₂ * z 1 + χ.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₁) / 2)) ∧
    Complex.exp (a₁ * c 0 + a₂ * c 1) = (a₁ / 2) ^ (2 * k) *
      (((trinomialA2 w * ξ₂ + trinomialA1 w * ξ₂⁻¹) * (trinomialA2 w * ξ₁ + trinomialA1 w * ξ₁⁻¹)) /
        ((trinomialA1 w * ξ₁ + trinomialA2 w * ξ₁⁻¹) *
          (trinomialA1 w * ξ₂ + trinomialA2 w * ξ₂⁻¹))) ∧
    Complex.exp ((a₁ * c 0 + a₂ * c 1 + d₁ - d₂) / 2) = (a₁ / 2) ^ k *
      ((trinomialA2 w * ξ₂ + trinomialA1 w * ξ₂⁻¹) / (trinomialA1 w * ξ₁ + trinomialA2 w * ξ₁⁻¹))

/-- Definitional unfolding of `TrinomialPDDCase1`. -/
@[simp]
theorem trinomialPDDCase1_def (k : ℕ) (c : Fin 2 → ℂ) (w : ℂ)
    (g₁ g₂ : MvPolynomial (Fin 2) ℂ) (f g : (Fin 2 → ℂ) → ℂ) :
    TrinomialPDDCase1 k c w g₁ g₂ f g ↔
      ∃ (a₁ a₂ d₁ d₂ ξ₁ ξ₂ : ℂ) (χ : Polynomial ℂ),
        ξ₁ ≠ 0 ∧ ξ₂ ≠ 0 ∧ a₁ ≠ 0 ∧
        (∀ t : ℂ, χ.eval (t + c 1) = χ.eval t) ∧
        (c 1 ≠ 0 → χ.natDegree ≤ 1) ∧
        (∀ z : Fin 2 → ℂ, MvPolynomial.eval z g₁ = a₁ * z 0 + a₂ * z 1 + χ.eval (z 1) + d₁) ∧
        (∀ z : Fin 2 → ℂ, MvPolynomial.eval z g₂ = a₁ * z 0 + a₂ * z 1 + χ.eval (z 1) + d₂) ∧
        (∀ z : Fin 2 → ℂ,
          f z = ((trinomialA2 w * ξ₂ + trinomialA1 w * ξ₂⁻¹) / Complex.sqrt 2) *
            Complex.exp ((a₁ * z 0 + a₂ * z 1 + χ.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₂) / 2)) ∧
        (∀ z : Fin 2 → ℂ,
          g z = ((trinomialA2 w * ξ₁ + trinomialA1 w * ξ₁⁻¹) / Complex.sqrt 2) *
            Complex.exp ((a₁ * z 0 + a₂ * z 1 + χ.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₁) / 2)) ∧
        Complex.exp (a₁ * c 0 + a₂ * c 1) = (a₁ / 2) ^ (2 * k) *
          (((trinomialA2 w * ξ₂ + trinomialA1 w * ξ₂⁻¹) *
              (trinomialA2 w * ξ₁ + trinomialA1 w * ξ₁⁻¹)) /
            ((trinomialA1 w * ξ₁ + trinomialA2 w * ξ₁⁻¹) *
              (trinomialA1 w * ξ₂ + trinomialA2 w * ξ₂⁻¹))) ∧
        Complex.exp ((a₁ * c 0 + a₂ * c 1 + d₁ - d₂) / 2) = (a₁ / 2) ^ k *
          ((trinomialA2 w * ξ₂ + trinomialA1 w * ξ₂⁻¹) /
            (trinomialA1 w * ξ₁ + trinomialA2 w * ξ₁⁻¹)) :=
  Iff.rfl

/-- Second solution family of the bivariate quadratic trinomial partial differential-difference
system: crossed two-exponential combinations with four sign branches `(a)`–`(d)`. -/
def TrinomialPDDCase2 (k : ℕ) (c : Fin 2 → ℂ) (w : ℂ)
    (g₁ g₂ : MvPolynomial (Fin 2) ℂ) (f g : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∃ (a₁ a₂ b₁ b₂ d₁ d₂ d₃ d₄ : ℂ) (Φ₁ Ψ₁ : Polynomial ℂ),
    (∀ t : ℂ, Φ₁.eval (t + c 1) = Φ₁.eval t) ∧
    (∀ t : ℂ, Ψ₁.eval (t + c 1) = Ψ₁.eval t) ∧
    (∃ z : Fin 2 → ℂ,
      a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) ≠ b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1)) ∧
    (∀ z : Fin 2 → ℂ, MvPolynomial.eval z g₁ =
      (a₁ * z 0 + a₂ * z 1) + (b₁ * z 0 + b₂ * z 1) + Φ₁.eval (z 1) + Ψ₁.eval (z 1) + d₁ + d₃) ∧
    (∀ z : Fin 2 → ℂ, MvPolynomial.eval z g₂ =
      (a₁ * z 0 + a₂ * z 1) + (b₁ * z 0 + b₂ * z 1) + Φ₁.eval (z 1) + Ψ₁.eval (z 1) + d₂ + d₄) ∧
    (∀ z : Fin 2 → ℂ, f z =
      (trinomialA2 w *
          Complex.exp (b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1) - (b₁ * c 0 + b₂ * c 1) + d₄) +
        trinomialA1 w *
          Complex.exp (a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₂)) /
        Complex.sqrt 2) ∧
    (∀ z : Fin 2 → ℂ, g z =
      (trinomialA2 w *
          Complex.exp (a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₁) +
        trinomialA1 w *
          Complex.exp (b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1) - (b₁ * c 0 + b₂ * c 1) + d₃)) /
        Complex.sqrt 2) ∧
    ((Complex.exp (a₁ * c 0 + a₂ * c 1) = a₁ ^ k ∧ Complex.exp (b₁ * c 0 + b₂ * c 1) = b₁ ^ k ∧
        Complex.exp (d₁ - d₂) = 1 ∧ Complex.exp (d₃ - d₄) = 1) ∨
      (Complex.exp (a₁ * c 0 + a₂ * c 1) = a₁ ^ k ∧ Complex.exp (b₁ * c 0 + b₂ * c 1) = -(b₁ ^ k) ∧
        Complex.exp (d₁ - d₂) = 1 ∧ Complex.exp (d₃ - d₄) = -1) ∨
      (Complex.exp (a₁ * c 0 + a₂ * c 1) = -(a₁ ^ k) ∧ Complex.exp (b₁ * c 0 + b₂ * c 1) = b₁ ^ k ∧
        Complex.exp (d₁ - d₂) = -1 ∧ Complex.exp (d₃ - d₄) = 1) ∨
      (Complex.exp (a₁ * c 0 + a₂ * c 1) = -(a₁ ^ k) ∧
        Complex.exp (b₁ * c 0 + b₂ * c 1) = -(b₁ ^ k) ∧
        Complex.exp (d₁ - d₂) = -1 ∧ Complex.exp (d₃ - d₄) = -1))

/-- Definitional unfolding of `TrinomialPDDCase2`. -/
@[simp]
theorem trinomialPDDCase2_def (k : ℕ) (c : Fin 2 → ℂ) (w : ℂ)
    (g₁ g₂ : MvPolynomial (Fin 2) ℂ) (f g : (Fin 2 → ℂ) → ℂ) :
    TrinomialPDDCase2 k c w g₁ g₂ f g ↔
      ∃ (a₁ a₂ b₁ b₂ d₁ d₂ d₃ d₄ : ℂ) (Φ₁ Ψ₁ : Polynomial ℂ),
        (∀ t : ℂ, Φ₁.eval (t + c 1) = Φ₁.eval t) ∧
        (∀ t : ℂ, Ψ₁.eval (t + c 1) = Ψ₁.eval t) ∧
        (∃ z : Fin 2 → ℂ,
          a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) ≠ b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1)) ∧
        (∀ z : Fin 2 → ℂ, MvPolynomial.eval z g₁ =
          (a₁ * z 0 + a₂ * z 1) + (b₁ * z 0 + b₂ * z 1) + Φ₁.eval (z 1) + Ψ₁.eval (z 1) + d₁ + d₃) ∧
        (∀ z : Fin 2 → ℂ, MvPolynomial.eval z g₂ =
          (a₁ * z 0 + a₂ * z 1) + (b₁ * z 0 + b₂ * z 1) + Φ₁.eval (z 1) + Ψ₁.eval (z 1) + d₂ + d₄) ∧
        (∀ z : Fin 2 → ℂ, f z =
          (trinomialA2 w *
              Complex.exp (b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1) - (b₁ * c 0 + b₂ * c 1) + d₄) +
            trinomialA1 w *
              Complex.exp (a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₂)) /
            Complex.sqrt 2) ∧
        (∀ z : Fin 2 → ℂ, g z =
          (trinomialA2 w *
              Complex.exp (a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₁) +
            trinomialA1 w *
              Complex.exp (b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1) - (b₁ * c 0 + b₂ * c 1) + d₃)) /
            Complex.sqrt 2) ∧
        ((Complex.exp (a₁ * c 0 + a₂ * c 1) = a₁ ^ k ∧ Complex.exp (b₁ * c 0 + b₂ * c 1) = b₁ ^ k ∧
            Complex.exp (d₁ - d₂) = 1 ∧ Complex.exp (d₃ - d₄) = 1) ∨
          (Complex.exp (a₁ * c 0 + a₂ * c 1) = a₁ ^ k ∧
            Complex.exp (b₁ * c 0 + b₂ * c 1) = -(b₁ ^ k) ∧
            Complex.exp (d₁ - d₂) = 1 ∧ Complex.exp (d₃ - d₄) = -1) ∨
          (Complex.exp (a₁ * c 0 + a₂ * c 1) = -(a₁ ^ k) ∧
            Complex.exp (b₁ * c 0 + b₂ * c 1) = b₁ ^ k ∧
            Complex.exp (d₁ - d₂) = -1 ∧ Complex.exp (d₃ - d₄) = 1) ∨
          (Complex.exp (a₁ * c 0 + a₂ * c 1) = -(a₁ ^ k) ∧
            Complex.exp (b₁ * c 0 + b₂ * c 1) = -(b₁ ^ k) ∧
            Complex.exp (d₁ - d₂) = -1 ∧ Complex.exp (d₃ - d₄) = -1)) :=
  Iff.rfl

/-- Third solution family of the bivariate quadratic trinomial partial differential-difference
system: aligned two-exponential combinations with four sign branches `(a)`–`(d)`. -/
def TrinomialPDDCase3 (k : ℕ) (c : Fin 2 → ℂ) (w : ℂ)
    (g₁ g₂ : MvPolynomial (Fin 2) ℂ) (f g : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∃ (a₁ a₂ b₁ b₂ d₁ d₂ d₃ d₄ : ℂ) (Φ₁ Ψ₁ : Polynomial ℂ),
    (∀ t : ℂ, Φ₁.eval (t + c 1) = Φ₁.eval t) ∧
    (∀ t : ℂ, Ψ₁.eval (t + c 1) = Ψ₁.eval t) ∧
    (∃ z : Fin 2 → ℂ,
      a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) ≠ b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1)) ∧
    (∀ z : Fin 2 → ℂ, MvPolynomial.eval z g₁ =
      (a₁ * z 0 + a₂ * z 1) + (b₁ * z 0 + b₂ * z 1) + Φ₁.eval (z 1) + Ψ₁.eval (z 1) + d₁ + d₃) ∧
    (∀ z : Fin 2 → ℂ, MvPolynomial.eval z g₂ =
      (a₁ * z 0 + a₂ * z 1) + (b₁ * z 0 + b₂ * z 1) + Φ₁.eval (z 1) + Ψ₁.eval (z 1) + d₂ + d₄) ∧
    (∀ z : Fin 2 → ℂ, f z =
      (trinomialA2 w *
          Complex.exp (a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₂) +
        trinomialA1 w *
          Complex.exp (b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1) - (b₁ * c 0 + b₂ * c 1) + d₄)) /
        Complex.sqrt 2) ∧
    (∀ z : Fin 2 → ℂ, g z =
      (trinomialA2 w *
          Complex.exp (a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₁) +
        trinomialA1 w *
          Complex.exp (b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1) - (b₁ * c 0 + b₂ * c 1) + d₃)) /
        Complex.sqrt 2) ∧
    ((Complex.exp (a₁ * c 0 + a₂ * c 1) = trinomialA2 w * a₁ ^ k / trinomialA1 w ∧
        Complex.exp (b₁ * c 0 + b₂ * c 1) = trinomialA1 w * b₁ ^ k / trinomialA2 w ∧
        Complex.exp (d₁ - d₂) = 1 ∧ Complex.exp (d₃ - d₄) = 1) ∨
      (Complex.exp (a₁ * c 0 + a₂ * c 1) = trinomialA2 w * a₁ ^ k / trinomialA1 w ∧
        Complex.exp (b₁ * c 0 + b₂ * c 1) = -(trinomialA1 w * b₁ ^ k / trinomialA2 w) ∧
        Complex.exp (d₁ - d₂) = 1 ∧ Complex.exp (d₃ - d₄) = -1) ∨
      (Complex.exp (a₁ * c 0 + a₂ * c 1) = -(trinomialA2 w * a₁ ^ k / trinomialA1 w) ∧
        Complex.exp (b₁ * c 0 + b₂ * c 1) = trinomialA1 w * b₁ ^ k / trinomialA2 w ∧
        Complex.exp (d₁ - d₂) = -1 ∧ Complex.exp (d₃ - d₄) = 1) ∨
      (Complex.exp (a₁ * c 0 + a₂ * c 1) = -(trinomialA2 w * a₁ ^ k / trinomialA1 w) ∧
        Complex.exp (b₁ * c 0 + b₂ * c 1) = -(trinomialA1 w * b₁ ^ k / trinomialA2 w) ∧
        Complex.exp (d₁ - d₂) = -1 ∧ Complex.exp (d₃ - d₄) = -1))

/-- Definitional unfolding of `TrinomialPDDCase3`. -/
@[simp]
theorem trinomialPDDCase3_def (k : ℕ) (c : Fin 2 → ℂ) (w : ℂ)
    (g₁ g₂ : MvPolynomial (Fin 2) ℂ) (f g : (Fin 2 → ℂ) → ℂ) :
    TrinomialPDDCase3 k c w g₁ g₂ f g ↔
      ∃ (a₁ a₂ b₁ b₂ d₁ d₂ d₃ d₄ : ℂ) (Φ₁ Ψ₁ : Polynomial ℂ),
        (∀ t : ℂ, Φ₁.eval (t + c 1) = Φ₁.eval t) ∧
        (∀ t : ℂ, Ψ₁.eval (t + c 1) = Ψ₁.eval t) ∧
        (∃ z : Fin 2 → ℂ,
          a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) ≠ b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1)) ∧
        (∀ z : Fin 2 → ℂ, MvPolynomial.eval z g₁ =
          (a₁ * z 0 + a₂ * z 1) + (b₁ * z 0 + b₂ * z 1) + Φ₁.eval (z 1) + Ψ₁.eval (z 1) + d₁ + d₃) ∧
        (∀ z : Fin 2 → ℂ, MvPolynomial.eval z g₂ =
          (a₁ * z 0 + a₂ * z 1) + (b₁ * z 0 + b₂ * z 1) + Φ₁.eval (z 1) + Ψ₁.eval (z 1) + d₂ + d₄) ∧
        (∀ z : Fin 2 → ℂ, f z =
          (trinomialA2 w *
              Complex.exp (a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₂) +
            trinomialA1 w *
              Complex.exp (b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1) - (b₁ * c 0 + b₂ * c 1) + d₄)) /
            Complex.sqrt 2) ∧
        (∀ z : Fin 2 → ℂ, g z =
          (trinomialA2 w *
              Complex.exp (a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₁) +
            trinomialA1 w *
              Complex.exp (b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1) - (b₁ * c 0 + b₂ * c 1) + d₃)) /
            Complex.sqrt 2) ∧
        ((Complex.exp (a₁ * c 0 + a₂ * c 1) = trinomialA2 w * a₁ ^ k / trinomialA1 w ∧
            Complex.exp (b₁ * c 0 + b₂ * c 1) = trinomialA1 w * b₁ ^ k / trinomialA2 w ∧
            Complex.exp (d₁ - d₂) = 1 ∧ Complex.exp (d₃ - d₄) = 1) ∨
          (Complex.exp (a₁ * c 0 + a₂ * c 1) = trinomialA2 w * a₁ ^ k / trinomialA1 w ∧
            Complex.exp (b₁ * c 0 + b₂ * c 1) = -(trinomialA1 w * b₁ ^ k / trinomialA2 w) ∧
            Complex.exp (d₁ - d₂) = 1 ∧ Complex.exp (d₃ - d₄) = -1) ∨
          (Complex.exp (a₁ * c 0 + a₂ * c 1) = -(trinomialA2 w * a₁ ^ k / trinomialA1 w) ∧
            Complex.exp (b₁ * c 0 + b₂ * c 1) = trinomialA1 w * b₁ ^ k / trinomialA2 w ∧
            Complex.exp (d₁ - d₂) = -1 ∧ Complex.exp (d₃ - d₄) = 1) ∨
          (Complex.exp (a₁ * c 0 + a₂ * c 1) = -(trinomialA2 w * a₁ ^ k / trinomialA1 w) ∧
            Complex.exp (b₁ * c 0 + b₂ * c 1) = -(trinomialA1 w * b₁ ^ k / trinomialA2 w) ∧
            Complex.exp (d₁ - d₂) = -1 ∧ Complex.exp (d₃ - d₄) = -1)) :=
  Iff.rfl


end Papers.arxiv_2311_00011
